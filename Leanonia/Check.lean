import Std.Data.HashMap
import Std.Data.HashSet
import Leanonia.Semantics
import Leanonia.ViewFast

namespace Leanonia

namespace Check

structure Index (S : Schema) where
  cells : Std.HashMap NodeId (List (NodeId × S.Property × Cell))
  holders : Std.HashMap (Value NodeId) (List (NodeId × S.Property × Cell))
  classes : Std.HashMap NodeId (List (NodeId × S.Class))
  subjects : List NodeId
  fuel : Nat

def Index.build {S : Schema} (g : Graph S) : Index S :=
  let rows : List (NodeId × S.Property × Cell) :=
    g.facts.map (fun f => (f.subject, f.prop, f.slot.map id (S.range f.prop).encode)) ++
    g.misfits.map (fun m => (m.subject, m.prop, .filled m.value))
  let supers := S.classes.map fun c => (c, S.supers c)
  let closure (c : S.Class) : List S.Class := ((supers.find? (·.1 == c)).map (·.2)).getD [c]
  let holders := Util.group rows fun (_, _, c) => match c with
    | .filled v => [v]
    | _ => []
  let subjects := Util.dedup (g.types.map (·.1) ++ rows.map (·.1))
  { cells := Util.group rows fun (s, _, _) => [s]
    holders
    classes := Util.group (g.types.flatMap fun (n, c) => (closure c).map (n, ·)) fun (n, _) => [n]
    subjects
    fuel := holders.size + subjects.length + 1 }

namespace Index
variable {S : Schema} (idx : Index S)

def hasType (n : NodeId) (c : S.Class) : Bool := (idx.classes.getD n []).any (·.2 == c)

def cellsAt (e : NodeId) (p : S.Property) : List Cell :=
  Util.dedup ((idx.cells.getD e []).reverse.filterMap fun (_, q, c) =>
    if q == p then some c else none)

def holdersOf (v : Value NodeId) (p : S.Property) : List NodeId :=
  Util.dedup ((idx.holders.getD v []).reverse.filterMap fun (s, q, _) =>
    if q == p then some s else none)

def voids (e : NodeId) : List (S.Property × NodeId) :=
  ((idx.cells.getD e []).reverse.filterMap fun (_, p, c) => match c with
    | .void v => some (p, v)
    | _ => none).eraseDups

def mixedSlots (live : NodeId → Bool) : List (NodeId × S.Property) :=
  idx.subjects.flatMap fun e => ((idx.voids e).map (·.1)).eraseDups.filterMap fun p =>
    if ((idx.cellsAt e p).filterMap Slot.filled?).isEmpty || !live e then none else some (e, p)

end Index

def plusCells (step : Value NodeId → List Cell) (fuel : Nat) (start : Value NodeId) : List Cell :=
  go fuel ((∅ : Std.HashSet (Value NodeId)).insert start) [start] []
where
  go : Nat → Std.HashSet (Value NodeId) → List (Value NodeId) → List (List Cell) → List Cell
    | 0, _, _, rounds => rounds.reverse.flatten
    | fuel + 1, seen, frontier, rounds =>
      let found := frontier.flatMap step
      let (seen', fresh) := (found.filterMap Slot.filled?).foldl
        (fun (s, new) x => if s.contains x then (s, new) else (s.insert x, x :: new)) (seen, [])
      if fresh.isEmpty then (found :: rounds).reverse.flatten
      else go fuel seen' fresh.reverse (found :: rounds)

def Index.follow {S : Schema} (idx : Index S) : Path S.Property → Value NodeId → List Cell
  | .prop p, .node e => idx.cellsAt e p
  | .prop _, .lit _ => []
  | .inv p, v => (idx.holdersOf v p).map fun x => .filled (.node x)
  | .seq a b, v => Util.dedup ((idx.follow a v).flatMap fun c => match c with
      | .filled w => idx.follow b w
      | _ => [])
  | .plus a, v => Util.dedup (plusCells (idx.follow a) idx.fuel v)

def Index.when {S : Schema} (idx : Index S) (iri : NodeId → IRI) :
    Condition S.Class S.Property → NodeId → Bool
  | .always, _ => true
  | .is c, e => idx.hasType e c
  | .some path t, e => (idx.follow path (.node e)).any fun
    | .filled x => t.test idx.hasType iri x
    | _ => false
  | .not c, e => !idx.when iri c e
  | .and a b, e => idx.when iri a e && idx.when iri b e
  | .or a b, e => idx.when iri a e || idx.when iri b e

def Index.isTarget {S : Schema} (idx : Index S) : Target S.Class S.Property → NodeId → Bool
  | .classes cs, e => cs.any (idx.hasType e)
  | .subjectsOf p, e => (idx.cells.getD e []).any fun (_, q, _) => q == p

inductive Detail where
  | noValue
  | markedAbsent
  | tooFew (found : Nat)
  | tooMany (found : Nat)
  | failing (values : List (Value NodeId))
  | mixed (markers : List Cell) (values : List (Value NodeId))
  deriving Repr

def atLeast (n : Nat) (counted cells : List Cell) : Option Detail :=
  if n ≤ counted.length then none
  else if cells.isEmpty then some .noValue
  else if counted.isEmpty && cells.contains .absent then some .markedAbsent
  else some (.tooFew counted.length)

def atMost (n : Nat) (counted : List Cell) : Option Detail :=
  if counted.length ≤ n then none else some (.tooMany counted.length)

def Test.judge {C : Type} (vt : ValueTest C → Value NodeId → Bool) (t : Test C)
    (cells : List Cell) : Option Detail :=
  match t with
  | .stated => if cells.isEmpty then some .noValue else none
  | .minCount n => atLeast n (cells.filter Slot.promisesValue) cells
  | .maxCount n => atMost n (cells.filter Slot.hasValue)
  | .each t =>
    match cells.filterMap fun c => match c with
        | .filled x => if vt t x then none else some x
        | _ => none with
    | [] => none
    | bad => some (.failing bad)
  | .minCountOf n t => atLeast n (cells.filter (Slot.mayMatch (vt t))) cells
  | .maxCountOf n t => atMost n (cells.filter (Slot.passes (vt t)))
  | .consistent =>
    let markers := cells.filter Slot.isMarker
    let values := cells.filterMap Slot.filled?
    if markers.isEmpty || values.isEmpty then none else some (.mixed markers values)

def judge {S : Schema} (idx : Index S) (iri : NodeId → IRI) (r : Rule S.Class S.Property)
    (e : NodeId) : Option Detail :=
  if idx.isTarget r.target e && idx.when iri r.when e then
    Test.judge (fun t x => t.test idx.hasType iri x) r.test (idx.follow r.path (.node e))
  else none

end Check

def Graph.members {S : Schema} (g : Graph S) (c : S.Class) : Std.HashSet NodeId :=
  Std.HashSet.ofList (g.types.filterMap fun (n, k) => if S.isSubclass k c then some n else none)

def Check.bindingFailures {O : Ontology} (base : Check.Index O.base) (gs : Graphs O)
    (iri : NodeId → IRI) (b : Bind O) : List (NodeId × Bool) :=
  let left := (gs.aspects b.left).members b.leftClass
  let right := (gs.aspects b.right).members b.rightClass
  (Util.dedup (gs.base.types.map (·.1))).filterMap fun e =>
    let inLeft := left.contains e
    if inLeft != right.contains e && base.when iri b.when e then some (e, inLeft) else none

inductive Finding (O : Ontology) where
  | rule (context : Context O.Aspect)
      (rule : Rule (O.schemaOf context).Class (O.schemaOf context).Property)
      (entity : NodeId) (detail : Check.Detail)
  | voidWithValue (context : Context O.Aspect) (entity : NodeId)
      (property : (O.schemaOf context).Property) (voids : List NodeId)
      (values : List (Value NodeId))
  | event (finding : EventFinding)
  | binding (b : Bind O) (entity : NodeId) (inLeft : Bool)

structure Pending (O : Ontology) where
  context : Context O.Aspect
  entity : NodeId
  slot : (O.schemaOf context).Property
  void : NodeId

structure Check.Result (O : Ontology) where
  violations : List (Finding O)
  pending : List (Pending O)
  entities : Nat

def Check.context {O : Ontology} (iri : NodeId → IRI) (c : Context O.Aspect)
    (idx : Check.Index (O.schemaOf c)) : List (Finding O) × List (Pending O) :=
  let rules := (O.schemaOf c).allRules
  (idx.subjects.flatMap fun e => rules.filterMap fun r =>
      (Check.judge idx iri r e).map (Finding.rule c r e),
    idx.subjects.flatMap fun e => (idx.voids e).map fun (p, v) =>
      { context := c, entity := e, slot := p, void := v })

def Slot.void? {Ref α : Type} : Slot Ref α → Option Ref
  | .void v => some v
  | _ => none

def voidFinding {O : Ontology} (c : Context O.Aspect) (idx : Check.Index (O.schemaOf c))
    (slot : NodeId × (O.schemaOf c).Property) : Finding O :=
  let cells := idx.cellsAt slot.1 slot.2
  .voidWithValue c slot.1 slot.2 (cells.filterMap Slot.void?) (cells.filterMap Slot.filled?)

def voidFindings {O : Ontology} (d : Dataset O) (c : Context O.Aspect) : List (Finding O) :=
  let idx := Check.Index.build (d.graphs.get c)
  (idx.mixedSlots d.live).map (voidFinding c idx)

def bindingFindings {O : Ontology} (gs : Graphs O) (iri : NodeId → IRI) : List (Finding O) :=
  let base := Check.Index.build gs.base
  O.bindings.flatMap fun b =>
    (Check.bindingFailures base gs iri b).map fun (e, l) => .binding b e l

def check {O : Ontology} (d : Dataset O) : Check.Result O :=
  let view := d.view
  let parts := O.contexts.map fun c =>
    let g := view.get c
    let idx := Check.Index.build g
    (Check.context d.iri c idx, idx.subjects)
  { violations := parts.flatMap (·.1.1) ++ O.contexts.flatMap (voidFindings d) ++
      d.eventFindings.map .event ++ bindingFindings view d.iri
    pending := parts.flatMap (·.1.2)
    entities := (Std.HashSet.ofList (parts.flatMap (·.2))).size }

end Leanonia
