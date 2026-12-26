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
      | m => if b.nullable then [m] else [])
  | .alternative a b, v => Util.dedup (idx.follow a v ++ idx.follow b v)
  | .plus a, v => Util.dedup (plusCells (idx.follow a) idx.fuel v)
  | .zeroOrMore a, v => Util.dedup (.filled v :: plusCells (idx.follow a) idx.fuel v)

def Index.frame {S : Schema} (idx : Index S) (iri : NodeId → IRI) : Frame S.Class S.Property :=
  { hasType := idx.hasType, iri, reach := fun path v c => c ∈ idx.follow path v }

def Index.isTarget {S : Schema} (idx : Index S) : Target S.Class S.Property → NodeId → Bool
  | .classes cs, e => cs.any (idx.hasType e)
  | .subjectsOf p, e => (idx.cells.getD e []).any fun (_, q, _) => q == p
  | .objectsOf p, e => (idx.holders.getD (.node e) []).any fun (_, q, _) => q == p

def Index.candidates {S : Schema} (idx : Index S) : Target S.Class S.Property → List NodeId
  | .objectsOf p => Util.dedup (idx.subjects ++ idx.holders.keys.filterMap fun
    | .node e => if idx.isTarget (.objectsOf p) e then some e else none
    | .lit _ => none)
  | _ => idx.subjects

inductive Detail where
  | noValue
  | markedAbsent
  | tooFew (found : Nat)
  | tooMany (found : Nat)
  | failing (values : List (Value NodeId))
  | mixed (markers : List Cell) (values : List (Value NodeId))
  | differs (onlyHere onlyThere : List (Value NodeId))
  | shared (values : List (Value NodeId))
  | unordered (pairs : List (Value NodeId × Value NodeId))
  | negated
  deriving Repr

def atLeast (n : Nat) (counted cells : List Cell) : Option Detail :=
  if n ≤ counted.length then none
  else if cells.isEmpty then some .noValue
  else if counted.isEmpty && cells.contains .absent then some .markedAbsent
  else some (.tooFew counted.length)

def atMost (n : Nat) (counted : List Cell) : Option Detail :=
  if counted.length ≤ n then none else some (.tooMany counted.length)

def ordered (strict : Bool) (cells other : List Cell) : Option Detail :=
  match (cells.filterMap Slot.filled?).flatMap fun x =>
      ((other.filterMap Slot.filled?).filter (!before strict x ·)).map (x, ·) with
  | [] => none
  | pairs => some (.unordered pairs)

def noVoid (sure : Bool) (cells other : List Cell) : Bool :=
  !sure || (cells ++ other).all fun c => c.void?.isNone

def eachPair (ok : Value NodeId → Value NodeId → Bool) (cells other : List Cell) : Bool :=
  cells.all fun c => other.all fun o => match c, o with
    | .filled x, .filled y => ok x y
    | _, _ => true

mutual

def ValueTest.passes {S : Schema} (idx : Index S) (iri : NodeId → IRI) (sure : Bool) :
    ValueTest S.Class S.Property → Value NodeId → Bool
  | .not t, x => !ValueTest.passes idx iri (!sure) t x
  | .and a b, x => ValueTest.passes idx iri sure a x && ValueTest.passes idx iri sure b x
  | .or a b, x => ValueTest.passes idx iri sure a x || ValueTest.passes idx iri sure b x
  | .property path t, x => Test.passes idx iri sure t x (idx.follow path x)
  | t, x => t.atom idx.hasType iri x

def Test.passes {S : Schema} (idx : Index S) (iri : NodeId → IRI) (sure : Bool) :
    Test S.Class S.Property → Value NodeId → List Cell → Bool
  | .stated, _, cells => !cells.isEmpty
  | .minCount n, _, cells =>
    decide (n ≤ (cells.filter fun c =>
      if sure then Slot.hasValue c else Slot.promisesValue c).length)
  | .maxCount n, _, cells =>
    decide ((cells.filter fun c =>
      if sure then Slot.promisesValue c else Slot.hasValue c).length ≤ n)
  | .each t, _, cells => cells.all fun c => match c with
    | .filled x => ValueTest.passes idx iri sure t x
    | .void _ => !sure
    | _ => true
  | .minCountOf n t, _, cells =>
    decide (n ≤ (cells.filter fun c => match c with
      | .filled x => ValueTest.passes idx iri sure t x
      | .unknown _ => true
      | .absent => false
      | .void _ => !sure).length)
  | .maxCountOf n t, _, cells =>
    decide ((cells.filter fun c => match c with
      | .filled x => ValueTest.passes idx iri (!sure) t x
      | .void _ => sure
      | _ => false).length ≤ n)
  | .consistent, _, cells =>
    !((cells.any fun c => c.filled?.isSome || (sure && c.void?.isSome)) && cells.any Slot.isMarker)
  | .equals p, e, cells =>
    let other := idx.follow (.prop p) e
    (cells.all fun c => match c with
      | .filled x => other.contains (.filled x)
      | _ => true) &&
    (other.all fun c => match c with
      | .filled x => cells.contains (.filled x)
      | _ => true) && noVoid sure cells other
  | .disjoint p, e, cells =>
    let other := idx.follow (.prop p) e
    (cells.all fun c => match c with
      | .filled x => !other.contains (.filled x)
      | _ => true) && noVoid sure cells other
  | .lessThan p, e, cells =>
    let other := idx.follow (.prop p) e
    eachPair (before true) cells other && noVoid sure cells other
  | .lessThanOrEquals p, e, cells =>
    let other := idx.follow (.prop p) e
    eachPair (before false) cells other && noVoid sure cells other
  | .not t, e, cells => !Test.passes idx iri (!sure) t e cells

end

def Index.when {S : Schema} (idx : Index S) (iri : NodeId → IRI) (sure : Bool) :
    Condition S.Class S.Property → NodeId → Bool
  | .always, _ => true
  | .is c, e => idx.hasType e c
  | .some path t, e => (idx.follow path (.node e)).any fun
    | .filled x => ValueTest.passes idx iri sure t x
    | _ => false
  | .not c, e => !idx.when iri (!sure) c e
  | .and a b, e => idx.when iri sure a e && idx.when iri sure b e
  | .or a b, e => idx.when iri sure a e || idx.when iri sure b e

inductive Verdict where
  | satisfied
  | violated
  | pending
  deriving DecidableEq, Repr

def Test.verdict {S : Schema} (idx : Index S) (iri : NodeId → IRI) (t : Test S.Class S.Property)
    (e : Value NodeId) (cells : List Cell) : Verdict :=
  if !Test.passes idx iri false t e cells then .violated
  else if Test.passes idx iri true t e cells then .satisfied
  else .pending

def Test.judge {S : Schema} (idx : Index S) (iri : NodeId → IRI) :
    Test S.Class S.Property → Value NodeId → List Cell → Option Detail
  | .stated, _, cells => if cells.isEmpty then some .noValue else none
  | .minCount n, _, cells => atLeast n (cells.filter Slot.promisesValue) cells
  | .maxCount n, _, cells => atMost n (cells.filter Slot.hasValue)
  | .each t, _, cells =>
    match cells.filterMap fun c => match c with
        | .filled x => if ValueTest.passes idx iri false t x then none else some x
        | _ => none with
    | [] => none
    | bad => some (.failing bad)
  | .minCountOf n t, _, cells =>
    atLeast n (cells.filter (Slot.mayMatch (ValueTest.passes idx iri false t))) cells
  | .maxCountOf n t, _, cells =>
    atMost n (cells.filter (Slot.passes (ValueTest.passes idx iri true t)))
  | .consistent, _, cells =>
    let markers := cells.filter Slot.isMarker
    let values := cells.filterMap Slot.filled?
    if markers.isEmpty || values.isEmpty then none else some (.mixed markers values)
  | .equals p, e, cells =>
    let here := cells.filterMap Slot.filled?
    let there := (idx.follow (.prop p) e).filterMap Slot.filled?
    match here.filter (!there.contains ·), there.filter (!here.contains ·) with
    | [], [] => none
    | onlyHere, onlyThere => some (.differs onlyHere onlyThere)
  | .disjoint p, e, cells =>
    let there := (idx.follow (.prop p) e).filterMap Slot.filled?
    match (cells.filterMap Slot.filled?).filter there.contains with
    | [] => none
    | values => some (.shared values)
  | .lessThan p, e, cells => ordered true cells (idx.follow (.prop p) e)
  | .lessThanOrEquals p, e, cells => ordered false cells (idx.follow (.prop p) e)
  | .not t, e, cells => if Test.passes idx iri true t e cells then some .negated else none

def judge {S : Schema} (idx : Index S) (iri : NodeId → IRI) (r : Rule S.Class S.Property)
    (e : NodeId) : Option Detail :=
  if idx.isTarget r.target e && idx.when iri true r.when e then
    Test.judge idx iri r.test (.node e) (idx.follow r.path (.node e))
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
    if inLeft != right.contains e && base.when iri true b.when e then some (e, inLeft) else none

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
  ((O.schemaOf c).allRules.flatMap fun r => (idx.candidates r.target).filterMap fun e =>
      (Check.judge idx iri r e).map (Finding.rule c r e),
    idx.subjects.flatMap fun e => (idx.voids e).map fun (p, v) =>
      { context := c, entity := e, slot := p, void := v })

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
