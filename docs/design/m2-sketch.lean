import Leanonia
import Plant
import Library
import Caffeine
import Std.Data.HashMap
import Std.Data.HashSet

namespace Leanonia

abbrev Cell := Slot NodeId (Value NodeId)

namespace Slot

def hasValue {Ref α : Type} : Slot Ref α → Bool
  | .filled _ | .unknown _ => true
  | _ => false

def promisesValue {Ref α : Type} : Slot Ref α → Bool
  | .absent => false
  | _ => true

def isMarker {Ref α : Type} : Slot Ref α → Bool
  | .unknown _ | .absent => true
  | _ => false

def mayMatch {Ref α : Type} (t : α → Bool) : Slot Ref α → Bool
  | .filled x => t x
  | .absent => false
  | _ => true

def passes {Ref α : Type} (t : α → Bool) : Slot Ref α → Bool
  | .filled x => t x
  | _ => false

def filled? {Ref α : Type} : Slot Ref α → Option α
  | .filled x => some x
  | _ => none

end Slot

def Literal.unit? : Literal → Option IRI
  | .quantity q => some q.unit
  | .rawQuantity _ u => u
  | _ => none

inductive Magnitude where
  | number (value : Decimal) (unit : Option IRI)
  | date (d : Date)

def Literal.magnitude? : Literal → Option Magnitude
  | .integer i => some (.number ⟨i, 0⟩ none)
  | .decimal d => some (.number d none)
  | .quantity q => some (.number q.value (some q.unit))
  | .rawQuantity (.integer i) u => some (.number ⟨i, 0⟩ u)
  | .rawQuantity (.decimal d) u => some (.number d u)
  | .date d => if d.valid then some (.date d) else none
  | _ => none

def Decimal.cmp (a b : Decimal) : Ordering :=
  compare (a.mantissa * 10 ^ b.scale) (b.mantissa * 10 ^ a.scale)

def Literal.order? (x k : Literal) : Option Ordering :=
  match x.magnitude?, k.magnitude? with
  | some (.number a _), some (.number b none) => some (Decimal.cmp a b)
  | some (.number a u), some (.number b (some v)) =>
    if u == some v then some (Decimal.cmp a b) else none
  | some (.date a), some (.date b) => some (compare a b)
  | _, _ => none

def orderTest (accepts : Ordering → Bool) (k : Literal) : Value NodeId → Bool
  | .lit l => match l.order? k with
    | some o => accepts o
    | none => false
  | .node _ => false

def Range.fits {C : Type} (hasType : NodeId → C → Bool) (r : Range C) (x : Value NodeId) : Bool :=
  (r.decode x).isSome && match r, x with
    | .entity c, .node n => hasType n c
    | .date, .lit (.date d) => d.valid
    | _, _ => true

def ValueTest.test {C : Type} (hasType : NodeId → C → Bool) (iri : NodeId → IRI) :
    ValueTest C → Value NodeId → Bool
  | .isA c, .node n => hasType n c
  | .isA _, .lit _ => false
  | .fits r, x => r.fits hasType x
  | .unitIn units, .lit l => match l.unit? with
    | some u => units.contains u
    | none => false
  | .unitIn _, .node _ => false
  | .atLeast k, x => orderTest (· != .lt) k x
  | .atMost k, x => orderTest (· != .gt) k x
  | .greaterThan k, x => orderTest (· == .gt) k x
  | .lessThan k, x => orderTest (· == .lt) k x
  | .oneOf values, x => values.contains (x.map iri)
  | .not t, x => !(t.test hasType iri x)
  | .and a b, x => a.test hasType iri x && b.test hasType iri x
  | .or a b, x => a.test hasType iri x || b.test hasType iri x

namespace Graph
variable {S : Schema}

def hasType (g : Graph S) (n : NodeId) (c : S.Class) : Bool :=
  (g.typesOf n).any (S.isSubclass · c)

inductive Reach (g : Graph S) : Path S.Property → Value NodeId → Cell → Prop
  | prop {p : S.Property} {e : NodeId} {c : Cell} :
      c ∈ g.cells e p → Reach g (.prop p) (.node e) c
  | inv {p : S.Property} {v : Value NodeId} {x : NodeId} :
      Slot.filled v ∈ g.cells x p → Reach g (.inv p) v (.filled (.node x))
  | seq {a b : Path S.Property} {v w : Value NodeId} {c : Cell} :
      Reach g a v (.filled w) → Reach g b w c → Reach g (.seq a b) v c
  | plusOne {a : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → Reach g (.plus a) v c
  | plusMore {a : Path S.Property} {v w : Value NodeId} {c : Cell} :
      Reach g a v (.filled w) → Reach g (.plus a) w c → Reach g (.plus a) v c

theorem Reach.prop_iff {g : Graph S} {p : S.Property} {e : NodeId} {c : Cell} :
    g.Reach (.prop p) (.node e) c ↔ c ∈ g.cells e p := by
  constructor
  · intro h
    cases h
    assumption
  · exact Reach.prop

end Graph

namespace Count

def AtLeast (n : Nat) (P : Cell → Prop) : Prop :=
  ∃ l : List Cell, l.Nodup ∧ n ≤ l.length ∧ ∀ c ∈ l, P c

def AtMost (n : Nat) (P : Cell → Prop) : Prop :=
  ∀ l : List Cell, l.Nodup → (∀ c ∈ l, P c) → l.length ≤ n

end Count

def Test.Holds {C : Type} (vt : ValueTest C → Value NodeId → Bool) :
    Test C → (Cell → Prop) → Prop
  | .stated, V => ∃ c, V c
  | .minCount n, V => Count.AtLeast n (fun c => V c ∧ Slot.promisesValue c = true)
  | .maxCount n, V => Count.AtMost n (fun c => V c ∧ Slot.hasValue c = true)
  | .each t, V => ∀ x, V (.filled x) → vt t x = true
  | .minCountOf n t, V => Count.AtLeast n (fun c => V c ∧ Slot.mayMatch (vt t) c = true)
  | .maxCountOf n t, V => Count.AtMost n (fun c => V c ∧ Slot.passes (vt t) c = true)
  | .consistent, V => ¬ ((∃ x, V (.filled x)) ∧ ∃ m, V m ∧ Slot.isMarker m = true)

namespace Graph
variable {S : Schema}

def When (g : Graph S) (iri : NodeId → IRI) : Condition S.Class S.Property → NodeId → Prop
  | .always, _ => True
  | .is c, e => g.hasType e c = true
  | .some path t, e => ∃ x, g.Reach path (.node e) (.filled x) ∧ t.test g.hasType iri x = true
  | .not c, e => ¬ g.When iri c e
  | .and a b, e => g.When iri a e ∧ g.When iri b e
  | .or a b, e => g.When iri a e ∨ g.When iri b e

def Targets (g : Graph S) : Target S.Class S.Property → NodeId → Prop
  | .classes cs, e => ∃ c ∈ cs, g.hasType e c = true
  | .subjectsOf p, e => g.cells e p ≠ []

def Holds (g : Graph S) (iri : NodeId → IRI) (r : Rule S.Class S.Property) (e : NodeId) : Prop :=
  g.When iri r.when e →
    r.test.Holds (fun t x => t.test g.hasType iri x) (g.Reach r.path (.node e))

def Satisfies (g : Graph S) (iri : NodeId → IRI) (r : Rule S.Class S.Property) : Prop :=
  ∀ e, g.Targets r.target e → g.Holds iri r e

end Graph

def Dataset.Satisfies {O : Ontology} (d : Dataset O) : Prop :=
  ∀ c : Context O.Aspect, ∀ r ∈ (O.schemaOf c).allRules, (d.view.get c).Satisfies d.iri r

deriving instance Hashable for Quantity, Literal, Value, Slot

namespace Util

def group {α κ : Type} [BEq κ] [Hashable κ] (rows : List α) (keys : α → List κ) :
    Std.HashMap κ (List α) :=
  rows.foldl (fun m a => (keys a).foldl (fun m k => m.insert k (a :: m.getD k [])) m) {}

theorem mem_fileUnder {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (a : α) (ks : List κ)
    (m : Std.HashMap κ (List α)) (k : κ) (b : α) :
    b ∈ (ks.foldl (fun m k => m.insert k (a :: m.getD k [])) m).getD k [] ↔
      b ∈ m.getD k [] ∨ (b = a ∧ k ∈ ks) := by
  induction ks generalizing m with
  | nil => simp
  | cons k' ks ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases h : k' = k
    · subst h
      simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, and_true]
      constructor
      · intro h'
        rcases h' with (h' | h') | ⟨rfl, _⟩
        · exact Or.inr h'
        · exact Or.inl h'
        · exact Or.inr rfl
      · intro h'
        rcases h' with h' | rfl
        · exact Or.inl (Or.inr h')
        · exact Or.inl (Or.inl rfl)
    · have hne : (k' == k) = false := by simpa using h
      simp only [hne, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · intro h'
        rcases h' with h' | ⟨rfl, h''⟩
        · exact Or.inl h'
        · exact Or.inr ⟨rfl, Or.inr h''⟩
      · intro h'
        rcases h' with h' | ⟨rfl, rfl | h''⟩
        · exact Or.inl h'
        · exact absurd rfl h
        · exact Or.inr ⟨rfl, h''⟩

theorem mem_group {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (rows : List α)
    (keys : α → List κ) (k : κ) (a : α) :
    a ∈ (group rows keys).getD k [] ↔ a ∈ rows ∧ k ∈ keys a := by
  suffices ∀ (m : Std.HashMap κ (List α)),
      a ∈ (rows.foldl (fun m a => (keys a).foldl
        (fun m k => m.insert k (a :: m.getD k [])) m) m).getD k [] ↔
        a ∈ m.getD k [] ∨ (a ∈ rows ∧ k ∈ keys a) by
    simpa [group] using this {}
  induction rows with
  | nil => intro m; simp
  | cons b rest ih =>
    intro m
    rw [List.foldl_cons, ih, mem_fileUnder]
    constructor
    · rintro ((h | ⟨rfl, hk⟩) | ⟨hr, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_self .., hk⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hr, hk⟩
    · rintro (h | ⟨hr, hk⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inl (Or.inr ⟨rfl, hk⟩)
        · exact Or.inr ⟨hr, hk⟩

def dedup {α : Type} [BEq α] [Hashable α] (l : List α) : List α :=
  (l.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, x :: out))
    ((∅ : Std.HashSet α), ([] : List α))).2.reverse

end Util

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

inductive Finding (O : Ontology) where
  | rule (context : Context O.Aspect)
      (rule : Rule (O.schemaOf context).Class (O.schemaOf context).Property)
      (entity : NodeId) (detail : Check.Detail)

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
  (idx.subjects.flatMap fun e => (O.schemaOf c).allRules.filterMap fun r =>
      (Check.judge idx iri r e).map (Finding.rule c r e),
    idx.subjects.flatMap fun e => (idx.voids e).map fun (p, v) =>
      { context := c, entity := e, slot := p, void := v })

def check {O : Ontology} (d : Dataset O) : Check.Result O :=
  let view := d.view
  let parts := O.contexts.map fun c =>
    let g := view.get c
    let idx := Check.Index.build g
    (Check.context d.iri c idx, idx.subjects)
  { violations := parts.flatMap (·.1.1)
    pending := parts.flatMap (·.1.2)
    entities := (Std.HashSet.ofList (parts.flatMap (·.2))).size }

def Check.judge_eq_noneStatement : Prop :=
  ∀ {S : Schema} (g : Graph S) (iri : NodeId → IRI) (r : Rule S.Class S.Property) (e : NodeId),
    Check.judge (Check.Index.build g) iri r e = none ↔
      (g.Targets r.target e → g.Holds iri r e)

def Check.Index.mem_subjectsStatement : Prop :=
  ∀ {S : Schema} (g : Graph S) (t : Target S.Class S.Property) (e : NodeId),
    g.Targets t e → e ∈ (Check.Index.build g).subjects

theorem Ontology.mem_contexts (O : Ontology) (c : Context O.Aspect) : c ∈ O.contexts := by
  cases c with
  | base => simp [Ontology.contexts]
  | aspect a => simp [Ontology.contexts, O.aspects_complete a]

def mem_check_violationsStatement : Prop :=
  ∀ {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (r : Rule (O.schemaOf c).Class (O.schemaOf c).Property) (e : NodeId),
    (∃ detail, Finding.rule c r e detail ∈ (check d).violations) ↔
      r ∈ (O.schemaOf c).allRules ∧ (d.view.get c).Targets r.target e ∧
        ¬ (d.view.get c).Holds d.iri r e

def mem_check_pendingStatement : Prop :=
  ∀ {O : Ontology} (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) (v : NodeId),
    ({ context := c, entity := e, slot := p, void := v } : Pending O) ∈ (check d).pending ↔
      Slot.void v ∈ (d.view.get c).cells e p

theorem check_sound (h : mem_check_violationsStatement) {O : Ontology} (d : Dataset O) :
    (check d).violations = [] → d.Satisfies := by
  intro hv c r hr e ht
  apply Classical.byContradiction
  intro hn
  obtain ⟨detail, hm⟩ := (h d c r e).2 ⟨hr, ht, hn⟩
  rw [hv] at hm
  cases hm

theorem check_complete (h : mem_check_violationsStatement) {O : Ontology} (d : Dataset O) :
    d.Satisfies → (check d).violations = [] := by
  intro hs
  match hv : (check d).violations with
  | [] => rfl
  | .rule c r e detail :: _ =>
    have hm : Finding.rule c r e detail ∈ (check d).violations := by simp [hv]
    obtain ⟨hr, ht, hn⟩ := (h d c r e).1 ⟨detail, hm⟩
    exact absurd (hs c r hr e ht) hn

theorem check_settled (hv : mem_check_violationsStatement) (hp : mem_check_pendingStatement)
    {O : Ontology} (d : Dataset O) :
    (check d).violations = [] → (check d).pending = [] →
      d.Satisfies ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p := by
  intro hnv hnp
  refine ⟨check_sound hv d hnv, ?_⟩
  intro c e p v hmem
  have hm := (hp d c e p v).2 hmem
  rw [hnp] at hm
  cases hm

namespace Util

def plural (n : Nat) (one many : String) : String :=
  if n = 1 then s!"1 {one}" else s!"{n} {many}"

def abbreviate (prefixes : List (String × String)) (i : IRI) : String :=
  let matching := prefixes.filter fun (_, ns) => i.val.startsWith ns && i.val.length > ns.length
  match matching.foldl (fun best (p, ns) => match best with
      | some (_, bns) => if ns.length > bns.length then some (p, ns) else best
      | none => some (p, ns)) none with
  | some (p, ns) => p ++ ":" ++ (i.val.drop ns.length).toString
  | none => i.val

end Util

def Literal.show : Literal → String
  | .string s => "\"" ++ s ++ "\""
  | .langString s l => "\"" ++ s ++ "\"@" ++ l
  | .boolean b => toString b
  | .integer i => toString i
  | .decimal d => toString d
  | .date d => toString d
  | .quantity q => s!"{q.value} {q.unit.localName}"
  | .rawQuantity v u => s!"{v.show} {(u.map IRI.localName).getD "(no unit)"}"
  | .raw lexical datatype => "\"" ++ lexical ++ "\"^^" ++ datatype.localName

def Value.show (showIri : IRI → String) : Value IRI → String
  | .node i => showIri i
  | .lit l => l.show

def Range.show (S : Schema) : Range S.Class → String
  | .string => "string"
  | .text => "text"
  | .boolean => "boolean"
  | .integer => "integer"
  | .decimal => "decimal"
  | .date => "date"
  | .quantity _ => "quantity"
  | .entity c => S.className c
  | .anyEntity => "entity"

def ValueTest.show (S : Schema) (showIri : IRI → String) : ValueTest S.Class → String
  | .isA c => s!"type {S.className c}"
  | .fits r => s!"range {Range.show S r}"
  | .unitIn units => s!"unit in ({", ".intercalate (units.map IRI.localName)})"
  | .atLeast k => s!">= {k.show}"
  | .atMost k => s!"<= {k.show}"
  | .greaterThan k => s!"> {k.show}"
  | .lessThan k => s!"< {k.show}"
  | .oneOf values => s!"in ({", ".intercalate (values.map (Value.show showIri))})"
  | .not t => s!"not ({ValueTest.show S showIri t})"
  | .and a b => s!"({ValueTest.show S showIri a}) and ({ValueTest.show S showIri b})"
  | .or a b => s!"({ValueTest.show S showIri a}) or ({ValueTest.show S showIri b})"

def Path.show (S : Schema) : Path S.Property → String
  | .prop p => S.propertyName p
  | .inv p => "^" ++ S.propertyName p
  | .seq a b => Path.show S a ++ "/" ++ Path.show S b
  | .plus a => "(" ++ Path.show S a ++ ")+"

def Cell.show (showIri : IRI → String) (iri : NodeId → IRI) : Cell → String
  | .filled x => Value.show showIri (x.map iri)
  | .unknown _ => "unknown"
  | .absent => "absent"
  | .void v => s!"void {showIri (iri v)}"

def Check.Detail.text (S : Schema) (showIri : IRI → String) (iri : NodeId → IRI)
    (r : Rule S.Class S.Property) : Check.Detail → String
  | .noValue => match r.path with
    | .prop _ => "slot missing without a marker"
    | path => s!"no value along {Path.show S path}"
  | .markedAbsent => match r.test with
    | .minCountOf n t =>
      s!"marked absent, at least {n} matching {ValueTest.show S showIri t} required"
    | .minCount n => s!"marked absent, at least {Util.plural n "value" "values"} required"
    | _ => "marked absent"
  | .tooFew found =>
    let (need, what) := match r.test with
      | .minCount n => (n, "")
      | .minCountOf n t => (n, s!" matching {ValueTest.show S showIri t}")
      | _ => (0, "")
    s!"{Util.plural found "value" "values"}{what}, at least {need} required"
  | .tooMany found =>
    let (limit, what) := match r.test with
      | .maxCount n => (n, "")
      | .maxCountOf n t => (n, s!" matching {ValueTest.show S showIri t}")
      | _ => (0, "")
    s!"{Util.plural found "value" "values"}{what}, at most {limit} allowed"
  | .failing values =>
    let shown := ", ".intercalate (values.map fun x => Value.show showIri (x.map iri))
    let test := match r.test with
      | .each t => ValueTest.show S showIri t
      | _ => "the test"
    if values.length = 1 then s!"value {shown} fails {test}" else s!"values {shown} fail {test}"
  | .mixed markers values =>
    let markers := ", ".intercalate (markers.map (Cell.show showIri iri))
    let values := ", ".intercalate (values.map fun x => Value.show showIri (x.map iri))
    s!"{markers} together with {values}"

structure Row where
  contextRank : Nat
  context : String
  entity : IRI
  ruleRank : Nat
  rule : String
  detail : String

structure PendingRow where
  contextRank : Nat
  context : String
  entity : IRI
  void : IRI
  property : IRI
  propertyName : String

structure Report where
  prefixes : List (String × String)
  contexts : List String
  entities : Nat
  violations : List Row
  pending : List PendingRow

def Row.order (a b : Row) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.entity.val b.entity.val).then <|
    (compare a.ruleRank b.ruleRank).then (compare a.detail b.detail)

def PendingRow.order (a b : PendingRow) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.entity.val b.entity.val).then <|
    (compare a.void.val b.void.val).then (compare a.property.val b.property.val)

namespace Report

def exitCode (r : Report) : UInt32 := if r.violations.isEmpty then 0 else 1

def sorted (r : Report) : Report :=
  { r with violations := r.violations.mergeSort fun a b => a.order b != .gt
           pending := r.pending.mergeSort fun a b => a.order b != .gt }

def of {O : Ontology} (d : Dataset O) (result : Check.Result O) : Report :=
  let short := Util.abbreviate O.prefixes
  let rank (c : Context O.Aspect) : Nat := O.contexts.idxOf c
  { prefixes := O.prefixes
    contexts := O.contexts.map O.contextName
    entities := result.entities
    violations := result.violations.map fun
      | .rule c r e detail =>
        let S := O.schemaOf c
        let evidence := detail.text S short d.iri r
        { contextRank := rank c, context := O.contextName c, entity := d.iri e

          ruleRank := (S.allRules.findIdx? (·.name == r.name)).getD 0, rule := r.name
          detail := if r.message.isEmpty then evidence else s!"{r.message} ({evidence})" }
    pending := result.pending.map fun p =>
      let S := O.schemaOf p.context
      { contextRank := rank p.context, context := O.contextName p.context
        entity := d.iri p.entity, void := d.iri p.void
        property := S.propertyIri p.slot, propertyName := S.propertyName p.slot } }

end Report

def Util.columns (rows : List (List String)) : List String :=
  let widths := rows.foldl (fun ws row =>
      (ws ++ List.replicate (row.length - ws.length) 0).zipWith max (row.map String.length ++
        List.replicate (ws.length - row.length) 0)) []
  rows.map fun row =>
    let cells := row.zip widths
    let padded := (cells.dropLast.map fun (s, w) => s.pushn ' ' (w - s.length)) ++
      (cells.getLast?.map (·.1)).toList
    "  " ++ "  ".intercalate padded

def Report.table (r : Report) : String :=
  let r := r.sorted
  let short := Util.abbreviate r.prefixes
  let head := s!"checked: {Util.plural r.entities "entity" "entities"} in " ++
    s!"{Util.plural r.contexts.length "context" "contexts"} ({", ".intercalate r.contexts})"
  let block (title : String) (header : List String) (rows : List (List String)) : List String :=
    s!"{title}: {rows.length}" :: if rows.isEmpty then [] else Util.columns (header :: rows)
  let lines := [head] ++
    block "violations" ["context", "entity", "rule", "detail"]
      (r.violations.map fun v => [v.context, short v.entity, v.rule, v.detail]) ++
    block "pending" ["context", "entity", "void", "detail"]
      (r.pending.map fun p =>
        [p.context, short p.entity, short p.void,
         s!"waiting for an event to fill {p.propertyName}"])
  "\n".intercalate lines ++ "\n"

def Util.hex4 (n : Nat) : String :=
  String.ofList ([3, 2, 1, 0].map fun i => Nat.digitChar (n / 16 ^ i % 16))

def Util.jsonString (s : String) : String :=
  "\"" ++ s.foldl (fun acc ch => acc ++ match ch with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | ch => if ch.toNat < 0x20 then "\\u" ++ Util.hex4 ch.toNat else ch.toString) "" ++ "\""

def Util.jsonObject (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => Util.jsonString k ++ ": " ++ v) ++ "}"

def Util.jsonArray (items : List String) : String :=
  if items.isEmpty then "[]" else "[\n    " ++ ",\n    ".intercalate items ++ "\n  ]"

def Report.json (r : Report) : String :=
  let r := r.sorted
  let str := Util.jsonString
  "{\n" ++ ",\n".intercalate [
    s!"  \"contexts\": [{", ".intercalate (r.contexts.map str)}]",
    s!"  \"entities\": {r.entities}",
    "  \"violations\": " ++ Util.jsonArray (r.violations.map fun v => Util.jsonObject
      [("context", str v.context), ("entity", str v.entity.val), ("rule", str v.rule),
       ("detail", str v.detail)]),
    "  \"pending\": " ++ Util.jsonArray (r.pending.map fun p => Util.jsonObject
      [("context", str p.context), ("entity", str p.entity.val), ("void", str p.void.val),
       ("property", str p.property.val)])] ++ "\n}\n"

def usage : String := "usage: <exe> vocab | <exe> check [--json]"

def runCheck {O : Ontology} (app : App O) (json : Bool) : IO UInt32 := do
  let d := app.data.build
  let report := Report.of d (check d)
  IO.print (if json then report.json else report.table)
  return report.exitCode

def cli2 (O : Ontology) (app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | ["check"] => runCheck app false
  | ["check", "--json"] => runCheck app true
  | _ =>
    IO.eprintln usage
    return 2

end Leanonia

namespace Statements
open Leanonia

theorem ac09_check_sound (h : mem_check_violationsStatement) :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → d.Satisfies :=
  fun _ d => check_sound h d

theorem ac09_check_complete (h : mem_check_violationsStatement) :
    ∀ (O : Ontology) (d : Dataset O), d.Satisfies → (check d).violations = [] :=
  fun _ d => check_complete h d

section TestLevel
variable (vt : ValueTest Unit → Value NodeId → Bool)

example : Test.Holds vt (.minCount 1) (· = Slot.filled (.lit (.decimal 5))) :=
  ⟨[.filled (.lit (.decimal 5))], by simp, by simp, by simp [Slot.promisesValue]⟩

example : Test.Holds vt (.minCount 1) (· = Slot.unknown none) :=
  ⟨[.unknown none], by simp, by simp, by simp [Slot.promisesValue]⟩

example : ¬ Test.Holds vt (.minCount 1) (· = Slot.absent) := by
  rintro ⟨l, -, hlen, hall⟩
  match l, hlen with
  | c :: _, _ =>
    have h := hall c (by simp)
    rw [h.1] at h
    simp [Slot.promisesValue] at h

example : ¬ Test.Holds vt (.minCount 1) (fun _ => False) := by
  rintro ⟨l, -, hlen, hall⟩
  match l, hlen with
  | c :: _, _ => exact (hall c (by simp)).1

example : Test.Holds vt (.minCount 1) (· = Slot.void ⟨7⟩) :=
  ⟨[.void ⟨7⟩], by simp, by simp, by simp [Slot.promisesValue]⟩

example (t : ValueTest Unit) :
    Test.Holds vt (.each t) (fun c => c = .unknown none ∨ c = .absent ∨ c = .void ⟨7⟩) := by
  intro x hx
  simp at hx

example (t : ValueTest Unit) (x : Value NodeId) (h : vt t x = false) :
    ¬ Test.Holds vt (.each t) (· = .filled x) := by
  intro hh
  have := hh x rfl
  simp_all

example :
    Test.Holds vt (.maxCount 1) (fun c => c = .filled (.lit (.integer 1)) ∨ c = .void ⟨7⟩) := by
  intro l hnd hall
  have hsub : l ⊆ [Slot.filled (.lit (.integer 1))] := by
    intro c hc
    rcases hall c hc with ⟨h | h, hv⟩
    · simp [h]
    · simp [h, Slot.hasValue] at hv
  exact List.Nodup.length_le_of_subset hnd hsub

example (x : Value NodeId) :
    ¬ Test.Holds vt .consistent (fun c => c = .absent ∨ c = .filled x) :=
  fun h => h ⟨⟨x, Or.inr rfl⟩, .absent, Or.inl rfl, rfl⟩

example (x : Value NodeId) :
    ¬ Test.Holds vt .consistent (fun c => c = .unknown none ∨ c = .filled x) :=
  fun h => h ⟨⟨x, Or.inr rfl⟩, .unknown none, Or.inl rfl, rfl⟩

example : Test.Holds vt .consistent (fun c => c = .unknown none ∨ c = .unknown (some ⟨3⟩)) := by
  rintro ⟨⟨x, hx⟩, -⟩
  simp at hx

example : Test.Holds vt .consistent (fun c => c = .unknown none ∨ c = .absent) := by
  rintro ⟨⟨x, hx⟩, -⟩
  simp at hx

example : Test.Holds vt .consistent (fun c => c = .absent ∨ c = .void ⟨7⟩) := by
  rintro ⟨⟨x, hx⟩, -⟩
  simp at hx

example (x : Value NodeId) :
    Test.Holds vt .consistent (fun c => c = .filled x ∨ c = .void ⟨7⟩) := by
  rintro ⟨-, m, hm, hmark⟩
  rcases hm with rfl | rfl <;> simp [Slot.isMarker] at hmark

end TestLevel

namespace GraphLevel

inductive C where
  | thing
  deriving DecidableEq, Repr

inductive P where
  | p
  deriving DecidableEq, Repr

abbrev S : Schema where
  name := "m"
  shapeNamespace := "http://example.org/m/shapes#"
  Class := C
  Property := P
  classes := [.thing]
  properties := [.p]
  classIri _ := ⟨"http://example.org/m#Thing"⟩
  propertyIri _ := ⟨"http://example.org/m#p"⟩
  range _ := .decimal

def requiredRule : Rule S.Class S.Property :=
  { name := "p-required", target := .classes [.thing], path := .prop .p, test := .minCount 1 }

def rangeRule : Rule S.Class S.Property :=
  { name := "range(p)", target := .subjectsOf .p, path := .prop .p,
    test := .each (.fits .decimal) }

def withCell (c : Slot NodeId Decimal) : Graph S :=
  { types := [(⟨0⟩, .thing)], facts := [⟨⟨0⟩, .p, c⟩] }

def noCell : Graph S := { types := [(⟨0⟩, .thing)] }

def withMisfit : Graph S :=
  { types := [(⟨0⟩, .thing)], misfits := [⟨⟨0⟩, .p, .lit (.integer 7)⟩] }

def iri : NodeId → IRI := fun _ => ⟨""⟩

theorem targets_zero (g : Graph S) (hg : g.types = [(⟨0⟩, .thing)]) :
    g.Targets requiredRule.target ⟨0⟩ :=
  ⟨.thing, List.mem_singleton_self _, by simp [Graph.hasType, Graph.typesOf, hg]; rfl⟩

theorem targets_only_zero (g : Graph S) (hg : g.types = [(⟨0⟩, .thing)]) (e : NodeId) :
    g.Targets requiredRule.target e → e = ⟨0⟩ := by
  rintro ⟨k, -, hk⟩
  by_cases he : e = ⟨0⟩
  · exact he
  · have hne : ((⟨0⟩ : NodeId) == e) = false := by
      cases h : ((⟨0⟩ : NodeId) == e) with
      | false => rfl
      | true => exact absurd (eq_of_beq h).symm he
    simp [Graph.hasType, Graph.typesOf, hg, hne] at hk

example : ¬ (withCell .absent).Satisfies iri requiredRule := by
  intro h
  obtain ⟨l, -, hlen, hall⟩ := h ⟨0⟩ (targets_zero _ rfl) trivial
  match l, hlen with
  | c :: _, _ =>
    obtain ⟨hr, hv⟩ := hall c (List.mem_cons_self ..)
    have hcells : (withCell .absent).cells ⟨0⟩ .p = [.absent] := by decide
    rw [show requiredRule.path = .prop .p from rfl, Graph.Reach.prop_iff, hcells,
      List.mem_singleton] at hr
    subst hr
    simp [Slot.promisesValue] at hv

example : (withCell (.void ⟨1⟩)).Satisfies iri requiredRule := by
  intro e ht _
  rw [targets_only_zero _ rfl e ht]
  have hcells : (withCell (.void ⟨1⟩)).cells ⟨0⟩ .p = [.void ⟨1⟩] := by decide
  refine ⟨[.void ⟨1⟩], by simp, Nat.le_refl _, ?_⟩
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  refine ⟨?_, rfl⟩
  rw [show requiredRule.path = .prop .p from rfl, Graph.Reach.prop_iff, hcells]
  exact List.mem_singleton_self _

example : ¬ noCell.Satisfies iri requiredRule := by
  intro h
  obtain ⟨l, -, hlen, hall⟩ := h ⟨0⟩ (targets_zero _ rfl) trivial
  match l, hlen with
  | c :: _, _ =>
    obtain ⟨hr, -⟩ := hall c (List.mem_cons_self ..)
    have hcells : noCell.cells ⟨0⟩ .p = [] := by decide
    rw [show requiredRule.path = .prop .p from rfl, Graph.Reach.prop_iff, hcells] at hr
    simp at hr

example : ¬ withMisfit.Satisfies iri rangeRule := by
  intro h
  have hcells : withMisfit.cells ⟨0⟩ .p = [.filled (.lit (.integer 7))] := by decide
  have ht : withMisfit.Targets rangeRule.target ⟨0⟩ := by
    show withMisfit.cells ⟨0⟩ .p ≠ []
    simp [hcells]
  have hr : withMisfit.Reach rangeRule.path (.node ⟨0⟩) (.filled (.lit (.integer 7))) := by
    rw [show rangeRule.path = .prop .p from rfl, Graph.Reach.prop_iff, hcells]
    exact List.mem_singleton_self _
  have hpass := h ⟨0⟩ ht trivial (.lit (.integer 7)) hr
  simp [ValueTest.test, Range.fits, Range.decode] at hpass

example : (withCell .absent).Satisfies iri rangeRule := by
  intro e _ _ x hx
  rw [show rangeRule.path = .prop .p from rfl, Graph.Reach.prop_iff] at hx
  simp [Graph.cells, withCell] at hx
  obtain ⟨_, ⟨rfl, -⟩, hslot⟩ := hx
  nomatch hslot

end GraphLevel
end Statements

open Leanonia

#eval cli2 Plant.ontology Plant.app ["check"]

namespace PlantBroken
open Plant

def degF : IRI := unit "DEG_F"

def extraBase : List (Entry Base.schema) := [
  node (ex "anomaly_90") [.anomaly]
    [has .onEquipment (ex "press_1"), has .temperature ⟨92.5, degF⟩,
     has .vibration ⟨-0.5, mmPerSec⟩],
  node (ex "anomaly_91") [.anomaly]
    [has .temperature ⟨70.0, degC⟩, void .vibration (ex "reading_91")],
  node (ex "anomaly_92") [.anomaly]
    [has .onEquipment (ex "anomaly_85"), has .temperature ⟨75.0, degC⟩,
     has .vibration ⟨1.0, mmPerSec⟩],
  node (ex "press_2") [.equipment] [.raw .label (.filled (.lit (.integer 7))), absent .label] ]

def extraSafety : List (Entry Safety.schema) :=
  [node (ex "anomaly_90") [.hazard] [has .severity "extreme"]]

def records : Records ontology where
  base := Plant.records.base ++ extraBase
  aspects
    | .safety => Plant.records.aspects .safety ++ extraSafety
    | a => Plant.records.aspects a

def app : App ontology := { data := records }

end PlantBroken

#eval cli2 Plant.ontology PlantBroken.app ["check"]
#eval cli2 Plant.ontology PlantBroken.app ["check", "--json"]

#eval cli2 Library.ontology Library.app ["check"]
#eval cli2 Library.ontology { Library.app with data := Library.beforeHandOver } ["check"]

#eval cli2 Caffeine.ontology { data := Caffeine.invalidRecords } ["check"]

namespace Slots

def ex (s : String) : IRI := ⟨"http://example.org/slots/data#" ++ s⟩
def slt (s : String) : IRI := ⟨"http://example.org/slots#" ++ s⟩

inductive Class where
  | sample
  deriving DecidableEq, Repr

inductive Property where
  | mass | label
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/slots/shapes#"
  Class := Class
  Property := Property
  classes := [.sample]
  properties := [.mass, .label]
  classIri | .sample => slt "Sample"
  propertyIri
    | .mass => slt "mass"
    | .label => slt "label"
  range
    | .mass => .decimal
    | .label => .string
  slots | .sample => [.label]
  rules := [
    { name := "mass-required", target := .classes [.sample], path := .prop .mass,
      test := .minCount 1 } ]

abbrev ontology : Ontology := .single "slots" schema [("ex", "http://example.org/slots/data#")]

def records : Records ontology where
  base := [
    node (ex "s_filled") [.sample] [has .mass 5.0, has .label "A"],
    node (ex "s_unknown") [.sample] [unknown .mass, unknown .label],
    node (ex "s_absent") [.sample] [absent .mass, absent .label],
    node (ex "s_void") [.sample] [void .mass (ex "v_mass"), void .label (ex "v_label")],
    node (ex "s_missing") [.sample],
    node (ex "s_misfit") [.sample]
      [.raw .mass (.filled (.lit (.string "heavy"))), .raw .label (.filled (.lit (.integer 7)))],
    node (ex "s_mixed") [.sample] [has .mass 5.0, absent .mass, has .label "B"] ]

def app : App ontology := { data := records }

end Slots

#eval cli2 Slots.ontology Slots.app ["check"]
#eval cli2 Slots.ontology Slots.app ["check", "--json"]
#eval IO.print (Util.jsonString "tab\tquote\"unit\u001f")
#eval cli2 Slots.ontology Slots.app ["check", "--yaml"]

#guard (Check.Test.judge (fun (_ : ValueTest Unit) _ => true) .consistent
  [.filled (.lit (.decimal 5)), .absent]).isSome
#guard (Check.Test.judge (fun (_ : ValueTest Unit) _ => true) .consistent
  [.unknown none, .unknown (some ⟨3⟩)]).isNone
#guard (Check.Test.judge (fun (_ : ValueTest Unit) _ => true) .consistent
  [.unknown none, .absent]).isNone
#guard (Check.Test.judge (fun (_ : ValueTest Unit) _ => true) .consistent
  [.absent, .void ⟨7⟩]).isNone
#guard (Check.Test.judge (fun (_ : ValueTest Unit) _ => true) .consistent
  [.filled (.lit (.decimal 5)), .void ⟨7⟩]).isNone

namespace Books

def bk (s : String) : IRI := ⟨"http://example.org/books#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/books/data#" ++ s⟩

inductive Class where
  | item
  deriving DecidableEq, Repr

inductive Property where
  | title | isbn
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/books/shapes#"
  Class := Class
  Property := Property
  classes := [.item]
  properties := [.title, .isbn]
  classIri | .item => bk "Item"
  propertyIri
    | .title => bk "title"
    | .isbn => bk "isbn"
  range
    | .title => .string
    | .isbn => .string
  slots | .item => [.title, .isbn]
  rules := [
    { name := "isbn-unique", target := .classes [.item], path := .seq (.prop .isbn) (.inv .isbn),
      test := .maxCount 1, message := "an ISBN identifies one item" } ]

abbrev ontology : Ontology := .single "books" schema [("ex", "http://example.org/books/data#")]

def records : Records ontology where
  base := [
    node (ex "book_1") [.item] [has .title "Dune", has .isbn "978-0441013593"],
    node (ex "book_2") [.item] [has .title "Dune", has .isbn "978-0441013593"],
    node (ex "book_3") [.item] [has .title "Emma", has .isbn "978-0141439587"],
    node (ex "book_4") [.item] [has .title "Notes", unknown .isbn] ]

def app : App ontology := { data := records }

end Books

#eval cli2 Books.ontology Books.app ["check"]

#print axioms Util.mem_group
#print axioms Ontology.mem_contexts
#print axioms Graph.Reach.prop_iff
#print axioms Statements.GraphLevel.targets_only_zero
#print axioms Statements.ac09_check_sound

def main (args : List String) : IO UInt32 := cli2 Slots.ontology Slots.app args
