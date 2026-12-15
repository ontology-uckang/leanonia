import Leanonia.Event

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

-- ANCHOR: test-holds
def Test.Holds {C : Type} (vt : ValueTest C → Value NodeId → Bool) :
    Test C → (Cell → Prop) → Prop
  | .stated, V => ∃ c, V c
  | .minCount n, V => Count.AtLeast n (fun c => V c ∧ Slot.promisesValue c = true)
  | .maxCount n, V => Count.AtMost n (fun c => V c ∧ Slot.hasValue c = true)
  | .each t, V => ∀ x, V (.filled x) → vt t x = true
  | .minCountOf n t, V => Count.AtLeast n (fun c => V c ∧ Slot.mayMatch (vt t) c = true)
  | .maxCountOf n t, V => Count.AtMost n (fun c => V c ∧ Slot.passes (vt t) c = true)
  | .consistent, V => ¬ ((∃ x, V (.filled x)) ∧ ∃ m, V m ∧ Slot.isMarker m = true)
-- ANCHOR_END: test-holds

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

def Entity (g : Graph S) (n : NodeId) : Prop :=
  (∃ k, (n, k) ∈ g.types) ∨ ∃ p c, c ∈ g.cells n p

-- ANCHOR: classified
def Matches (g : Graph S) (M : NodeId → S.Class → Prop) :
    ClassExpr S.Class S.Property → Value NodeId → Prop
  | .cls c, .node n => M n c
  | .cls _, .lit _ => False
  | .and a b, v => g.Matches M a v ∧ g.Matches M b v
  | .some path e, v => ∃ x, g.Reach path v (.filled x) ∧ g.Matches M e x

def Derives (g : Graph S) (M : NodeId → S.Class → Prop) (n : NodeId) (k : S.Class) : Prop :=
  g.hasType n k = true ∨
    (g.Entity n ∧ ∃ d ∈ S.defs, S.isSubclass d.cls k = true ∧ g.Matches M d.expr (.node n))

def Closed (g : Graph S) (M : NodeId → S.Class → Prop) : Prop :=
  ∀ n k, g.Derives M n k → M n k

def Classified (g : Graph S) (n : NodeId) (k : S.Class) : Prop :=
  ∀ M, g.Closed M → M n k
-- ANCHOR_END: classified

end Graph

def Dataset.RulesHold {O : Ontology} (d : Dataset O) : Prop :=
  ∀ c : Context O.Aspect, ∀ r ∈ (O.schemaOf c).allRules, (d.view.get c).Satisfies d.iri r

def Dataset.VoidsAlone {O : Ontology} (d : Dataset O) : Prop :=
  ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property) (v : NodeId)
    (x : Value NodeId), d.live e = true → Slot.void v ∈ (d.graphs.get c).cells e p →
      Slot.filled x ∉ (d.graphs.get c).cells e p

abbrev Bind (O : Ontology) := Binding O.base O.Aspect O.schema

namespace Graphs
variable {O : Ontology}

-- ANCHOR: binds
def Active (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  (∃ c, gs.base.hasType e c = true) ∧ gs.base.When iri b.when e

def Binds (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  gs.Active iri b e →
    (gs.aspects b.left).hasType e b.leftClass = (gs.aspects b.right).hasType e b.rightClass
-- ANCHOR_END: binds

end Graphs

def Dataset.Active {O : Ontology} (d : Dataset O) (b : Bind O) (e : NodeId) : Prop :=
  d.view.Active d.iri b e

def Dataset.BindingsHold {O : Ontology} (d : Dataset O) : Prop :=
  ∀ b ∈ O.bindings, ∀ e, d.view.Binds d.iri b e

-- ANCHOR: satisfies
structure Dataset.Satisfies {O : Ontology} (d : Dataset O) : Prop where
  rules : d.RulesHold
  voids : d.VoidsAlone
  events : d.EventsHold
  bindings : d.BindingsHold
-- ANCHOR_END: satisfies

end Leanonia
