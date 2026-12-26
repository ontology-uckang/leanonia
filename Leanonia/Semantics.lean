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

def void? {Ref α : Type} : Slot Ref α → Option Ref
  | .void v => some v
  | _ => none

end Slot

def Literal.unit? : Literal → Option IRI
  | .quantity q => some q.unit
  | .rawQuantity _ u => u
  | _ => none

def Literal.lexical? : Literal → Option String
  | .string s | .langString s _ | .raw s _ => some s
  | .boolean b => some (if b then "true" else "false")
  | .integer i => some (toString i)
  | .decimal d => some (toString d)
  | .date d => some (toString d)
  | .dateTime t => some t.lexical
  | .quantity _ | .rawQuantity _ _ => none

inductive Magnitude where
  | number (value : Decimal) (unit : Option IRI)
  | date (d : Date)
  | dateTime (t : DateTime)

def Literal.magnitude? : Literal → Option Magnitude
  | .integer i => some (.number ⟨i, 0⟩ none)
  | .decimal d => some (.number d none)
  | .quantity q => some (.number q.value (some q.unit))
  | .rawQuantity (.integer i) u => some (.number ⟨i, 0⟩ u)
  | .rawQuantity (.decimal d) u => some (.number d u)
  | .date d => if d.valid then some (.date d) else none
  | .dateTime t => if t.valid then some (.dateTime t) else none
  | _ => none

def Decimal.cmp (a b : Decimal) : Ordering :=
  compare (a.mantissa * 10 ^ b.scale) (b.mantissa * 10 ^ a.scale)

def Literal.order? (x k : Literal) : Option Ordering :=
  match x.magnitude?, k.magnitude? with
  | some (.number a _), some (.number b none) => some (Decimal.cmp a b)
  | some (.number a u), some (.number b (some v)) =>
    if u == some v then some (Decimal.cmp a b) else none
  | some (.date a), some (.date b) => some (compare a b)
  | some (.dateTime a), some (.dateTime b) => a.cmp? b
  | _, _ => none

def orderTest (accepts : Ordering → Bool) (k : Literal) : Value NodeId → Bool
  | .lit l => match l.order? k with
    | some o => accepts o
    | none => false
  | .node _ => false

def Literal.plain? (l : Literal) : Option Magnitude :=
  match l with
  | .quantity _ | .rawQuantity _ _ => none
  | _ => l.magnitude?

def pairOrder? : Value NodeId → Value NodeId → Option Ordering
  | .lit a, .lit b => match a.plain?, b.plain? with
    | some (.number x _), some (.number y _) => some (Decimal.cmp x y)
    | some (.date x), some (.date y) => some (compare x y)
    | some (.dateTime x), some (.dateTime y) => x.cmp? y
    | _, _ => none
  | _, _ => none

def before (strict : Bool) (x y : Value NodeId) : Bool :=
  match pairOrder? x y with
  | some .lt => true
  | some .eq => !strict
  | _ => false

def inSet (allowed : List (Char × Char)) (ch : Char) : Bool :=
  allowed.any fun (lo, hi) => lo ≤ ch && ch ≤ hi

def stringTest (iri : NodeId → IRI) (ok : String → Bool) : Value NodeId → Bool
  | .lit l => l.lexical?.any ok
  | .node e => ok (iri e).val

def ValueTest.atom {C P : Type} (hasType : NodeId → C → Bool) (iri : NodeId → IRI) :
    ValueTest C P → Value NodeId → Bool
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
  | .minLength n, x => stringTest iri (n ≤ ·.length) x
  | .maxLength n, x => stringTest iri (·.length ≤ n) x
  | .pattern allowed min max, x => stringTest iri (fun s =>
      min ≤ s.length && max.all (s.length ≤ ·) && s.toList.all (inSet allowed)) x
  | .not _, _ | .and _ _, _ | .or _ _, _ | .property _ _, _ => false

namespace Graph
variable {S : Schema}

def hasType (g : Graph S) (n : NodeId) (c : S.Class) : Bool :=
  (g.typesOf n).any (S.isSubclass · c)

-- ANCHOR: reach
inductive Reach (g : Graph S) : Path S.Property → Value NodeId → Cell → Prop
  | prop {p : S.Property} {e : NodeId} {c : Cell} :
      c ∈ g.cells e p → Reach g (.prop p) (.node e) c
  | inv {p : S.Property} {v : Value NodeId} {x : NodeId} :
      Slot.filled v ∈ g.cells x p → Reach g (.inv p) v (.filled (.node x))
  | seq {a b : Path S.Property} {v w : Value NodeId} {c : Cell} :
      Reach g a v (.filled w) → Reach g b w c → Reach g (.seq a b) v c
  | seqEnd {a b : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → c.filled? = none → b.nullable = true → Reach g (.seq a b) v c
  | altLeft {a b : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → Reach g (.alternative a b) v c
  | altRight {a b : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g b v c → Reach g (.alternative a b) v c
  | plusOne {a : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → Reach g (.plus a) v c
  | plusMore {a : Path S.Property} {v w : Value NodeId} {c : Cell} :
      Reach g a v (.filled w) → Reach g (.plus a) w c → Reach g (.plus a) v c
  | starZero {a : Path S.Property} {v : Value NodeId} : Reach g (.zeroOrMore a) v (.filled v)
  | starMore {a : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g (.plus a) v c → Reach g (.zeroOrMore a) v c
-- ANCHOR_END: reach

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

structure Frame (C P : Type) where
  hasType : NodeId → C → Bool
  iri : NodeId → IRI
  reach : Path P → Value NodeId → Cell → Prop

mutual

-- ANCHOR: value-reads
def ValueTest.Reads {C P : Type} (F : Frame C P) (sure : Bool) :
    ValueTest C P → Value NodeId → Prop
  | .not t, x => ¬ ValueTest.Reads F (!sure) t x
  | .and a b, x => ValueTest.Reads F sure a x ∧ ValueTest.Reads F sure b x
  | .or a b, x => ValueTest.Reads F sure a x ∨ ValueTest.Reads F sure b x
  | .property path t, x => Test.Reads F sure t x (F.reach path x)
  | t, x => t.atom F.hasType F.iri x = true
-- ANCHOR_END: value-reads

-- ANCHOR: test-holds
def Test.Reads {C P : Type} (F : Frame C P) (sure : Bool) :
    Test C P → Value NodeId → (Cell → Prop) → Prop
  | .stated, _, V => ∃ c, V c
  | .minCount n, _, V =>
    Count.AtLeast n (fun c => V c ∧ (if sure then Slot.hasValue c else Slot.promisesValue c) = true)
  | .maxCount n, _, V =>
    Count.AtMost n (fun c => V c ∧ (if sure then Slot.promisesValue c else Slot.hasValue c) = true)
  | .each t, _, V =>
    if sure then (∀ x, V (.filled x) → ValueTest.Reads F sure t x) ∧ ∀ v, ¬ V (.void v)
    else ∀ x, V (.filled x) → ValueTest.Reads F sure t x
  | .minCountOf n t, _, V => Count.AtLeast n fun c => V c ∧ match c with
    | .filled x => ValueTest.Reads F sure t x
    | .unknown _ => True
    | .absent => False
    | .void _ => sure = false
  | .maxCountOf n t, _, V => Count.AtMost n fun c => V c ∧ match c with
    | .filled x => ValueTest.Reads F (!sure) t x
    | .void _ => sure = true
    | _ => False
  | .consistent, _, V =>
    ¬ ((if sure then (∃ x, V (.filled x)) ∨ ∃ v, V (.void v) else ∃ x, V (.filled x)) ∧
      ∃ m, V m ∧ Slot.isMarker m = true)
  | .equals p, e, V =>
    (∀ x, V (.filled x) ↔ F.reach (.prop p) e (.filled x)) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .disjoint p, e, V =>
    (∀ x, ¬ (V (.filled x) ∧ F.reach (.prop p) e (.filled x))) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .lessThan p, e, V =>
    (∀ x y, V (.filled x) → F.reach (.prop p) e (.filled y) → before true x y = true) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .lessThanOrEquals p, e, V =>
    (∀ x y, V (.filled x) → F.reach (.prop p) e (.filled y) → before false x y = true) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .not t, e, V => ¬ Test.Reads F (!sure) t e V

end

def Test.Holds {C P : Type} (F : Frame C P) : Test C P → Value NodeId → (Cell → Prop) → Prop :=
  Test.Reads F false

def Test.Settled {C P : Type} (F : Frame C P) : Test C P → Value NodeId → (Cell → Prop) → Prop :=
  Test.Reads F true
-- ANCHOR_END: test-holds

@[simp] def ValueTest.Holds {C P : Type} (F : Frame C P) (t : ValueTest C P) (x : Value NodeId) : Prop :=
  t.Reads F false x

theorem Count.atLeast_mono {n : Nat} {A B : Cell → Prop} (h : ∀ c, A c → B c) :
    Count.AtLeast n A → Count.AtLeast n B :=
  fun ⟨l, hl, hn, hall⟩ => ⟨l, hl, hn, fun c hc => h c (hall c hc)⟩

theorem Count.atMost_anti {n : Nat} {A B : Cell → Prop} (h : ∀ c, B c → A c) :
    Count.AtMost n A → Count.AtMost n B :=
  fun hA l hl hall => hA l hl fun c hc => h c (hall c hc)

theorem Count.atLeast_congr {n : Nat} {A B : Cell → Prop} (h : ∀ c, A c ↔ B c) :
    Count.AtLeast n A ↔ Count.AtLeast n B := by
  have hAB : A = B := funext fun c => propext (h c)
  rw [hAB]

theorem Count.atMost_congr {n : Nat} {A B : Cell → Prop} (h : ∀ c, A c ↔ B c) :
    Count.AtMost n A ↔ Count.AtMost n B := by
  have hAB : A = B := funext fun c => propext (h c)
  rw [hAB]

mutual

theorem ValueTest.reads_mono {C P : Type} (F : Frame C P) :
    ∀ (t : ValueTest C P) (x : Value NodeId), t.Reads F true x → t.Reads F false x
  | .not t, x => by
    simp only [ValueTest.Reads, Bool.not_true, Bool.not_false]
    exact fun h h' => h (ValueTest.reads_mono F t x h')
  | .and a b, x => by
    simp only [ValueTest.Reads]
    exact fun ⟨ha, hb⟩ => ⟨ValueTest.reads_mono F a x ha, ValueTest.reads_mono F b x hb⟩
  | .or a b, x => by
    simp only [ValueTest.Reads]
    exact fun h => h.imp (ValueTest.reads_mono F a x) (ValueTest.reads_mono F b x)
  | .property _ t, x => by
    simp only [ValueTest.Reads]
    exact Test.reads_mono F t x _
  | .isA _, _ | .fits _, _ | .unitIn _, _ | .atLeast _, _ | .atMost _, _ | .greaterThan _, _
  | .lessThan _, _ | .oneOf _, _ | .minLength _, _ | .maxLength _, _ | .pattern _ _ _, _ =>
    fun h => h

theorem Test.reads_mono {C P : Type} (F : Frame C P) :
    ∀ (t : Test C P) (e : Value NodeId) (V : Cell → Prop),
      t.Reads F true e V → t.Reads F false e V
  | .stated, _, _ => fun h => h
  | .minCount _, _, _ => by
    simp only [Test.Reads, ite_true, ite_false, Bool.false_eq_true]
    refine Count.atLeast_mono fun c ⟨hc, h⟩ => ⟨hc, ?_⟩
    cases c <;> simp_all [Slot.hasValue, Slot.promisesValue]
  | .maxCount _, _, _ => by
    simp only [Test.Reads, ite_true, ite_false, Bool.false_eq_true]
    refine Count.atMost_anti fun c ⟨hc, h⟩ => ⟨hc, ?_⟩
    cases c <;> simp_all [Slot.hasValue, Slot.promisesValue]
  | .each t, _, _ => by
    simp only [Test.Reads, ite_true, ite_false, Bool.false_eq_true]
    exact fun ⟨h, _⟩ x hx => ValueTest.reads_mono F t x (h x hx)
  | .minCountOf _ t, _, _ => by
    simp only [Test.Reads]
    refine Count.atLeast_mono fun c ⟨hc, h⟩ => ⟨hc, ?_⟩
    cases c with
    | filled x => exact ValueTest.reads_mono F t x h
    | unknown _ => trivial
    | absent => exact h
    | void _ => trivial
  | .maxCountOf _ t, _, _ => by
    simp only [Test.Reads]
    refine Count.atMost_anti fun c ⟨hc, h⟩ => ⟨hc, ?_⟩
    cases c with
    | filled x => exact ValueTest.reads_mono F t x h
    | unknown _ => exact h
    | absent => exact h
    | void _ => trivial
  | .consistent, _, _ => fun h ⟨hf, hm⟩ => h ⟨Or.inl hf, hm⟩
  | .equals _, _, _ | .disjoint _, _, _ | .lessThan _, _, _ | .lessThanOrEquals _, _, _ =>
    fun h => ⟨h.1, by simp⟩
  | .not t, e, V => fun h h' => h (Test.reads_mono F t e V h')

end

theorem Test.not_holds_iff {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId)
    (V : Cell → Prop) : (Test.not t).Holds F e V ↔ ¬ t.Settled F e V :=
  Iff.rfl

theorem Test.not_settled_iff {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId)
    (V : Cell → Prop) : (Test.not t).Settled F e V ↔ ¬ t.Holds F e V :=
  Iff.rfl

namespace Graph
variable {S : Schema}

def frame (g : Graph S) (iri : NodeId → IRI) : Frame S.Class S.Property :=
  { hasType := g.hasType, iri, reach := g.Reach }

-- ANCHOR: when
def When (g : Graph S) (iri : NodeId → IRI) (sure : Bool) :
    Condition S.Class S.Property → NodeId → Prop
  | .always, _ => True
  | .is c, e => g.hasType e c = true
  | .some path t, e => ∃ x, g.Reach path (.node e) (.filled x) ∧ t.Reads (g.frame iri) sure x
  | .not c, e => ¬ g.When iri (!sure) c e
  | .and a b, e => g.When iri sure a e ∧ g.When iri sure b e
  | .or a b, e => g.When iri sure a e ∨ g.When iri sure b e

def Targets (g : Graph S) : Target S.Class S.Property → NodeId → Prop
  | .classes cs, e => ∃ c ∈ cs, g.hasType e c = true
  | .subjectsOf p, e => g.cells e p ≠ []
  | .objectsOf p, e => ∃ s, Slot.filled (.node e) ∈ g.cells s p

def Holds (g : Graph S) (iri : NodeId → IRI) (r : Rule S.Class S.Property) (e : NodeId) : Prop :=
  g.When iri true r.when e → r.test.Holds (g.frame iri) (.node e) (g.Reach r.path (.node e))
-- ANCHOR_END: when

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
  (∃ c, gs.base.hasType e c = true) ∧ gs.base.When iri true b.when e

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
