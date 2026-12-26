import Leanonia.Shacl
import Leanonia.CheckSound

namespace Leanonia.Shacl

section Model
variable {B : Type}

inductive PathValue (G : DataGraph B) : PropertyPath → Term B → Term B → Prop
  | pred {s : Node B} {p : IRI} {o : Term B} :
      ⟨s, p, o⟩ ∈ G → PathValue G (.pred p) (.node s) o
  | inv {s : Node B} {p : IRI} {o : Term B} :
      ⟨s, p, o⟩ ∈ G → PathValue G (.inv p) o (.node s)
  | seq {a b : PropertyPath} {x m y : Term B} :
      PathValue G a x m → PathValue G b m y → PathValue G (.seq a b) x y
  | left {a b : PropertyPath} {x y : Term B} :
      PathValue G a x y → PathValue G (.alternative a b) x y
  | right {a b : PropertyPath} {x y : Term B} :
      PathValue G b x y → PathValue G (.alternative a b) x y
  | one {a : PropertyPath} {x y : Term B} : PathValue G a x y → PathValue G (.oneOrMore a) x y
  | more {a : PropertyPath} {x m y : Term B} :
      PathValue G a x m → PathValue G (.oneOrMore a) m y → PathValue G (.oneOrMore a) x y
  | zero {a : PropertyPath} {x : Term B} : PathValue G (.zeroOrMore a) x x
  | plus {a : PropertyPath} {x y : Term B} :
      PathValue G (.oneOrMore a) x y → PathValue G (.zeroOrMore a) x y

theorem pathValue_seq {G : DataGraph B} {a b : PropertyPath} {x y : Term B} :
    PathValue G (.seq a b) x y ↔ ∃ m, PathValue G a x m ∧ PathValue G b m y := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 => exact ⟨_, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    exact .seq h1 h2

theorem pathValue_alternative {G : DataGraph B} {a b : PropertyPath} {x y : Term B} :
    PathValue G (.alternative a b) x y ↔ PathValue G a x y ∨ PathValue G b x y := by
  constructor
  · intro h
    cases h with
    | left h => exact Or.inl h
    | right h => exact Or.inr h
  · rintro (h | h)
    · exact .left h
    · exact .right h

theorem pathValue_zeroOrMore {G : DataGraph B} {a : PropertyPath} {x y : Term B} :
    PathValue G (.zeroOrMore a) x y ↔ y = x ∨ PathValue G (.oneOrMore a) x y := by
  constructor
  · intro h
    cases h with
    | zero => exact Or.inl rfl
    | plus h => exact Or.inr h
  · rintro (rfl | h)
    · exact .zero
    · exact .plus h

theorem oneOrMore_self {G : DataGraph B} {a : PropertyPath} {x : Term B}
    (h : ∀ y, PathValue G a x y → y = x) (y : Term B) :
    PathValue G (.oneOrMore a) x y ↔ PathValue G a x y := by
  constructor
  · intro hp
    generalize hP : PropertyPath.oneOrMore a = P at hp
    induction hp with
    | one h1 =>
      cases hP
      exact h1
    | more h1 _ _ ih2 =>
      cases hP
      obtain rfl := h _ h1
      exact ih2 h rfl
    | _ => cases hP
  · exact .one

inductive SubClass (G : DataGraph B) : IRI → IRI → Prop
  | refl (c : IRI) : SubClass G c c
  | step {c d e : IRI} :
      ⟨.iri c, subClassOf, .node (.iri d)⟩ ∈ G → SubClass G d e → SubClass G c e

def InstanceOf (G : DataGraph B) (x : Term B) (c : IRI) : Prop :=
  ∃ n k, x = .node n ∧ ⟨n, rdfType, .node (.iri k)⟩ ∈ G ∧ SubClass G k c

def AtLeast {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ l : List α, l.Nodup ∧ n ≤ l.length ∧ ∀ x ∈ l, P x

def AtMost {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∀ l : List α, l.Nodup → (∀ x ∈ l, P x) → l.length ≤ n

def Xsd.accepts : Xsd → Literal → Bool
  | .string, .string _ => true
  | .langString, .langString _ _ => true
  | .boolean, .boolean _ => true
  | .integer, .integer _ => true
  | .decimal, .decimal _ => true
  | .date, .date d => d.valid
  | .dateTime zoned, .dateTime t => t.valid && t.zoned == zoned
  | .double, .raw lexical dt => dt == Rdf.xsd "double" && (Lexical.parseDouble lexical).isSome
  | _, _ => false

def literalNumber? : Literal → Option Decimal
  | .integer i => some ⟨i, 0⟩
  | .decimal d => some d
  | .raw lexical dt => if dt == Rdf.xsd "double" then Lexical.parseDouble lexical else none
  | _ => none

def Op.accepts : Op → Ordering → Bool
  | .minInclusive, o => o != .lt
  | .maxInclusive, o => o != .gt
  | .minExclusive, o => o == .gt
  | .maxExclusive, o => o == .lt

def Op.holds (op : Op) (l : Literal) : Bound → Bool
  | .number b => match literalNumber? l with
    | some a => op.accepts (Decimal.cmp a b)
    | none => false
  | .date b => match l with
    | .date d => d.valid && op.accepts (compare d b)
    | _ => false
  | .dateTime b => match l with
    | .dateTime t => t.valid && (t.cmp? b).any op.accepts
    | _ => false

def literalOrder? (a b : Literal) : Option Ordering :=
  match literalNumber? a, literalNumber? b with
  | some x, some y => some (Decimal.cmp x y)
  | _, _ => match a, b with
    | .date x, .date y => if x.valid && y.valid then some (compare x y) else none
    | .dateTime x, .dateTime y => if x.valid && y.valid then x.cmp? y else none
    | .string x, .string y => some (compare x y)
    | _, _ => none

def termBefore (strict : Bool) : Term B → Term B → Bool
  | .lit a, .lit b => match literalOrder? a b with
    | some .lt => true
    | some .eq => !strict
    | _ => false
  | _, _ => false

def termText? : Term B → Option String
  | .node (.iri i) => some (blankEntity i)
  | .node (.blank _) => none
  | .lit l => match litTerm l with
    | .typed s _ | .lang s _ => some s
    | .node _ => none

def Conforms (G : DataGraph B) : Shape → Term B → Prop
  | .any, _ => True
  | .cls c, x => InstanceOf G x c
  | .datatype dt, x => ∃ l, x = .lit l ∧ dt.accepts l = true
  | .isNode, x => ∃ n, x = .node n
  | .isIri, x => ∃ i, x = .node (.iri i)
  | .hasValue v, x => x = Term.ofValue v
  | .memberOf vs, x => ∃ v ∈ vs, x = Term.ofValue v
  | .compare op b, x => ∃ l, x = .lit l ∧ op.holds l b = true
  | .minLength n, x => ∃ s, termText? x = some s ∧ n ≤ s.length
  | .maxLength n, x => ∃ s, termText? x = some s ∧ s.length ≤ n
  | .pattern allowed min max, x => ∃ s, termText? x = some s ∧ min ≤ s.length ∧
      (∀ m, max = some m → s.length ≤ m) ∧ ∀ ch ∈ s.toList, ∃ r ∈ allowed, r.1 ≤ ch ∧ ch ≤ r.2
  | .not s, x => ¬ Conforms G s x
  | .and a b, x => Conforms G a x ∧ Conforms G b x
  | .or a b, x => Conforms G a x ∨ Conforms G b x
  | .count path s min max, x =>
    AtLeast min (fun y => PathValue G path x y ∧ Conforms G s y) ∧
      ∀ m, max = some m → AtMost m (fun y => PathValue G path x y ∧ Conforms G s y)
  | .all path s, x => ∀ y, PathValue G path x y → Conforms G s y
  | .pair .equals path p, x => ∀ y, PathValue G path x y ↔ PathValue G (.pred p) x y
  | .pair .disjoint path p, x => ∀ y, ¬ (PathValue G path x y ∧ PathValue G (.pred p) x y)
  | .pair .lessThan path p, x =>
    ∀ y z, PathValue G path x y → PathValue G (.pred p) x z → termBefore true y z = true
  | .pair .lessThanOrEquals path p, x =>
    ∀ y z, PathValue G path x y → PathValue G (.pred p) x z → termBefore false y z = true
  | .node s, x => Conforms G s x

def Focus (G : DataGraph B) : TargetDecl → Term B → Prop
  | .cls c, x => InstanceOf G x c
  | .subjectsOf p, x => ∃ s o, x = .node s ∧ ⟨s, p, o⟩ ∈ G
  | .objectsOf p, x => ∃ s, ⟨s, p, x⟩ ∈ G

def Violates (G : DataGraph B) (s : NamedShape) (focus : Term B) : Prop :=
  (∃ t ∈ s.targets, Focus G t focus) ∧ ¬ Conforms G s.body focus

def Violation (G : DataGraph B) (shapes : List NamedShape) (shape : IRI) (focus : Term B) :
    Prop :=
  ∃ s ∈ shapes, s.iri = shape ∧ Violates G s focus

end Model

structure SchemaOk (S : Schema) : Prop where
  classIri_inj : ∀ a b, S.classIri a = S.classIri b → a = b
  propertyIri_inj : ∀ a b, S.propertyIri a = S.propertyIri b → a = b
  property_not_reserved : ∀ p, S.propertyIri p ∉ reservedProperties
  class_not_reserved : ∀ c, S.classIri c ∉ reservedClasses
  paths : ∀ r ∈ S.allRules, ruleExportable r = true
  values : ∀ r ∈ S.allRules, r.listed.any Value.isQuantity = false

section
variable {S : Schema}

-- ANCHOR: data-ok
def HasNode (g : Graph S) (n : NodeId) : Prop :=
  g.Entity n ∨ ∃ s p, Slot.filled (.node n) ∈ g.cells s p

def Unmixed (V : Cell → Prop) : Prop :=
  (∃ x, V (.filled x)) → ∀ c, V c → ∃ x, c = .filled x

inductive Nested (g : Graph S) (r : Rule S.Class S.Property) :
    Leanonia.Path S.Property × Test S.Class S.Property × Value NodeId → Prop
  | target {e : NodeId} : g.Targets r.target e → Nested g r (r.path, r.test, .node e)
  | condition {e : NodeId} {path π : Leanonia.Path S.Property} {v : ValueTest S.Class S.Property}
      {t : Test S.Class S.Property} {y : Value NodeId} :
      g.Targets r.target e → (path, v) ∈ r.when.pathTests → (π, t) ∈ valueProperties v →
      g.Reach path (.node e) (.filled y) → Nested g r (π, t, y)
  | property {path π : Leanonia.Path S.Property} {s t : Test S.Class S.Property}
      {v : ValueTest S.Class S.Property} {x y : Value NodeId} :
      Nested g r (path, s, x) → v ∈ s.valueTests → (π, t) ∈ valueProperties v →
      g.Reach path x (.filled y) → Nested g r (π, t, y)

def ComparedOk (g : Graph S) : Prop :=
  ∀ r ∈ S.allRules, ∀ π t x, Nested g r (π, t, x) → ∀ op p, comparison? t = some (op, p) →
    ∀ σ ∈ [π, .prop p], Unmixed (g.Reach σ x) ∧ ∀ c, g.Reach σ x c → op.refuses c = false

def Named (iri : NodeId → IRI) (V : Cell → Prop) : Prop :=
  ∀ n, V (.filled (.node n)) → (iri n).val.startsWith "_:" = false

def MeasuredOk (g : Graph S) (iri : NodeId → IRI) : Prop :=
  ∀ r ∈ S.allRules, (∀ π t x, Nested g r (π, t, x) → t.valueTests.any ValueTest.measures = true →
      Named iri (g.Reach π x)) ∧
    ∀ e, g.Targets r.target e → ∀ u ∈ r.when.pathTests, u.2.measures = true →
      Named iri (g.Reach u.1 (.node e))

structure DataOk (g : Graph S) (iri : NodeId → IRI) : Prop where
  unique : ∀ a b, HasNode g a → HasNode g b → iri a = iri b → a = b
  not_absent : ∀ a, HasNode g a → iri a ≠ hrdfAbsent
  compared : ComparedOk g
  years : ∀ e p l, Slot.filled (.lit l) ∈ g.cells e p → outsideYears l = false
  measured : MeasuredOk g iri
-- ANCHOR_END: data-ok

end

section Render
variable {S : Schema} {g : Graph S} {iri : NodeId → IRI}

theorem mem_cellRows {e : NodeId} {p : S.Property} {c : Cell} :
    (e, p, c) ∈ cellRows g ↔ c ∈ g.cells e p := by
  simp only [cellRows, List.mem_flatMap]
  constructor
  · rintro ⟨s, -, h⟩
    exact ((Check.Index.mem_cells_getD g s e p c).mp h).2
  · intro h
    exact ⟨e, Check.Index.mem_subjects_of_cell h, (Check.Index.mem_cells_getD g e e p c).mpr ⟨rfl, h⟩⟩

theorem HasNode.type {n : NodeId} {k : S.Class} (h : (n, k) ∈ g.types) : HasNode g n :=
  Or.inl (Or.inl ⟨k, h⟩)

theorem HasNode.subject {n : NodeId} {p : S.Property} {c : Cell} (h : (n, p, c) ∈ cellRows g) :
    HasNode g n :=
  Or.inl (Or.inr ⟨p, c, mem_cellRows.mp h⟩)

theorem HasNode.value {s n : NodeId} {p : S.Property} (h : (s, p, .filled (.node n)) ∈ cellRows g) :
    HasNode g n :=
  Or.inr ⟨s, p, mem_cellRows.mp h⟩

theorem describe_spec {c : Cell} {t : Triple Blank} (h : t ∈ describe c) :
    (∃ b, t.subject = .blank b) ∧
      (t.predicate = rdfType ∨ t.predicate = numericValue ∨ t.predicate = unitOf) := by
  match c, h with
  | .unknown u, h => simp [describe] at h; subst h; simp
  | .void v, h => simp [describe] at h; subst h; simp
  | .filled (.lit (.quantity q)), h =>
    simp [describe] at h; rcases h with rfl | rfl <;> simp
  | .filled (.lit (.rawQuantity v u)), h =>
    simp only [describe, List.mem_append, List.mem_map, Option.mem_toList,
      Option.map_eq_some_iff] at h
    rcases h with ⟨a, -, rfl⟩ | ⟨w, -, rfl⟩ <;> simp
  | .filled (.node _), h => simp [describe] at h
  | .absent, h => simp [describe] at h
  | .filled (.lit (.string _)), h => simp [describe] at h
  | .filled (.lit (.langString _ _)), h => simp [describe] at h
  | .filled (.lit (.boolean _)), h => simp [describe] at h
  | .filled (.lit (.integer _)), h => simp [describe] at h
  | .filled (.lit (.decimal _)), h => simp [describe] at h
  | .filled (.lit (.date _)), h => simp [describe] at h
  | .filled (.lit (.dateTime _)), h => simp [describe] at h
  | .filled (.lit (.raw _ _)), h => simp [describe] at h

theorem mem_render {t : Triple Blank} : t ∈ render g iri ↔
    (∃ n k, (n, k) ∈ g.types ∧ t = ⟨.iri (iri n), rdfType, .node (.iri (S.classIri k))⟩) ∨
    (∃ e p c, (e, p, c) ∈ cellRows g ∧ t = ⟨.iri (iri e), S.propertyIri p, object iri c⟩) ∨
    (∃ e p c, (e, p, c) ∈ cellRows g ∧ t ∈ describe c) := by
  simp only [render, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ((⟨n, k, h, rfl⟩ | ⟨e, p, c, h, rfl⟩) | ⟨e, p, c, h, ht⟩)
    · exact Or.inl ⟨n, k, h, rfl⟩
    · exact Or.inr (Or.inl ⟨e, p, c, h, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, p, c, h, ht⟩)
  · rintro (⟨n, k, h, rfl⟩ | ⟨e, p, c, h, rfl⟩ | ⟨e, p, c, h, ht⟩)
    · exact Or.inl (Or.inl ⟨n, k, h, rfl⟩)
    · exact Or.inl (Or.inr ⟨e, p, c, h, rfl⟩)
    · exact Or.inr ⟨e, p, c, h, ht⟩

theorem rdfType_ne_subClassOf : rdfType ≠ subClassOf := by
  simp [rdfType, subClassOf, Rdf.rdf]
theorem numericValue_ne_subClassOf : numericValue ≠ subClassOf := by
  simp [numericValue, subClassOf, Rdf.qudt]
theorem unitOf_ne_subClassOf : unitOf ≠ subClassOf := by
  simp [unitOf, subClassOf, Rdf.qudt]
theorem rdfType_ne_numericValue : rdfType ≠ numericValue := by
  simp [rdfType, numericValue, Rdf.rdf, Rdf.qudt]
theorem rdfType_ne_unitOf : rdfType ≠ unitOf := by
  simp [rdfType, unitOf, Rdf.rdf, Rdf.qudt]
theorem numericValue_ne_unitOf : numericValue ≠ unitOf := by
  simp [unitOf, numericValue, Rdf.qudt]
theorem hrdfUnknown_ne_hrdfVoid : hrdfUnknown ≠ hrdfVoid := by
  simp [hrdfUnknown, hrdfVoid, Rdf.hrdf]

theorem SchemaOk.prop_ne (hS : SchemaOk S) (p : S.Property) :
    S.propertyIri p ≠ rdfType ∧ S.propertyIri p ≠ subClassOf ∧ S.propertyIri p ≠ numericValue ∧
      S.propertyIri p ≠ unitOf := by
  have h := hS.property_not_reserved p
  simp only [reservedProperties, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

theorem SchemaOk.class_ne (hS : SchemaOk S) (k : S.Class) :
    S.classIri k ≠ hrdfUnknown ∧ S.classIri k ≠ hrdfVoid := by
  have h := hS.class_not_reserved k
  simp only [reservedClasses, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

theorem mem_render_prop (hS : SchemaOk S) {s : Node Blank} {p : S.Property} {o : RTerm} :
    ⟨s, S.propertyIri p, o⟩ ∈ render g iri ↔
      ∃ e c, (e, p, c) ∈ cellRows g ∧ s = .iri (iri e) ∧ o = object iri c := by
  have hp := hS.prop_ne p
  rw [mem_render]
  constructor
  · rintro (⟨n, k, -, h⟩ | ⟨e, q, c, hr, h⟩ | ⟨e, q, c, hr, ht⟩)
    · simp only [Triple.mk.injEq] at h
      exact absurd h.2.1 hp.1
    · simp only [Triple.mk.injEq] at h
      obtain ⟨rfl, hq, rfl⟩ := h
      cases hS.propertyIri_inj _ _ hq
      exact ⟨e, c, hr, rfl, rfl⟩
    · rcases (describe_spec ht).2 with h | h | h
      · exact absurd h hp.1
      · exact absurd h hp.2.2.1
      · exact absurd h hp.2.2.2
  · rintro ⟨e, c, hr, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨e, p, c, hr, rfl⟩)

theorem mem_render_type (hS : SchemaOk S) {s : Node Blank} {o : RTerm} :
    ⟨s, rdfType, o⟩ ∈ render g iri ↔
      (∃ n k, (n, k) ∈ g.types ∧ s = .iri (iri n) ∧ o = .node (.iri (S.classIri k))) ∨
        ∃ e p c, (e, p, c) ∈ cellRows g ∧ ⟨s, rdfType, o⟩ ∈ describe c := by
  rw [mem_render]
  constructor
  · rintro (⟨n, k, hk, h⟩ | ⟨e, q, c, hr, h⟩ | h)
    · simp only [Triple.mk.injEq] at h
      exact Or.inl ⟨n, k, hk, h.1, h.2.2⟩
    · simp only [Triple.mk.injEq] at h
      exact absurd h.2.1.symm (hS.prop_ne q).1
    · exact Or.inr h
  · rintro (⟨n, k, hk, rfl, rfl⟩ | h)
    · exact Or.inl ⟨n, k, hk, rfl⟩
    · exact Or.inr (Or.inr h)

theorem not_mem_render_subClassOf (hS : SchemaOk S) {s : Node Blank} {o : RTerm} :
    ⟨s, subClassOf, o⟩ ∉ render g iri := by
  rw [mem_render]
  rintro (⟨n, k, -, h⟩ | ⟨e, q, c, -, h⟩ | ⟨e, q, c, -, ht⟩)
  · simp only [Triple.mk.injEq] at h
    exact rdfType_ne_subClassOf h.2.1.symm
  · simp only [Triple.mk.injEq] at h
    exact (hS.prop_ne q).2.1 h.2.1.symm
  · rcases (describe_spec ht).2 with h | h | h
    · exact rdfType_ne_subClassOf h.symm
    · exact numericValue_ne_subClassOf h.symm
    · exact unitOf_ne_subClassOf h.symm

theorem subClass_render (hS : SchemaOk S) {k c : IRI} :
    SubClass (render g iri) k c ↔ k = c := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | step h _ => exact absurd h (not_mem_render_subClassOf hS)
  · rintro rfl
    exact .refl k

theorem instanceOf_render (hS : SchemaOk S) {x : RTerm} {k : IRI} :
    InstanceOf (render g iri) x k ↔ ∃ n, x = .node n ∧ ⟨n, rdfType, .node (.iri k)⟩ ∈ render g iri := by
  simp only [InstanceOf, subClass_render hS]
  constructor
  · rintro ⟨n, k', rfl, h, rfl⟩
    exact ⟨n, rfl, h⟩
  · rintro ⟨n, rfl, h⟩
    exact ⟨n, k, rfl, h, rfl⟩

theorem mem_render_aux (hS : SchemaOk S) {s : Node Blank} {p : IRI} {o : RTerm}
    (hp : p = numericValue ∨ p = unitOf) :
    ⟨s, p, o⟩ ∈ render g iri ↔ ∃ e q c, (e, q, c) ∈ cellRows g ∧ ⟨s, p, o⟩ ∈ describe c := by
  rw [mem_render]
  constructor
  · rintro (⟨n, k, -, h⟩ | ⟨e, q, c, -, h⟩ | h)
    · simp only [Triple.mk.injEq] at h
      rcases hp with rfl | rfl
      · exact absurd h.2.1.symm rdfType_ne_numericValue
      · exact absurd h.2.1.symm rdfType_ne_unitOf
    · simp only [Triple.mk.injEq] at h
      rcases hp with rfl | rfl
      · exact absurd h.2.1.symm (hS.prop_ne q).2.2.1
      · exact absurd h.2.1.symm (hS.prop_ne q).2.2.2
    · exact h
  · exact fun h => Or.inr (Or.inr h)

def CellIn (g : Graph S) (c : Cell) : Prop := ∃ e p, (e, p, c) ∈ cellRows g

def CellOk (g : Graph S) (c : Cell) : Prop :=
  CellIn g c ∨ ∃ n, c = .filled (.node n) ∧ HasNode g n

theorem CellIn.ok {c : Cell} (h : CellIn g c) : CellOk g c := Or.inl h

theorem CellOk.hasNode {n : NodeId} (h : CellOk g (.filled (.node n))) : HasNode g n := by
  rcases h with ⟨e, p, h⟩ | ⟨m, hm, h⟩
  · exact HasNode.value h
  · cases hm
    exact h

theorem CellOk.cellIn {c : Cell} (h : CellOk g c) (hc : ∀ n, c ≠ .filled (.node n)) :
    CellIn g c := by
  rcases h with h | ⟨n, rfl, -⟩
  · exact h
  · exact absurd rfl (hc n)

theorem litObject_ne_iri (l : Literal) (i : IRI) : litObject l ≠ .node (.iri i) := by
  cases l <;> simp [litObject]

theorem object_inj (hD : DataOk g iri) {c c' : Cell} (hc : CellOk g c) (hc' : CellOk g c')
    (h : object iri c = object iri c') : c = c' := by
  rcases c with (⟨n | l⟩ | u | _ | v) <;> rcases c' with (⟨n' | l'⟩ | u' | _ | v') <;>
    (try simp only [object, Term.node.injEq, Node.iri.injEq, Node.blank.injEq,
      Blank.unknown.injEq, Blank.void.injEq, reduceCtorEq] at h)
  all_goals first
    | rfl
    | (subst h; rfl)
    | (rw [hD.unique _ _ hc.hasNode hc'.hasNode h])
    | exact absurd h (hD.not_absent _ hc.hasNode)
    | exact absurd h.symm (hD.not_absent _ hc'.hasNode)
    | exact absurd h (litObject_ne_iri _ _)
    | exact absurd h.symm (litObject_ne_iri _ _)
    | (cases l <;> cases l' <;> simp_all [litObject])
    | (cases l <;> simp [litObject] at h)
    | (cases l' <;> simp [litObject] at h)

theorem object_iri {c : Cell} {i : IRI} (h : object iri c = .node (.iri i)) :
    (∃ n, c = .filled (.node n) ∧ i = iri n) ∨ (c = .absent ∧ i = hrdfAbsent) := by
  rcases c with (⟨n | l⟩ | u | _ | v) <;> simp only [object] at h
  · simp only [Term.node.injEq, Node.iri.injEq] at h
    exact Or.inl ⟨n, rfl, h.symm⟩
  · exact absurd h (litObject_ne_iri l i)
  · simp at h
  · simp only [Term.node.injEq, Node.iri.injEq] at h
    exact Or.inr ⟨rfl, h.symm⟩
  · simp at h

theorem object_blank {c : Cell} {b : Blank} (h : object iri c = .node (.blank b)) :
    (∃ u, c = .unknown u ∧ b = .unknown u) ∨ (∃ v, c = .void v ∧ b = .void v) ∨
      (∃ q, c = .filled (.lit (.quantity q)) ∧ b = .quantity q) ∨
      ∃ v u, c = .filled (.lit (.rawQuantity v u)) ∧ b = .rawQuantity v u := by
  rcases c with (⟨n | l⟩ | u | _ | v) <;> simp only [object] at h
  · simp at h
  · cases l <;> simp [litObject] at h
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl, h.symm⟩))
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))
  · simp at h
    exact Or.inl ⟨u, rfl, h.symm⟩
  · simp at h
  · simp at h
    exact Or.inr (Or.inl ⟨v, rfl, h.symm⟩)

theorem object_lit {c : Cell} {l : Literal} (h : object iri c = .lit l) : c = .filled (.lit l) := by
  rcases c with (⟨n | l'⟩ | u | _ | v) <;> simp only [object] at h
  · simp at h
  · cases l' <;> simp [litObject] at h <;> subst h <;> rfl
  all_goals simp at h

theorem mem_describe_unknown {c : Cell} {u : Option NodeId} {p : IRI} {o : RTerm} :
    ⟨.blank (.unknown u), p, o⟩ ∈ describe c ↔
      c = .unknown u ∧ p = rdfType ∧ o = .node (.iri hrdfUnknown) := by
  rcases c with (⟨n | l⟩ | u' | _ | v)
  · simp [describe]
  · cases l <;> simp [describe]
    all_goals (rename_i w; cases w <;> simp)
  · simp only [describe, List.mem_singleton, Triple.mk.injEq, Node.blank.injEq,
      Blank.unknown.injEq, Slot.unknown.injEq]
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  · simp [describe]
  · simp [describe]

theorem mem_describe_void {c : Cell} {v : NodeId} {p : IRI} {o : RTerm} :
    ⟨.blank (.void v), p, o⟩ ∈ describe c ↔
      c = .void v ∧ p = rdfType ∧ o = .node (.iri hrdfVoid) := by
  rcases c with (⟨n | l⟩ | u | _ | v')
  · simp [describe]
  · cases l <;> simp [describe]
    all_goals (rename_i w; cases w <;> simp)
  · simp [describe]
  · simp [describe]
  · simp only [describe, List.mem_singleton, Triple.mk.injEq, Node.blank.injEq,
      Blank.void.injEq, Slot.void.injEq]
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem mem_describe_quantity {c : Cell} {q : Quantity} {p : IRI} {o : RTerm} :
    ⟨.blank (.quantity q), p, o⟩ ∈ describe c ↔ c = .filled (.lit (.quantity q)) ∧
      ((p = numericValue ∧ o = .lit (.decimal q.value)) ∨ (p = unitOf ∧ o = .node (.iri q.unit))) := by
  rcases c with (⟨n | l⟩ | u | _ | v)
  · simp [describe]
  · cases l
    case quantity q' =>
      simp only [describe, List.mem_cons, List.mem_nil_iff, or_false, Triple.mk.injEq,
        Node.blank.injEq, Blank.quantity.injEq, Slot.filled.injEq, Value.lit.injEq,
        Literal.quantity.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl⟩
    case rawQuantity v w => cases w <;> simp [describe]
    all_goals simp [describe]
  all_goals simp [describe]

theorem mem_describe_rawQuantity {c : Cell} {v : Literal} {u : Option IRI} {p : IRI} {o : RTerm} :
    ⟨.blank (.rawQuantity v u), p, o⟩ ∈ describe c ↔ c = .filled (.lit (.rawQuantity v u)) ∧
      ((p = numericValue ∧ ∃ a ∈ rawAmounts v u, o = .lit a) ∨
        ∃ w, u = some w ∧ p = unitOf ∧ o = .node (.iri w)) := by
  rcases c with (⟨n | l⟩ | u' | _ | v')
  · simp [describe]
  · cases l
    case rawQuantity v' w =>
      simp only [describe, List.mem_append, List.mem_map, Option.mem_toList,
        Option.map_eq_some_iff, Triple.mk.injEq, Node.blank.injEq, Blank.rawQuantity.injEq,
        Slot.filled.injEq, Value.lit.injEq, Literal.rawQuantity.injEq]
      constructor
      · rintro (⟨a, ha, ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨x, hx, ⟨rfl, rfl⟩, rfl, rfl⟩)
        · exact ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, a, ha, rfl⟩⟩
        · exact ⟨⟨rfl, rfl⟩, Or.inr ⟨x, hx, rfl, rfl⟩⟩
      · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, a, ha, rfl⟩ | ⟨x, hx, rfl, rfl⟩⟩
        · exact Or.inl ⟨a, ha, ⟨rfl, rfl⟩, rfl, rfl⟩
        · exact Or.inr ⟨x, hx, ⟨rfl, rfl⟩, rfl, rfl⟩
    case quantity q => simp [describe]
    all_goals simp [describe]
  all_goals simp [describe]

theorem mem_describe_iri {c : Cell} {i : IRI} {p : IRI} {o : RTerm} :
    ⟨.iri i, p, o⟩ ∉ describe c := by
  intro h
  obtain ⟨⟨b, hb⟩, -⟩ := describe_spec h
  cases hb

def amounts : Value NodeId → List RTerm
  | .lit (.quantity q) => [.lit (.decimal q.value)]
  | .lit (.rawQuantity v u) => (rawAmounts v u).map .lit
  | _ => []

def units : Value NodeId → List RTerm
  | .lit (.quantity q) => [.node (.iri q.unit)]
  | .lit (.rawQuantity _ u) => (u.map fun w => .node (.iri w)).toList
  | _ => []

theorem pathValue_pred {G : DataGraph Blank} {p : IRI} {x y : RTerm} :
    PathValue G (.pred p) x y ↔ ∃ s, x = .node s ∧ ⟨s, p, y⟩ ∈ G := by
  constructor
  · intro h
    cases h with
    | pred h => exact ⟨_, rfl, h⟩
  · rintro ⟨s, rfl, h⟩
    exact .pred h

theorem pathValue_inv {G : DataGraph Blank} {p : IRI} {x y : RTerm} :
    PathValue G (.inv p) x y ↔ ∃ s, y = .node s ∧ ⟨s, p, x⟩ ∈ G := by
  constructor
  · intro h
    cases h with
    | inv h => exact ⟨_, rfl, h⟩
  · rintro ⟨s, rfl, h⟩
    exact .inv h

theorem render_describes {c : Cell} (hc : CellIn g c) {t : Triple Blank}
    (ht : t ∈ describe c) : t ∈ render g iri := by
  obtain ⟨e, p, hr⟩ := hc
  exact (mem_render).mpr (Or.inr (Or.inr ⟨e, p, c, hr, ht⟩))

theorem aux_values (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x)) {p : IRI}
    (hp : p = numericValue ∨ p = unitOf) {y : RTerm} :
    PathValue (render g iri) (.pred p) (object iri (.filled x)) y ↔
      ∃ b, object iri (.filled x) = .node (.blank b) ∧ ⟨.blank b, p, y⟩ ∈ describe (.filled x) := by
  rw [pathValue_pred]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨e, q, c, hr, hd⟩ := (mem_render_aux hS hp).mp h
    rcases s with i | b
    · exact absurd hd mem_describe_iri
    · refine ⟨b, hs, ?_⟩
      rcases object_blank hs with ⟨u, h1, -⟩ | ⟨v, h1, -⟩ | ⟨q', h1, rfl⟩ | ⟨v, u, h1, rfl⟩ <;>
        cases h1
      · obtain ⟨rfl, h2⟩ := mem_describe_quantity.mp hd
        exact mem_describe_quantity.mpr ⟨rfl, h2⟩
      · obtain ⟨rfl, h2⟩ := mem_describe_rawQuantity.mp hd
        exact mem_describe_rawQuantity.mpr ⟨rfl, h2⟩
  · rintro ⟨b, hb, hd⟩
    exact ⟨.blank b, hb, render_describes (hx.cellIn (by
      rcases object_blank hb with ⟨u, h1, -⟩ | ⟨v, h1, -⟩ | ⟨q', h1, -⟩ | ⟨v, u, h1, -⟩ <;>
        cases h1 <;> simp)) hd⟩

theorem numeric_values (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x)) {y : RTerm} :
    PathValue (render g iri) (.pred numericValue) (object iri (.filled x)) y ↔ y ∈ amounts x := by
  rw [aux_values hS hx (Or.inl rfl)]
  rcases x with n | l
  · simp [object, amounts]
  · cases l
    case quantity q =>
      simp only [object, litObject, Term.node.injEq, Node.blank.injEq, exists_eq_left',
        mem_describe_quantity, amounts, List.mem_singleton, true_and]
      constructor
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · rfl
        · exact absurd h numericValue_ne_unitOf
      · rintro rfl
        simp
    case rawQuantity v u =>
      simp only [object, litObject, Term.node.injEq, Node.blank.injEq, exists_eq_left',
        mem_describe_rawQuantity, amounts, true_and]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨w, -, h, -⟩)
        · exact List.mem_map_of_mem ha
        · exact absurd h numericValue_ne_unitOf
      · intro hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact Or.inl ⟨a, ha, rfl⟩
    all_goals simp [object, litObject, amounts]

theorem unit_values (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x)) {y : RTerm} :
    PathValue (render g iri) (.pred unitOf) (object iri (.filled x)) y ↔ y ∈ units x := by
  rw [aux_values hS hx (Or.inr rfl)]
  rcases x with n | l
  · simp [object, units]
  · cases l
    case quantity q =>
      simp only [object, litObject, Term.node.injEq, Node.blank.injEq, exists_eq_left',
        mem_describe_quantity, units, List.mem_singleton, true_and]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
        · exact absurd h numericValue_ne_unitOf.symm
        · rfl
      · rintro rfl
        simp
    case rawQuantity v u =>
      simp only [object, litObject, Term.node.injEq, Node.blank.injEq, exists_eq_left',
        mem_describe_rawQuantity, units, true_and]
      constructor
      · rintro (⟨h, -⟩ | ⟨w, rfl, -, rfl⟩)
        · exact absurd h numericValue_ne_unitOf.symm
        · simp
      · intro hy
        cases u with
        | none => simp at hy
        | some w =>
          simp at hy
          subst hy
          simp
    all_goals simp [object, litObject, units]

theorem type_iri (hS : SchemaOk S) {i : IRI} {o : RTerm} :
    ⟨.iri i, rdfType, o⟩ ∈ render g iri ↔
      ∃ n k, (n, k) ∈ g.types ∧ i = iri n ∧ o = .node (.iri (S.classIri k)) := by
  rw [mem_render_type hS]
  constructor
  · rintro (⟨n, k, hk, h1, rfl⟩ | ⟨e, p, c, -, hd⟩)
    · simp only [Node.iri.injEq] at h1
      exact ⟨n, k, hk, h1, rfl⟩
    · exact absurd hd mem_describe_iri
  · rintro ⟨n, k, hk, rfl, rfl⟩
    exact Or.inl ⟨n, k, hk, rfl, rfl⟩

theorem type_blank (hS : SchemaOk S) {b : Blank} {o : RTerm} :
    ⟨.blank b, rdfType, o⟩ ∈ render g iri ↔
      (∃ u, b = .unknown u ∧ o = .node (.iri hrdfUnknown) ∧ CellIn g (.unknown u)) ∨
        ∃ v, b = .void v ∧ o = .node (.iri hrdfVoid) ∧ CellIn g (.void v) := by
  rw [mem_render_type hS]
  constructor
  · rintro (⟨n, k, -, h1, -⟩ | ⟨e, p, c, hr, hd⟩)
    · cases h1
    · cases b with
      | unknown u =>
        obtain ⟨rfl, -, rfl⟩ := mem_describe_unknown.mp hd
        exact Or.inl ⟨u, rfl, rfl, e, p, hr⟩
      | void v =>
        obtain ⟨rfl, -, rfl⟩ := mem_describe_void.mp hd
        exact Or.inr ⟨v, rfl, rfl, e, p, hr⟩
      | quantity q =>
        obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := mem_describe_quantity.mp hd
        · exact absurd h rdfType_ne_numericValue
        · exact absurd h rdfType_ne_unitOf
      | rawQuantity v u =>
        obtain ⟨-, ⟨h, -⟩ | ⟨w, -, h, -⟩⟩ := mem_describe_rawQuantity.mp hd
        · exact absurd h rdfType_ne_numericValue
        · exact absurd h rdfType_ne_unitOf
  · rintro (⟨u, rfl, rfl, e, p, hr⟩ | ⟨v, rfl, rfl, e, p, hr⟩)
    · exact Or.inr ⟨e, p, _, hr, by simp [describe]⟩
    · exact Or.inr ⟨e, p, _, hr, by simp [describe]⟩

theorem conforms_cls (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) {k : IRI} :
    Conforms (render g iri) (.cls k) (object iri c) ↔
      (∃ n k', c = .filled (.node n) ∧ (n, k') ∈ g.types ∧ k = S.classIri k') ∨
        (∃ u, c = .unknown u ∧ k = hrdfUnknown) ∨ ∃ v, c = .void v ∧ k = hrdfVoid := by
  simp only [Conforms, instanceOf_render hS]
  constructor
  · rintro ⟨n, hn, h⟩
    rcases n with i | b
    · obtain ⟨m, k', hk, rfl, hk'⟩ := (type_iri hS).mp h
      simp only [Term.node.injEq, Node.iri.injEq] at hk'
      rcases object_iri hn with ⟨n, rfl, he⟩ | ⟨rfl, he⟩
      · have := hD.unique m n (HasNode.type hk) hc.hasNode he
        subst this
        exact Or.inl ⟨m, k', rfl, hk, hk'⟩
      · exact absurd he (hD.not_absent m (HasNode.type hk))
    · rcases (type_blank hS).mp h with ⟨u, rfl, ho, -⟩ | ⟨v, rfl, ho, -⟩
      · simp only [Term.node.injEq, Node.iri.injEq] at ho
        rcases object_blank hn with ⟨u', rfl, hb⟩ | ⟨_, -, hb⟩ | ⟨_, -, hb⟩ | ⟨_, _, -, hb⟩ <;>
          cases hb
        exact Or.inr (Or.inl ⟨u, rfl, ho⟩)
      · simp only [Term.node.injEq, Node.iri.injEq] at ho
        rcases object_blank hn with ⟨_, -, hb⟩ | ⟨v', rfl, hb⟩ | ⟨_, -, hb⟩ | ⟨_, _, -, hb⟩ <;>
          cases hb
        exact Or.inr (Or.inr ⟨v, rfl, ho⟩)
  · rintro (⟨n, k', rfl, hk, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨v, rfl, rfl⟩)
    · exact ⟨_, rfl, (type_iri hS).mpr ⟨n, k', hk, rfl, rfl⟩⟩
    · exact ⟨_, rfl, (type_blank hS).mpr (Or.inl ⟨u, rfl, rfl, hc.cellIn (by simp)⟩)⟩
    · exact ⟨_, rfl, (type_blank hS).mpr (Or.inr ⟨v, rfl, rfl, hc.cellIn (by simp)⟩)⟩

theorem conforms_unknown (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) unknownShape (object iri c) ↔ ∃ u, c = .unknown u := by
  rw [unknownShape, conforms_cls hS hD hc]
  constructor
  · rintro (⟨n, k, -, -, h⟩ | h | ⟨v, -, h⟩)
    · exact absurd h.symm (hS.class_ne k).1
    · obtain ⟨u, rfl, -⟩ := h
      exact ⟨u, rfl⟩
    · exact absurd h hrdfUnknown_ne_hrdfVoid
  · rintro ⟨u, rfl⟩
    exact Or.inr (Or.inl ⟨u, rfl, rfl⟩)

theorem conforms_void (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) voidShape (object iri c) ↔ ∃ v, c = .void v := by
  rw [voidShape, conforms_cls hS hD hc]
  constructor
  · rintro (⟨n, k, -, -, h⟩ | ⟨u, -, h⟩ | ⟨v, rfl, -⟩)
    · exact absurd h.symm (hS.class_ne k).2
    · exact absurd h.symm hrdfUnknown_ne_hrdfVoid
    · exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Or.inr (Or.inr ⟨v, rfl, rfl⟩)

theorem conforms_absent (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) absentShape (object iri c) ↔ c = .absent := by
  simp only [absentShape, Conforms, Term.ofValue]
  constructor
  · intro h
    rcases object_iri h with ⟨n, rfl, he⟩ | ⟨rfl, -⟩
    · exact absurd he.symm (hD.not_absent n hc.hasNode)
    · rfl
  · rintro rfl
    rfl

theorem conforms_filled (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) filledShape (object iri c) ↔ ∃ x, c = .filled x := by
  simp only [filledShape, Conforms]
  rw [conforms_unknown hS hD hc, conforms_absent hD hc, conforms_void hS hD hc]
  rcases c with x | u | _ | v <;> simp

theorem conforms_marker (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) markerShape (object iri c) ↔ Slot.isMarker c = true := by
  simp only [markerShape, Conforms]
  rw [conforms_unknown hS hD hc, conforms_absent hD hc]
  rcases c with x | u | _ | v <;> simp [Slot.isMarker]

theorem conforms_promisesValue (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) (.not absentShape) (object iri c) ↔ Slot.promisesValue c = true := by
  simp only [Conforms]
  rw [conforms_absent hD hc]
  cases c <;> simp [Slot.promisesValue]

theorem conforms_hasValue (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) (.not (.or absentShape voidShape)) (object iri c) ↔
      Slot.hasValue c = true := by
  simp only [Conforms]
  rw [conforms_absent hD hc, conforms_void hS hD hc]
  cases c <;> simp [Slot.hasValue]

theorem conforms_unmarked (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hc : CellOk g c) :
    Conforms (render g iri) (.not markerShape) (object iri c) ↔
      (∃ x, c = .filled x) ∨ ∃ v, c = .void v := by
  simp only [Conforms]
  rw [conforms_marker hS hD hc]
  cases c <;> simp [Slot.isMarker]

theorem marker_no_step (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hm : ∀ x, c ≠ .filled x)
    (p : S.Property) {t : RTerm} :
    ¬ PathValue (render g iri) (.pred (S.propertyIri p)) (object iri c) t := by
  rw [pathValue_pred]
  rintro ⟨s, hs, h⟩
  obtain ⟨e, c', hr, rfl, -⟩ := (mem_render_prop hS).mp h
  rcases object_iri hs with ⟨n, rfl, -⟩ | ⟨rfl, he⟩
  · exact hm _ rfl
  · exact hD.not_absent e (HasNode.subject hr) he

theorem atLeast_zero {α : Type} {P : α → Prop} : AtLeast 0 P :=
  ⟨[], List.Pairwise.nil, Nat.zero_le _, by simp⟩

theorem atLeast_one {α : Type} {P : α → Prop} : AtLeast 1 P ↔ ∃ y, P y := by
  constructor
  · rintro ⟨l, -, hlen, hall⟩
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hlen
    exact ⟨y, hall y hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨[y], List.pairwise_singleton _ _, Nat.le_refl _, by simpa using hy⟩

theorem atMost_zero {α : Type} {P : α → Prop} : AtMost 0 P ↔ ∀ y, ¬ P y := by
  constructor
  · intro h y hy
    have := h [y] (List.pairwise_singleton _ _) (by simpa using hy)
    simp at this
  · intro h l _ hall
    cases l with
    | nil => exact Nat.le_refl _
    | cons y _ => exact absurd (hall y (.head _)) (h y)

theorem atMost_one_of_le {α : Type} {L : List α} (hL : L.length ≤ 1) {Q : α → Prop} :
    AtMost 1 (fun y => y ∈ L ∧ Q y) := by
  intro l hnd hall
  match L, l, hL with
  | _, [], _ => exact Nat.zero_le _
  | _, [_], _ => exact Nat.le_refl _
  | [], y :: _ :: _, _ => exact absurd (hall y (.head _)).1 (by simp)
  | [a], y :: z :: _, _ =>
    have hy := (hall y (.head _)).1
    have hz := (hall z (.tail _ (.head _))).1
    simp only [List.mem_singleton] at hy hz
    subst hy hz
    simp [List.nodup_cons] at hnd
  | _ :: _ :: _, _, h => simp at h

theorem atMost_one_eq {α : Type} {a : α} : AtMost 1 (fun y => y = a) := by
  have := atMost_one_of_le (L := [a]) (by simp) (Q := fun _ => True)
  simpa using this

theorem mem_rawAmounts_self {v : Literal} {u : Option IRI} : v ∈ rawAmounts v u := by
  cases u <;> simp [rawAmounts]

theorem units_length (x : Value NodeId) : (units x).length ≤ 1 := by
  rcases x with n | l
  · simp [units]
  · cases l <;> simp [units]

theorem not_atMost_one_pair {α : Type} {P : α → Prop} {a b : α} (hab : a ≠ b) (ha : P a)
    (hb : P b) : ¬ AtMost 1 P := by
  intro h
  have := h [a, b] (by simp [hab]) (by simp [ha, hb])
  simp at this

theorem twin_ne {v t : Literal} (h : t ∈ twin v) : t ≠ v := by
  cases v with
  | integer i =>
    simp only [twin, List.mem_singleton] at h
    subst h
    simp
  | decimal d =>
    simp only [twin, List.mem_singleton] at h
    subst h
    intro h
    have := congrArg Decimal.scale (Literal.decimal.inj h)
    simp at this
  | raw lexical dt =>
    simp only [twin] at h
    split at h
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at h
      obtain ⟨d, -, rfl⟩ := h
      simp
    · simp at h
  | _ => simp [twin] at h

theorem twin_of_number {v : Literal}
    (h : Xsd.integer.accepts v = true ∨ Xsd.decimal.accepts v = true ∨
      Xsd.double.accepts v = true) : twin v ≠ [] := by
  cases v with
  | integer i => simp [twin]
  | decimal d => simp [twin]
  | raw lexical dt =>
    simp only [Xsd.accepts, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, false_or]
      at h
    obtain ⟨rfl, hd⟩ := h
    simp only [twin, beq_self_eq_true, ite_true]
    cases hp : Lexical.parseDouble lexical with
    | none => simp [hp] at hd
    | some d => simp
  | _ => simp [Xsd.accepts] at h

theorem compare_mul_ten (x y : Int) : compare (x * 10) (y * 10) = compare x y := by
  have h1 : (x * 10 < y * 10) = (x < y) := propext (by omega)
  have h2 : (x * 10 = y * 10) = (x = y) := propext (by omega)
  simp only [compare, compareOfLessAndEq, h1, h2]

theorem cmp_twin_integer (i : Int) (b : Decimal) :
    Decimal.cmp ⟨i * 10, 1⟩ b = Decimal.cmp ⟨i, 0⟩ b := by
  simp only [Decimal.cmp]
  rw [Int.mul_right_comm i 10, show (10 : Int) ^ 1 = 10 from rfl,
    show (10 : Int) ^ 0 = 1 from rfl, Int.mul_one, compare_mul_ten]

theorem cmp_twin_decimal (d b : Decimal) :
    Decimal.cmp ⟨d.mantissa * 10, d.scale + 1⟩ b = Decimal.cmp d b := by
  simp only [Decimal.cmp]
  rw [Int.mul_right_comm d.mantissa 10, Int.pow_succ, ← Int.mul_assoc, compare_mul_ten]

def isWellFormed : Value NodeId → Bool
  | .lit (.quantity _) => true
  | _ => false

theorem conforms_lit {B : Type} {G : DataGraph B} {l : Literal} :
    (∀ dt, Conforms G (.datatype dt) (.lit l) ↔ dt.accepts l = true) ∧
      ∀ op b, Conforms G (.compare op b) (.lit l) ↔ op.holds l b = true := by
  constructor <;> intros <;> simp [Conforms]

theorem conforms_count_aux (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x))
    {s : Shape} {mn : Nat} {mx : Option Nat} :
    (Conforms (render g iri) (.count (.pred numericValue) s mn mx) (object iri (.filled x)) ↔
      AtLeast mn (fun y => y ∈ amounts x ∧ Conforms (render g iri) s y) ∧
        ∀ m, mx = some m → AtMost m (fun y => y ∈ amounts x ∧ Conforms (render g iri) s y)) ∧
    (Conforms (render g iri) (.count (.pred unitOf) s mn mx) (object iri (.filled x)) ↔
      AtLeast mn (fun y => y ∈ units x ∧ Conforms (render g iri) s y) ∧
        ∀ m, mx = some m → AtMost m (fun y => y ∈ units x ∧ Conforms (render g iri) s y)) ∧
    (Conforms (render g iri) (.all (.pred numericValue) s) (object iri (.filled x)) ↔
      ∀ y ∈ amounts x, Conforms (render g iri) s y) ∧
    (Conforms (render g iri) (.all (.pred unitOf) s) (object iri (.filled x)) ↔
      ∀ y ∈ units x, Conforms (render g iri) s y) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Conforms, numeric_values hS hx, unit_values hS hx]

theorem conforms_wellFormed (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x)) :
    Conforms (render g iri) wellFormedQuantity (object iri (.filled x)) ↔ isWellFormed x = true := by
  have h := conforms_count_aux (iri := iri) (s := .any) (mn := 1) (mx := some 1) hS hx
  have h2 := conforms_count_aux (iri := iri) (s := .or (.datatype .integer) (.or (.datatype .decimal)
    (.datatype .double))) (mn := 1) (mx := some 1) hS hx
  have h3 := conforms_count_aux (iri := iri) (s := .isNode) (mn := 1) (mx := some 1) hS hx
  simp only [wellFormedQuantity]
  rw [Conforms, h.1, Conforms, h2.2.2.1, Conforms, h.2.1, h3.2.2.2]
  simp only [atLeast_one, Option.some.injEq, forall_eq', atMost_one_of_le (units_length x),
    and_true]
  rcases x with n | l
  · simp [amounts, isWellFormed]
  · cases l with
    | quantity q =>
      simp [amounts, units, isWellFormed, Conforms, Xsd.accepts, atMost_one_eq]
    | rawQuantity v u =>
      simp only [isWellFormed, Bool.false_eq_true, iff_false]
      rintro ⟨⟨-, hmost⟩, hall, hunit, -⟩
      cases u with
      | none => simp [units] at hunit
      | some w =>
        cases ht : twin v with
        | nil =>
          have hv := hall (.lit v) (by simp [amounts, rawAmounts])
          simp only [Conforms] at hv
          refine twin_of_number ?_ ht
          rcases hv with ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩ <;>
            (cases hl; simp [h1])
        | cons t rest =>
          have htm : t ∈ twin v := by simp [ht]
          refine not_atMost_one_pair (a := (.lit v : RTerm)) (b := .lit t) ?_ ?_ ?_ hmost
          · intro h
            exact twin_ne htm (Term.lit.inj h).symm
          · exact ⟨by simp [amounts, rawAmounts], trivial⟩
          · exact ⟨by simp [amounts, rawAmounts, ht], trivial⟩
    | _ => simp [amounts, isWellFormed]

theorem conforms_quantityNode (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x)) :
    Conforms (render g iri) quantityNode (object iri (.filled x)) ↔
      ∃ l, x = .lit l ∧ ((∃ q, l = .quantity q) ∨ ∃ v u, l = .rawQuantity v u) := by
  have h := conforms_count_aux (iri := iri) (s := .any) (mn := 1) (mx := none) hS hx
  simp only [quantityNode, Conforms] at h ⊢
  rw [h.1, h.2.1]
  simp only [atLeast_one, reduceCtorEq, false_implies, implies_true, and_true]
  rcases x with n | l
  · simp [amounts, units]
  · cases l <;> simp [amounts, units]
    exact Or.inl ⟨_, _, mem_rawAmounts_self, rfl⟩

theorem memberOf_nodes {t : RTerm} {us : List IRI} :
    (∃ v ∈ us.map Value.node, t = Term.ofValue v) ↔ ∃ a ∈ us, t = .node (.iri a) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

theorem conforms_unitIn (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x))
    (us : List IRI) :
    Conforms (render g iri) (unitInShape us) (object iri (.filled x)) ↔
      ∃ l u, x = .lit l ∧ l.unit? = some u ∧ u ∈ us := by
  have h := conforms_count_aux (iri := iri) (s := .any) (mn := 1) (mx := some 1) hS hx
  have h2 := conforms_count_aux (iri := iri) (s := .memberOf (us.map .node)) (mn := 1) (mx := some 1) hS hx
  simp only [unitInShape]
  rw [Conforms, h.2.1, h2.2.2.2]
  simp only [atLeast_one, Option.some.injEq, forall_eq', and_true, Conforms, memberOf_nodes]
  rcases x with n | l
  · simp [units]
  · cases l with
    | quantity q => simp [units, Literal.unit?, atMost_one_eq]
    | rawQuantity v u => cases u <;> simp [units, Literal.unit?, atMost_one_eq]
    | _ => simp [units, Literal.unit?]

theorem conforms_anyOf {B : Type} {G : DataGraph B} {t : Term B} (l : List Shape) :
    Conforms G (anyOf l) t ↔ ∃ s ∈ l, Conforms G s t := by
  induction l with
  | nil => simp [anyOf, Conforms]
  | cons s rest ih =>
    cases rest with
    | nil => simp [anyOf]
    | cons r rs =>
      rw [show anyOf (s :: r :: rs) = .or s (anyOf (r :: rs)) from rfl, Conforms, ih]
      simp

theorem conforms_datatype {x : Value NodeId} {dt : Xsd} :
    Conforms (render g iri) (.datatype dt) (object iri (.filled x)) ↔
      ∃ l, x = .lit l ∧ dt.accepts l = true := by
  rcases x with n | l
  · simp [object, Conforms]
  · cases l <;> cases dt <;> simp [object, litObject, Conforms, Xsd.accepts]

theorem conforms_isNode {x : Value NodeId} :
    Conforms (render g iri) .isNode (object iri (.filled x)) ↔
      (∃ n, x = .node n) ∨ ∃ l, x = .lit l ∧ ((∃ q, l = .quantity q) ∨ ∃ v u, l = .rawQuantity v u) := by
  rcases x with n | l
  · simp [object, Conforms]
  · cases l <;> simp [object, litObject, Conforms]

def plainNumber : Value NodeId → Option Decimal
  | .lit (.integer i) => some ⟨i, 0⟩
  | .lit (.decimal d) => some d
  | _ => none

def quantityAmount : Value NodeId → Option (Decimal × Option IRI)
  | .lit (.quantity q) => some (q.value, some q.unit)
  | .lit (.rawQuantity (.integer i) u) => some (⟨i, 0⟩, u)
  | .lit (.rawQuantity (.decimal d) u) => some (d, u)
  | _ => none

theorem conforms_plain {x : Value NodeId} {op : Op} {b : Decimal} :
    Conforms (render g iri) (.and numberLiteral (.compare op (.number b))) (object iri (.filled x)) ↔
      ∃ a, plainNumber x = some a ∧ op.accepts (Decimal.cmp a b) = true := by
  rcases x with n | l
  · simp [object, Conforms, numberLiteral, plainNumber]
  · cases l <;> simp [object, litObject, Conforms, numberLiteral, plainNumber, Xsd.accepts,
      Op.holds, literalNumber?]

theorem conforms_and {B : Type} {G : DataGraph B} {a b : Shape} {t : Term B} :
    Conforms G (.and a b) t ↔ Conforms G a t ∧ Conforms G b t := Iff.rfl
theorem conforms_or {B : Type} {G : DataGraph B} {a b : Shape} {t : Term B} :
    Conforms G (.or a b) t ↔ Conforms G a t ∨ Conforms G b t := Iff.rfl
theorem conforms_not {B : Type} {G : DataGraph B} {a : Shape} {t : Term B} :
    Conforms G (.not a) t ↔ ¬ Conforms G a t := Iff.rfl
theorem conforms_node {B : Type} {G : DataGraph B} {a : Shape} {t : Term B} :
    Conforms G (.node a) t ↔ Conforms G a t := Iff.rfl

theorem conforms_compare {x : Value NodeId} {op : Op} {b : Bound} :
    Conforms (render g iri) (.compare op b) (object iri (.filled x)) ↔
      ∃ l, x = .lit l ∧ op.holds l b = true := by
  rcases x with n | l
  · simp [object, Conforms]
  · cases l <;> cases b <;> simp [object, litObject, Conforms, Op.holds, literalNumber?]

theorem conforms_amount (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x))
    (op : Op) (b : Decimal) :
    Conforms (render g iri) (amountShape op b) (object iri (.filled x)) ↔
      ∃ a u, quantityAmount x = some (a, u) ∧ op.accepts (Decimal.cmp a b) = true := by
  have h1 := conforms_count_aux (iri := iri) (s := .any) (mn := 1) (mx := none) hS hx
  have h2 := conforms_count_aux (iri := iri) (s := numberLiteral) (mn := 1) (mx := none) hS hx
  have h3 := conforms_count_aux (iri := iri) (s := .compare op (.number b)) (mn := 1) (mx := none)
    hS hx
  simp only [amountShape, conforms_and, conforms_or, conforms_wellFormed hS hx, h2.2.2.1, h1.1,
    h3.2.2.1, atLeast_one, reduceCtorEq, false_implies, implies_true, and_true]
  rcases x with n | l
  · simp [amounts, quantityAmount]
  · cases l with
    | quantity q => simp [amounts, quantityAmount, isWellFormed, Conforms, Op.holds, literalNumber?]
    | rawQuantity v u =>
      cases u <;> cases v <;> simp [amounts, rawAmounts, twin, quantityAmount, isWellFormed,
        Conforms, numberLiteral, Xsd.accepts, Op.holds, literalNumber?, cmp_twin_integer,
        cmp_twin_decimal]
    | _ => simp [amounts, quantityAmount]

theorem Named.at {V : Cell → Prop} {c : Cell} (h : Named iri V) (hc : V c) : Named iri (· = c) :=
  fun n hn => h n (hn ▸ hc)

theorem stringTest_eq {x : Value NodeId} (hw : Named iri (· = .filled x)) (ok : String → Bool) :
    stringTest iri ok x = (termText? (object iri (.filled x))).any ok := by
  rcases x with n | l
  · simp [stringTest, object, termText?, blankEntity, hw n rfl]
  · cases l <;> rfl

theorem focus_class (hS : SchemaOk S) (k : S.Class) (t : RTerm) :
    Focus (render g iri) (.cls (S.classIri k)) t ↔ ∃ e, t = .node (.iri (iri e)) ∧ (e, k) ∈ g.types := by
  simp only [Focus, instanceOf_render hS]
  constructor
  · rintro ⟨n, rfl, h⟩
    rcases n with i | b
    · obtain ⟨m, k', hk, rfl, ho⟩ := (type_iri hS).mp h
      simp only [Term.node.injEq, Node.iri.injEq] at ho
      cases hS.classIri_inj _ _ ho
      exact ⟨m, rfl, hk⟩
    · rcases (type_blank hS).mp h with ⟨u, -, ho, -⟩ | ⟨v, -, ho, -⟩ <;>
        simp only [Term.node.injEq, Node.iri.injEq] at ho
      · exact absurd ho (hS.class_ne k).1
      · exact absurd ho (hS.class_ne k).2
  · rintro ⟨e, rfl, hk⟩
    exact ⟨_, rfl, (type_iri hS).mpr ⟨e, k, hk, rfl, rfl⟩⟩

end Render

end Leanonia.Shacl
