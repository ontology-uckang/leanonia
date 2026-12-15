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
  | one {a : PropertyPath} {x y : Term B} : PathValue G a x y → PathValue G (.oneOrMore a) x y
  | more {a : PropertyPath} {x m y : Term B} :
      PathValue G a x m → PathValue G (.oneOrMore a) m y → PathValue G (.oneOrMore a) x y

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

def Datatype.accepts : Datatype → Literal → Bool
  | .string, .string _ => true
  | .langString, .langString _ _ => true
  | .boolean, .boolean _ => true
  | .integer, .integer _ => true
  | .decimal, .decimal _ => true
  | .date, .date d => d.valid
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

def Conforms (G : DataGraph B) : Shape → Term B → Prop
  | .any, _ => True
  | .cls c, x => InstanceOf G x c
  | .datatype dt, x => ∃ l, x = .lit l ∧ dt.accepts l = true
  | .isNode, x => ∃ n, x = .node n
  | .hasValue v, x => x = Term.ofValue v
  | .memberOf vs, x => ∃ v ∈ vs, x = Term.ofValue v
  | .compare op b, x => ∃ l, x = .lit l ∧ op.holds l b = true
  | .not s, x => ¬ Conforms G s x
  | .and a b, x => Conforms G a x ∧ Conforms G b x
  | .or a b, x => Conforms G a x ∨ Conforms G b x
  | .count path s min max, x =>
    AtLeast min (fun y => PathValue G path x y ∧ Conforms G s y) ∧
      ∀ m, max = some m → AtMost m (fun y => PathValue G path x y ∧ Conforms G s y)
  | .all path s, x => ∀ y, PathValue G path x y → Conforms G s y

def Focus (G : DataGraph B) : TargetDecl → Term B → Prop
  | .cls c, x => InstanceOf G x c
  | .subjectsOf p, x => ∃ s o, x = .node s ∧ ⟨s, p, o⟩ ∈ G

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

def HasNode (g : Graph S) (n : NodeId) : Prop :=
  g.Entity n ∨ ∃ s p, Slot.filled (.node n) ∈ g.cells s p

structure DataOk (g : Graph S) (iri : NodeId → IRI) : Prop where
  unique : ∀ a b, HasNode g a → HasNode g b → iri a = iri b → a = b
  not_absent : ∀ a, HasNode g a → iri a ≠ hrdfAbsent

end

section Agree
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

theorem reach_ok {π : Leanonia.Path S.Property} {v : Value NodeId} {c : Cell}
    (h : g.Reach π v c) : CellOk g c := by
  induction h with
  | prop hc => exact CellIn.ok ⟨_, _, mem_cellRows.mpr hc⟩
  | inv hc => exact Or.inr ⟨_, rfl, HasNode.subject (mem_cellRows.mpr hc)⟩
  | seq _ _ _ ih2 => exact ih2
  | plusOne _ ih => exact ih
  | plusMore _ _ _ ih2 => exact ih2

theorem Reach.marker {π : Leanonia.Path S.Property} {v : Value NodeId} {c : Cell}
    (h : g.Reach π v c) (hc : ∀ x, c ≠ .filled x) : mayEndInMarker π = true := by
  induction h with
  | prop _ => rfl
  | inv _ => exact absurd rfl (hc _)
  | seq _ _ _ ih2 => exact ih2 hc
  | plusOne _ ih => exact ih hc
  | plusMore _ _ _ ih2 => exact ih2 hc

theorem marker_no_step (hS : SchemaOk S) (hD : DataOk g iri) {c : Cell} (hm : ∀ x, c ≠ .filled x)
    (p : S.Property) {t : RTerm} :
    ¬ PathValue (render g iri) (.pred (S.propertyIri p)) (object iri c) t := by
  rw [pathValue_pred]
  rintro ⟨s, hs, h⟩
  obtain ⟨e, c', hr, rfl, -⟩ := (mem_render_prop hS).mp h
  rcases object_iri hs with ⟨n, rfl, -⟩ | ⟨rfl, he⟩
  · exact hm _ rfl
  · exact hD.not_absent e (HasNode.subject hr) he

theorem dead_end (hS : SchemaOk S) (hD : DataOk g iri) (π : Leanonia.Path S.Property)
    (hf : startsForward π = true) {c : Cell} (hm : ∀ x, c ≠ .filled x) {t : RTerm} :
    ¬ PathValue (render g iri) (exportPath S π) (object iri c) t := by
  induction π generalizing t with
  | prop p => exact marker_no_step hS hD hm p
  | inv p => simp [startsForward] at hf
  | seq a b iha _ =>
    intro h
    cases h with
    | seq h1 _ => exact iha hf h1
  | plus a iha =>
    intro h
    cases h with
    | one h1 => exact iha hf h1
    | more h1 _ => exact iha hf h1

theorem path_iff (hS : SchemaOk S) (hD : DataOk g iri) (π : Leanonia.Path S.Property)
    (hπ : pathExportable π = true) (v : Value NodeId) (hv : CellOk g (.filled v)) (t : RTerm) :
    PathValue (render g iri) (exportPath S π) (object iri (.filled v)) t ↔
      ∃ c, g.Reach π v c ∧ t = object iri c := by
  induction π generalizing v t with
  | prop p =>
    simp only [exportPath, pathValue_pred]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨e, c, hr, rfl, rfl⟩ := (mem_render_prop hS).mp h
      rcases object_iri hs with ⟨n, hn, he⟩ | ⟨hn, -⟩
      · cases hn
        have := hD.unique n e hv.hasNode (HasNode.subject hr) he.symm
        subst this
        exact ⟨c, Graph.Reach.prop (mem_cellRows.mp hr), rfl⟩
      · cases hn
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | prop hc => exact ⟨_, rfl, (mem_render_prop hS).mpr ⟨_, c, mem_cellRows.mpr hc, rfl, rfl⟩⟩
  | inv p =>
    simp only [exportPath, pathValue_inv]
    constructor
    · rintro ⟨s, rfl, h⟩
      obtain ⟨e, c, hr, rfl, hc⟩ := (mem_render_prop hS).mp h
      have := object_inj hD hv (CellIn.ok ⟨e, p, hr⟩) hc
      subst this
      exact ⟨_, Graph.Reach.inv (mem_cellRows.mp hr), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | inv hc => exact ⟨_, rfl, (mem_render_prop hS).mpr ⟨_, _, mem_cellRows.mpr hc, rfl, rfl⟩⟩
  | seq a b iha ihb =>
    simp only [pathExportable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hπ
    obtain ⟨⟨ha, hb⟩, hsafe⟩ := hπ
    simp only [exportPath]
    constructor
    · intro h
      cases h with
      | seq h1 h2 =>
        obtain ⟨c1, hr1, rfl⟩ := (iha ha v hv _).mp h1
        by_cases hm : ∃ w, c1 = .filled w
        · obtain ⟨w, rfl⟩ := hm
          obtain ⟨c, hr2, rfl⟩ := (ihb hb w (reach_ok hr1) _).mp h2
          exact ⟨c, Graph.Reach.seq hr1 hr2, rfl⟩
        · have hm' : ∀ x, c1 ≠ .filled x := fun x hx => hm ⟨x, hx⟩
          have hend := Reach.marker hr1 hm'
          have hf : startsForward b = true := by
            rcases hsafe with h | h
            · rw [hend] at h; cases h
            · exact h
          exact absurd h2 (dead_end hS hD b hf hm')
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | seq h1 h2 =>
        exact .seq ((iha ha v hv _).mpr ⟨_, h1, rfl⟩) ((ihb hb _ (reach_ok h1) _).mpr ⟨_, h2, rfl⟩)
  | plus a iha =>
    simp only [pathExportable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hπ
    obtain ⟨ha, hsafe⟩ := hπ
    simp only [exportPath]
    constructor
    · intro h
      generalize hs : object iri (.filled v) = s at h
      generalize hP : PropertyPath.oneOrMore (exportPath S a) = P at h
      induction h generalizing v with
      | pred _ => cases hP
      | inv _ => cases hP
      | seq _ _ => cases hP
      | one h1 =>
        cases hP
        subst hs
        obtain ⟨c, hr, rfl⟩ := (iha ha v hv _).mp h1
        exact ⟨c, Graph.Reach.plusOne hr, rfl⟩
      | more h1 h2 _ ih2 =>
        cases hP
        subst hs
        obtain ⟨c1, hr1, rfl⟩ := (iha ha v hv _).mp h1
        by_cases hm : ∃ w, c1 = .filled w
        · obtain ⟨w, rfl⟩ := hm
          obtain ⟨c, hr2, rfl⟩ := ih2 w (reach_ok hr1) rfl rfl
          exact ⟨c, Graph.Reach.plusMore hr1 hr2, rfl⟩
        · have hm' : ∀ x, c1 ≠ .filled x := fun x hx => hm ⟨x, hx⟩
          have hend := Reach.marker hr1 hm'
          have hf : startsForward a = true := by
            rcases hsafe with h | h
            · rw [hend] at h; cases h
            · exact h
          exact absurd h2 (dead_end hS hD (.plus a) hf hm')
    · rintro ⟨c, hc, rfl⟩
      generalize hP : Leanonia.Path.plus a = P at hc
      induction hc with
      | prop _ => cases hP
      | inv _ => cases hP
      | seq _ _ => cases hP
      | plusOne h1 =>
        cases hP
        exact .one ((iha ha _ hv _).mpr ⟨_, h1, rfl⟩)
      | plusMore h1 _ _ ih2 =>
        cases hP
        exact .more ((iha ha _ hv _).mpr ⟨_, h1, rfl⟩) (ih2 (reach_ok h1) rfl)

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)) h.2⟩
    intro hm
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have := hinj y (.tail _ hy) a (.head _) hfy
    subst this
    exact h.1 hy

theorem nodup_of_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

theorem lift_list {α β : Type} {f : α → β} {Q : α → Prop} (l : List β)
    (h : ∀ t ∈ l, ∃ x, Q x ∧ t = f x) : ∃ l' : List α, l'.map f = l ∧ ∀ x ∈ l', Q x := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons t l ih =>
    obtain ⟨x, hx, rfl⟩ := h t (.head _)
    obtain ⟨l', hl', hq⟩ := ih (fun t ht => h t (.tail _ ht))
    refine ⟨x :: l', by simp [hl'], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hq y hy

theorem transport (hD : DataOk g iri) {M : RTerm → Prop} {P : Cell → Prop}
    (hok : ∀ c, P c → CellOk g c) (hM : ∀ y, M y ↔ ∃ c, P c ∧ y = object iri c) (n : Nat) :
    (AtLeast n M ↔ Count.AtLeast n P) ∧ (AtMost n M ↔ Count.AtMost n P) := by
  have inj : ∀ l : List Cell, (∀ c ∈ l, P c) →
      ∀ x ∈ l, ∀ y ∈ l, object iri x = object iri y → x = y :=
    fun l hl x hx y hy => object_inj hD (hok x (hl x hx)) (hok y (hl y hy))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨l, hnd, hlen, hall⟩
    obtain ⟨l', hmap, hP⟩ := lift_list l (fun t ht => (hM t).mp (hall t ht))
    subst hmap
    exact ⟨l', nodup_of_map hnd, by simpa using hlen, hP⟩
  · rintro ⟨l, hnd, hlen, hall⟩
    refine ⟨l.map (object iri), nodup_map_of_inj (inj l hall) hnd, by simpa using hlen, ?_⟩
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact (hM _).mpr ⟨c, hall c hc, rfl⟩
  · intro h l hnd hall
    have := h (l.map (object iri)) (nodup_map_of_inj (inj l hall) hnd) (by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      exact (hM _).mpr ⟨c, hall c hc, rfl⟩)
    simpa using this
  · intro h l hnd hall
    obtain ⟨l', hmap, hP⟩ := lift_list l (fun t ht => (hM t).mp (hall t ht))
    subst hmap
    have := h l' (nodup_of_map hnd) hP
    simpa using this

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

theorem count_atLeast_one {P : Cell → Prop} : Count.AtLeast 1 P ↔ ∃ c, P c := atLeast_one

theorem count_atLeast_zero {P : Cell → Prop} : Count.AtLeast 0 P := atLeast_zero

theorem count_atMost_zero {P : Cell → Prop} : Count.AtMost 0 P ↔ ∀ c, ¬ P c := atMost_zero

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
    (h : Datatype.integer.accepts v = true ∨ Datatype.decimal.accepts v = true ∨
      Datatype.double.accepts v = true) : twin v ≠ [] := by
  cases v with
  | integer i => simp [twin]
  | decimal d => simp [twin]
  | raw lexical dt =>
    simp only [Datatype.accepts, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, false_or]
      at h
    obtain ⟨rfl, hd⟩ := h
    simp only [twin, beq_self_eq_true, ite_true]
    cases hp : Lexical.parseDouble lexical with
    | none => simp [hp] at hd
    | some d => simp
  | _ => simp [Datatype.accepts] at h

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
      simp [amounts, units, isWellFormed, Conforms, Datatype.accepts, atMost_one_eq]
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

theorem conforms_datatype {x : Value NodeId} {dt : Datatype} :
    Conforms (render g iri) (.datatype dt) (object iri (.filled x)) ↔
      ∃ l, x = .lit l ∧ dt.accepts l = true := by
  rcases x with n | l
  · simp [object, Conforms]
  · cases l <;> cases dt <;> simp [object, litObject, Conforms, Datatype.accepts]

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
  · cases l <;> simp [object, litObject, Conforms, numberLiteral, plainNumber, Datatype.accepts,
      Op.holds, literalNumber?]

theorem conforms_and {B : Type} {G : DataGraph B} {a b : Shape} {t : Term B} :
    Conforms G (.and a b) t ↔ Conforms G a t ∧ Conforms G b t := Iff.rfl
theorem conforms_or {B : Type} {G : DataGraph B} {a b : Shape} {t : Term B} :
    Conforms G (.or a b) t ↔ Conforms G a t ∨ Conforms G b t := Iff.rfl
theorem conforms_not {B : Type} {G : DataGraph B} {a : Shape} {t : Term B} :
    Conforms G (.not a) t ↔ ¬ Conforms G a t := Iff.rfl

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
        Conforms, numberLiteral, Datatype.accepts, Op.holds, literalNumber?, cmp_twin_integer,
        cmp_twin_decimal]
    | _ => simp [amounts, quantityAmount]

theorem order_none {k l : Literal} (hk : k.magnitude? = none) : l.order? k = none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m => cases m <;> rfl

theorem order_number {k l : Literal} {b : Decimal} {v : Option IRI}
    (hk : k.magnitude? = some (.number b v)) : l.order? k =
      match l.magnitude? with
      | some (.number a u) => if v = none ∨ u = v then some (Decimal.cmp a b) else none
      | _ => none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m =>
    cases m with
    | date _ => rfl
    | number a u =>
      cases v with
      | none => simp
      | some w => simp

theorem order_date {k l : Literal} {b : Date} (hk : k.magnitude? = some (.date b)) :
    l.order? k = match l.magnitude? with
      | some (.date a) => some (compare a b)
      | _ => none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m => cases m <;> rfl

theorem compare_iff (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x))
    (op : Op) (k : Literal) :
    Conforms (render g iri) (compareShape op k) (object iri (.filled x)) ↔
      orderTest op.accepts k x = true := by
  unfold compareShape
  cases hk : k.magnitude? with
  | none =>
    rcases x with n | l
    · simp [Conforms, orderTest]
    · simp [Conforms, orderTest, order_none hk]
  | some m =>
    cases m with
    | date b =>
      simp only [conforms_and, conforms_datatype, conforms_compare]
      rcases x with n | l
      · simp [orderTest]
      · simp only [orderTest, order_date hk]
        cases l with
        | date d =>
          cases hv : d.valid <;> simp [Literal.magnitude?, hv, Datatype.accepts, Op.holds]
        | rawQuantity v w => cases v <;> simp [Literal.magnitude?, Datatype.accepts]
        | _ => simp [Literal.magnitude?, Datatype.accepts]
    | number b v =>
      cases v with
      | none =>
        simp only [conforms_or, conforms_plain, conforms_amount hS hx]
        rcases x with n | l
        · simp [orderTest, plainNumber, quantityAmount]
        · simp only [orderTest, order_number hk]
          cases l with
          | rawQuantity v w =>
            cases v <;> simp [Literal.magnitude?, plainNumber, quantityAmount]
          | date d =>
            cases hv : d.valid <;> simp [Literal.magnitude?, hv, plainNumber, quantityAmount]
          | _ => simp [Literal.magnitude?, plainNumber, quantityAmount]
      | some u =>
        simp only [conforms_and, conforms_unitIn hS hx, conforms_amount hS hx]
        rcases x with n | l
        · simp [orderTest, quantityAmount]
        · simp only [orderTest, order_number hk]
          cases l with
          | rawQuantity v w =>
            cases v <;> simp [Literal.magnitude?, quantityAmount, Literal.unit?]
            all_goals (by_cases h : w = some u <;> simp [h])
          | quantity q =>
            simp [Literal.magnitude?, quantityAmount, Literal.unit?]
            by_cases h : q.unit = u <;> simp [h]
          | date d =>
            cases hv : d.valid <;> simp [Literal.magnitude?, hv, quantityAmount, Literal.unit?]
          | _ => simp [Literal.magnitude?, quantityAmount, Literal.unit?]

theorem isA_iff (hS : SchemaOk S) (hD : DataOk g iri) {x : Value NodeId}
    (hx : CellOk g (.filled x)) (c : S.Class) :
    Conforms (render g iri) (isAShape S c) (object iri (.filled x)) ↔
      (ValueTest.isA c).test g.hasType iri x = true := by
  rw [isAShape, conforms_anyOf]
  simp only [List.mem_map, subclasses, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨k, ⟨-, hk⟩, rfl⟩, h⟩
    rcases (conforms_cls hS hD hx).mp h with ⟨n, k', hn, ht, he⟩ | ⟨u, hu, -⟩ | ⟨v, hv, -⟩
    · cases hn
      cases hS.classIri_inj _ _ he
      exact (Graph.hasType_iff g n c).mpr ⟨k, ht, hk⟩
    · cases hu
    · cases hv
  · intro h
    rcases x with n | l
    · obtain ⟨k, ht, hk⟩ := (Graph.hasType_iff g n c).mp h
      refine ⟨_, ⟨k, ⟨S.classes_complete k, hk⟩, rfl⟩, ?_⟩
      exact (conforms_cls hS hD hx).mpr (Or.inl ⟨n, k, rfl, ht, rfl⟩)
    · simp [ValueTest.test] at h

theorem range_iff (hS : SchemaOk S) (hD : DataOk g iri) {x : Value NodeId}
    (hx : CellOk g (.filled x)) (r : Range S.Class) :
    Conforms (render g iri) (rangeShape S r) (object iri (.filled x)) ↔
      r.fits g.hasType x = true := by
  cases r with
  | entity c =>
    rw [rangeShape, isA_iff hS hD hx]
    rcases x with n | l
    · simp [ValueTest.test, Range.fits, Range.decode]
    · simp [ValueTest.test, Range.fits, Range.decode]
  | quantity us =>
    rw [rangeShape, conforms_wellFormed hS hx]
    rcases x with n | l
    · simp [isWellFormed, Range.fits, Range.decode]
    · cases l <;> simp [isWellFormed, Range.fits, Range.decode]
  | anyEntity =>
    simp only [rangeShape, conforms_and, conforms_not, conforms_isNode, conforms_quantityNode hS hx]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode]
  | text =>
    simp only [rangeShape, conforms_or, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Datatype.accepts]
  | date =>
    simp only [rangeShape, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Datatype.accepts]
  | _ =>
    simp only [rangeShape, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Datatype.accepts]

theorem value_iff (hS : SchemaOk S) (hD : DataOk g iri) (t : ValueTest S.Class)
    (ht : t.listed.any Value.isQuantity = false) {x : Value NodeId} (hx : CellOk g (.filled x)) :
    Conforms (render g iri) (valueShape S t) (object iri (.filled x)) ↔
      t.test g.hasType iri x = true := by
  induction t with
  | isA c => exact isA_iff hS hD hx c
  | fits r => exact range_iff hS hD hx r
  | unitIn us =>
    rw [valueShape, conforms_unitIn hS hx]
    rcases x with n | l
    · simp [ValueTest.test]
    · simp only [ValueTest.test]
      cases hu : l.unit? <;> simp [hu]
  | atLeast k => exact compare_iff hS hx .minInclusive k
  | atMost k => exact compare_iff hS hx .maxInclusive k
  | greaterThan k => exact compare_iff hS hx .minExclusive k
  | lessThan k => exact compare_iff hS hx .maxExclusive k
  | oneOf values =>
    simp only [ValueTest.listed, List.any_eq_false] at ht
    simp only [valueShape, Conforms, ValueTest.test, List.contains_iff_mem]
    rcases x with n | l
    · constructor
      · rintro ⟨v, hv, h⟩
        rcases v with i | l <;> simp [object, Term.ofValue] at h
        subst h; simpa [Value.map] using hv
      · intro h
        exact ⟨_, h, rfl⟩
    · constructor
      · rintro ⟨v, hv, h⟩
        rcases v with i | l'
        · cases l <;> simp [object, litObject, Term.ofValue] at h
        · have hc := ht _ hv
          cases l <;> cases l' <;> simp_all [object, litObject, Term.ofValue, Value.isQuantity,
            Value.map]
      · intro h
        have hc := ht _ h
        refine ⟨_, h, ?_⟩
        cases l <;> simp_all [object, litObject, Term.ofValue, Value.isQuantity, Value.map]
  | not t ih =>
    simp only [ValueTest.listed] at ht
    simp [valueShape, conforms_not, ValueTest.test, ih ht]
  | and a b iha ihb =>
    simp only [ValueTest.listed, List.any_append, Bool.or_eq_false_iff] at ht
    simp [valueShape, conforms_and, ValueTest.test, iha ht.1, ihb ht.2]
  | or a b iha ihb =>
    simp only [ValueTest.listed, List.any_append, Bool.or_eq_false_iff] at ht
    simp [valueShape, conforms_or, ValueTest.test, iha ht.1, ihb ht.2]

section Focus
variable (hS : SchemaOk S) (hD : DataOk g iri) {e : NodeId} (he : HasNode g e)
  {π : Leanonia.Path S.Property} (hπ : pathExportable π = true)
include hS hD he hπ

theorem values_iff (s : Shape) (Q : Cell → Prop)
    (hQ : ∀ c, CellOk g c → (Conforms (render g iri) s (object iri c) ↔ Q c)) (y : RTerm) :
    (PathValue (render g iri) (exportPath S π) (.node (.iri (iri e))) y ∧
        Conforms (render g iri) s y) ↔
      ∃ c, (g.Reach π (.node e) c ∧ Q c) ∧ y = object iri c := by
  rw [show (Term.node (.iri (iri e)) : RTerm) = object iri (.filled (.node e)) from rfl,
    path_iff hS hD π hπ (.node e) (Or.inr ⟨e, rfl, he⟩)]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hs⟩
    exact ⟨c, ⟨hc, (hQ c (reach_ok hc)).mp hs⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hq⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, (hQ c (reach_ok hc)).mpr hq⟩

theorem count_iff (s : Shape) (Q : Cell → Prop)
    (hQ : ∀ c, CellOk g c → (Conforms (render g iri) s (object iri c) ↔ Q c))
    (n : Nat) (mx : Option Nat) :
    Conforms (render g iri) (.count (exportPath S π) s n mx) (.node (.iri (iri e))) ↔
      Count.AtLeast n (fun c => g.Reach π (.node e) c ∧ Q c) ∧
        ∀ m, mx = some m → Count.AtMost m (fun c => g.Reach π (.node e) c ∧ Q c) := by
  have ht := fun k => transport hD (fun c hc => reach_ok hc.1)
    (values_iff hS hD he hπ s Q hQ) k
  simp only [Conforms]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(ht n).1.mp h1, fun m hm => (ht m).2.mp (h2 m hm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(ht n).1.mpr h1, fun m hm => (ht m).2.mpr (h2 m hm)⟩

theorem all_iff (s : Shape) (Q : Cell → Prop)
    (hQ : ∀ c, CellOk g c → (Conforms (render g iri) s (object iri c) ↔ Q c)) :
    Conforms (render g iri) (.all (exportPath S π) s) (.node (.iri (iri e))) ↔
      ∀ c, g.Reach π (.node e) c → Q c := by
  simp only [Conforms]
  rw [show (Term.node (.iri (iri e)) : RTerm) = object iri (.filled (.node e)) from rfl]
  simp only [path_iff hS hD π hπ (.node e) (Or.inr ⟨e, rfl, he⟩)]
  constructor
  · intro h c hc
    exact (hQ c (reach_ok hc)).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (hQ c (reach_ok hc)).mpr (h c hc)

end Focus

theorem shape_each (hS : SchemaOk S) (hD : DataOk g iri) (t : ValueTest S.Class)
    (ht : t.listed.any Value.isQuantity = false) (c : Cell) (hc : CellOk g c) :
    Conforms (render g iri) (.or unknownShape (.or absentShape (.or voidShape (valueShape S t))))
        (object iri c) ↔ ∀ x, c = .filled x → t.test g.hasType iri x = true := by
  simp only [conforms_or, conforms_unknown hS hD hc, conforms_absent hD hc, conforms_void hS hD hc]
  rcases c with x | u | _ | v
  · rw [value_iff hS hD t ht hc]
    simp
  all_goals simp

theorem shape_mayMatch (hS : SchemaOk S) (hD : DataOk g iri) (t : ValueTest S.Class)
    (ht : t.listed.any Value.isQuantity = false) (c : Cell) (hc : CellOk g c) :
    Conforms (render g iri)
        (.and (.not absentShape) (.or unknownShape (.or voidShape (valueShape S t)))) (object iri c) ↔
      Slot.mayMatch (t.test g.hasType iri) c = true := by
  simp only [conforms_and, conforms_not, conforms_or, conforms_unknown hS hD hc,
    conforms_absent hD hc, conforms_void hS hD hc]
  rcases c with x | u | _ | v
  · rw [value_iff hS hD t ht hc]
    simp [Slot.mayMatch]
  all_goals simp [Slot.mayMatch]

theorem shape_passes (hS : SchemaOk S) (hD : DataOk g iri) (t : ValueTest S.Class)
    (ht : t.listed.any Value.isQuantity = false) (c : Cell) (hc : CellOk g c) :
    Conforms (render g iri) (.and filledShape (valueShape S t)) (object iri c) ↔
      Slot.passes (t.test g.hasType iri) c = true := by
  rw [conforms_and, conforms_filled hS hD hc]
  rcases c with x | u | _ | v
  · rw [value_iff hS hD t ht hc]
    simp [Slot.passes]
  all_goals simp [Slot.passes]

theorem test_iff (hS : SchemaOk S) (hD : DataOk g iri) {e : NodeId} (he : HasNode g e)
    {π : Leanonia.Path S.Property} (hπ : pathExportable π = true) (t : Test S.Class)
    (ht : t.listed.any Value.isQuantity = false) :
    Conforms (render g iri) (testShape S (exportPath S π) t) (.node (.iri (iri e))) ↔
      t.Holds (fun t x => t.test g.hasType iri x) (g.Reach π (.node e)) := by
  cases t with
  | stated =>
    rw [testShape, count_iff hS hD he hπ .any (fun _ => True) (fun _ _ => Iff.rfl)]
    simp [Test.Holds, count_atLeast_one]
  | minCount n =>
    rw [testShape, count_iff hS hD he hπ _ (fun c => Slot.promisesValue c = true)
      (fun c hc => by rw [conforms_not, conforms_absent hD hc]; cases c <;> simp [Slot.promisesValue])]
    simp [Test.Holds]
  | maxCount n =>
    rw [testShape, count_iff hS hD he hπ _ (fun c => Slot.hasValue c = true)
      (fun c hc => by
        rw [conforms_not, conforms_or, conforms_absent hD hc, conforms_void hS hD hc]
        cases c <;> simp [Slot.hasValue])]
    simp [Test.Holds, count_atLeast_zero]
  | each t =>
    simp only [Test.listed] at ht
    rw [testShape, all_iff hS hD he hπ _ _ (shape_each hS hD t ht)]
    simp only [Test.Holds]
    constructor
    · intro h x hx
      exact h _ hx x rfl
    · rintro h c hc x rfl
      exact h x hc
  | minCountOf n t =>
    simp only [Test.listed] at ht
    rw [testShape, count_iff hS hD he hπ _ _ (shape_mayMatch hS hD t ht)]
    simp [Test.Holds]
  | maxCountOf n t =>
    simp only [Test.listed] at ht
    rw [testShape, count_iff hS hD he hπ _ _ (shape_passes hS hD t ht)]
    simp [Test.Holds, count_atLeast_zero]
  | consistent =>
    rw [testShape, conforms_or,
      count_iff hS hD he hπ _ (fun c => ∃ x, c = .filled x) (fun c hc => conforms_filled hS hD hc),
      count_iff hS hD he hπ _ (fun c => Slot.isMarker c = true) (fun c hc => conforms_marker hS hD hc)]
    simp only [Test.Holds, Option.some.injEq, forall_eq', count_atMost_zero]
    simp only [count_atLeast_zero, true_and]
    constructor
    · rintro (h | h) ⟨⟨x, hx⟩, m, hm, hmk⟩
      · exact h _ ⟨hx, x, rfl⟩
      · exact h m ⟨hm, hmk⟩
    · intro h
      by_cases hf : ∃ x, g.Reach π (.node e) (.filled x)
      · refine Or.inr fun m ⟨hm, hmk⟩ => h ⟨hf, m, hm, hmk⟩
      · refine Or.inl fun c ⟨hc, x, hx⟩ => hf ⟨x, hx ▸ hc⟩

theorem cond_iff (hS : SchemaOk S) (hD : DataOk g iri) (w : Condition S.Class S.Property)
    (hw : conditionExportable w = true) (hl : w.listed.any Value.isQuantity = false) {e : NodeId}
    (he : HasNode g e) :
    Conforms (render g iri) (conditionShape S w) (.node (.iri (iri e))) ↔ g.When iri w e := by
  induction w with
  | always => simp [conditionShape, Conforms, Graph.When]
  | is c =>
    rw [conditionShape, show (Term.node (.iri (iri e)) : RTerm) = object iri (.filled (.node e)) from rfl,
      isA_iff hS hD (Or.inr ⟨e, rfl, he⟩) c]
    simp [ValueTest.test, Graph.When]
  | some path t =>
    simp only [conditionExportable] at hw
    simp only [Condition.listed] at hl
    rw [conditionShape, count_iff hS hD he hw _ _ (shape_passes hS hD t hl)]
    simp only [count_atLeast_one, reduceCtorEq, false_implies, implies_true, and_true, Graph.When]
    constructor
    · rintro ⟨c, hc, hp⟩
      rcases c with x | u | _ | v <;> simp [Slot.passes] at hp
      exact ⟨x, hc, hp⟩
    · rintro ⟨x, hc, hp⟩
      exact ⟨_, hc, by simpa [Slot.passes] using hp⟩
  | not c ih =>
    simp only [conditionExportable] at hw
    simp only [Condition.listed] at hl
    simp [conditionShape, conforms_not, Graph.When, ih hw hl]
  | and a b iha ihb =>
    simp only [conditionExportable, Bool.and_eq_true] at hw
    simp only [Condition.listed, List.any_append, Bool.or_eq_false_iff] at hl
    simp [conditionShape, conforms_and, Graph.When, iha hw.1 hl.1, ihb hw.2 hl.2]
  | or a b iha ihb =>
    simp only [conditionExportable, Bool.and_eq_true] at hw
    simp only [Condition.listed, List.any_append, Bool.or_eq_false_iff] at hl
    simp [conditionShape, conforms_or, Graph.When, iha hw.1 hl.1, ihb hw.2 hl.2]

theorem body_iff (hS : SchemaOk S) (hD : DataOk g iri) (r : Rule S.Class S.Property)
    (hr : ruleExportable r = true) (hl : r.listed.any Value.isQuantity = false) {e : NodeId}
    (he : HasNode g e) :
    Conforms (render g iri) (ruleBody S r) (.node (.iri (iri e))) ↔ g.Holds iri r e := by
  simp only [ruleExportable, Bool.and_eq_true] at hr
  simp only [Rule.listed, List.any_append, Bool.or_eq_false_iff] at hl
  obtain ⟨hπ, hw⟩ := hr
  have htest := test_iff hS hD he hπ r.test hl.1
  have hcond := cond_iff hS hD r.when hw hl.2 he
  unfold ruleBody Graph.Holds
  split
  · rename_i h
    rw [htest]
    simp [h, Graph.When]
  · rw [conforms_or, conforms_not, hcond, htest]
    constructor
    · rintro (h | h) hw
      · exact absurd hw h
      · exact h
    · intro h
      by_cases hw : g.When iri r.when e
      · exact Or.inr (h hw)
      · exact Or.inl hw

theorem targets_hasNode {T : Leanonia.Target S.Class S.Property} {e : NodeId}
    (h : g.Targets T e) : HasNode g e := by
  cases T with
  | classes cs =>
    obtain ⟨c, -, hc⟩ := h
    obtain ⟨k, hk, -⟩ := (Graph.hasType_iff g e c).mp hc
    exact HasNode.type hk
  | subjectsOf p =>
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
    exact HasNode.subject (mem_cellRows.mpr hc)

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

theorem targets_iff (hS : SchemaOk S) (T : Leanonia.Target S.Class S.Property)
    (t : RTerm) :
    (∃ T' ∈ exportTarget S T, Focus (render g iri) T' t) ↔
      ∃ e, t = .node (.iri (iri e)) ∧ g.Targets T e := by
  cases T with
  | classes cs =>
    simp only [exportTarget, List.mem_map, List.mem_filter, Function.comp]
    constructor
    · rintro ⟨_, ⟨k, ⟨-, hk⟩, rfl⟩, hf⟩
      obtain ⟨e, rfl, he⟩ := (focus_class hS k t).mp hf
      obtain ⟨c, hc, hkc⟩ := List.any_eq_true.mp hk
      exact ⟨e, rfl, c, hc, (Graph.hasType_iff g e c).mpr ⟨k, he, hkc⟩⟩
    · rintro ⟨e, rfl, c, hc, h⟩
      obtain ⟨k, hk, hkc⟩ := (Graph.hasType_iff g e c).mp h
      exact ⟨_, ⟨k, ⟨S.classes_complete k, List.any_eq_true.mpr ⟨c, hc, hkc⟩⟩, rfl⟩,
        (focus_class hS k _).mpr ⟨e, rfl, hk⟩⟩
  | subjectsOf p =>
    simp only [exportTarget, List.mem_singleton, exists_eq_left, Focus, Graph.Targets]
    constructor
    · rintro ⟨s, o, rfl, h⟩
      obtain ⟨e, c, hr, rfl, -⟩ := (mem_render_prop hS).mp h
      exact ⟨e, rfl, List.ne_nil_of_mem (mem_cellRows.mp hr)⟩
    · rintro ⟨e, rfl, h⟩
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨_, _, rfl, (mem_render_prop hS).mpr ⟨e, c, mem_cellRows.mpr hc, rfl, rfl⟩⟩

theorem rule_agree (hS : SchemaOk S) (hD : DataOk g iri) (r : Rule S.Class S.Property)
    (hr : r ∈ S.allRules) (t : RTerm) :
    Violates (render g iri) (exportRule S r) t ↔
      ∃ e, t = .node (.iri (iri e)) ∧ g.Targets r.target e ∧ ¬ g.Holds iri r e := by
  simp only [Violates, exportRule]
  rw [targets_iff hS r.target t]
  have hb := fun {e : NodeId} (he : g.Targets r.target e) =>
    body_iff hS hD r (hS.paths r hr) (hS.values r hr) (targets_hasNode he)
  constructor
  · rintro ⟨⟨e, rfl, he⟩, hn⟩
    exact ⟨e, rfl, he, fun h => hn ((hb he).mpr h)⟩
  · rintro ⟨e, rfl, he, hh⟩
    exact ⟨⟨e, rfl, he⟩, fun h => hh ((hb he).mp h)⟩

end Agree

section Checks
variable {S : Schema}

theorem filter_nil {α : Type} {p : α → Bool} {l : List α} (h : l.filter p = []) :
    ∀ x ∈ l, p x = false := by
  intro x hx
  cases hp : p x
  · rfl
  · have : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, hp⟩
    rw [h] at this
    cases this

theorem two_le_count {α β : Type} [DecidableEq β] {f : α → β} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hf : f a = f b) : 2 ≤ (l.map f).count (f a) := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.map_cons, List.count_cons]
    by_cases hx : x = a
    · subst hx
      have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left fun h => hab h.symm
      have : 0 < (rest.map f).count (f x) :=
        List.count_pos_iff.mpr (by rw [hf]; exact List.mem_map_of_mem hb')
      rw [ite_eq_left (beq_self_eq_true _)]
      omega
    · have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left fun h => hx h.symm
      have h1 : 0 < (rest.map f).count (f a) := List.count_pos_iff.mpr (List.mem_map_of_mem ha')
      by_cases hxb : x = b
      · subst hxb
        rw [ite_eq_left (by simp [hf])]
        omega
      · have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left fun h => hxb h.symm
        have := ih ha' hb'
        split <;> omega

theorem inj_of_duplicates {α β : Type} [DecidableEq β] {f : α → β} {l : List α}
    (hl : ∀ a : α, a ∈ l) (h : Util.duplicates (l.map f) = []) : ∀ a b, f a = f b → a = b := by
  intro a b hf
  apply Classical.byContradiction
  intro hab
  have hc := two_le_count (hl a) (hl b) hab hf
  have hm : f a ∈ ((l.map f).filter fun x => (l.map f).count x > 1) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (hl a), by simp; omega⟩
  have : f a ∈ Util.duplicates (l.map f) := List.mem_eraseDups.mpr hm
  rw [h] at this
  cases this

theorem SchemaOk.of_problems (hP : Schema.problems S = []) (hX : problems S = []) :
    SchemaOk S := by
  simp only [Leanonia.Schema.problems, List.append_eq_nil_iff, List.map_eq_nil_iff] at hP
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff] at hX
  refine ⟨inj_of_duplicates S.classes_complete hP.1.1.1.1.1.1.1.1,
    inj_of_duplicates S.properties_complete hP.1.1.1.1.1.1.1.2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have := filter_nil hX.1.1.1.1 p (S.properties_complete p)
    simp [hp] at this
  · intro c hc
    have := filter_nil hX.1.1.1.2 c (S.classes_complete c)
    simp [hc] at this
  · intro r hr
    have := filter_nil hX.1.1.2 r hr
    simpa using this
  · intro r hr
    exact filter_nil hP.2 r hr

theorem mem_nodes {g : Graph S} {n : NodeId} (h : HasNode g n) : n ∈ nodes g := by
  simp only [nodes, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists]
  rcases h with (⟨k, hk⟩ | ⟨p, c, hc⟩) | ⟨s, p, hc⟩
  · exact Or.inl ⟨n, k, hk, rfl⟩
  · exact Or.inr ⟨n, p, c, mem_cellRows.mpr hc, List.mem_cons_self ..⟩
  · exact Or.inr ⟨s, p, _, mem_cellRows.mpr hc, by simp⟩

theorem DataOk.of_dataProblems {g : Graph S} {iri : NodeId → IRI} (h : dataProblems g iri = []) :
    DataOk g iri := by
  simp only [dataProblems, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨hdup, habs⟩, -⟩ := h
  have hown : ∀ n ∈ nodes g, (iriOwners iri (nodes g))[iri n]? = some n := by
    intro n hn
    have hf : ((nodes g).filter fun n => (iriOwners iri (nodes g))[iri n]? != some n) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have : iri x ∈ Util.dedup (((nodes g).filter fun n =>
          (iriOwners iri (nodes g))[iri n]? != some n).map iri) :=
        (Util.mem_dedup _ _).mpr (List.mem_map_of_mem hx)
      rw [hdup] at this
      cases this
    have := filter_nil hf n hn
    simpa using this
  refine ⟨fun a b ha hb hab => ?_, fun a ha hab => ?_⟩
  · have h1 := hown a (mem_nodes ha)
    have h2 := hown b (mem_nodes hb)
    rw [hab, h2] at h1
    exact (Option.some.inj h1).symm
  · split at habs
    · rename_i hany
      cases habs
    · rename_i hany
      exact hany (List.any_eq_true.mpr ⟨a, mem_nodes ha, by simp [hab]⟩)

theorem hasNode_of_mem_nodes {g : Graph S} {n : NodeId} (h : n ∈ nodes g) : HasNode g n := by
  simp only [nodes, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists] at h
  rcases h with ⟨a, k, hk, rfl⟩ | ⟨e, p, c, hr, hn⟩
  · exact HasNode.type hk
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact HasNode.subject hr
    · split at hn
      · rw [List.mem_singleton] at hn
        subst hn
        exact HasNode.value hr
      · cases hn

theorem iriOwners_get {iri : NodeId → IRI} {ns : List NodeId} {n : NodeId}
    (hinj : ∀ a ∈ ns, iri a = iri n → a = n) (m : Std.HashMap IRI NodeId)
    (h : n ∈ ns ∨ m[iri n]? = some n) :
    (ns.foldl (fun m n => m.insert (iri n) n) m)[iri n]? = some n := by
  induction ns generalizing m with
  | nil => simpa using h
  | cons x rest ih =>
    rw [List.foldl_cons]
    apply ih (fun a ha => hinj a (List.mem_cons_of_mem _ ha))
    rw [Std.HashMap.getElem?_insert]
    by_cases hxi : iri x = iri n
    · right
      simp [hinj x List.mem_cons_self hxi]
    · simp only [beq_iff_eq, hxi]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hxi
        · exact Or.inl h
      · exact Or.inr h

theorem dataProblems_eq_nil {g : Graph S} {iri : NodeId → IRI}
    (hinj : ∀ a ∈ nodes g, ∀ b ∈ nodes g, iri a = iri b → a = b)
    (habs : ∀ a ∈ nodes g, iri a ≠ hrdfAbsent)
    (hlit : ∀ e p l, Slot.filled (.lit l) ∈ g.cells e p → printsAsOther l = false) :
    dataProblems g iri = [] := by
  have hf : ((nodes g).filter fun n => (iriOwners iri (nodes g))[iri n]? != some n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro n hn
    simp [iriOwners, iriOwners_get (fun a ha h => hinj a ha n hn h) {} (Or.inl hn)]
  have ha : ((nodes g).any fun n => iri n == hrdfAbsent) = false := by
    apply List.any_eq_false.mpr
    intro n hn h
    exact habs n hn (by simpa using h)
  simp only [dataProblems, hf, ha, List.map_nil, Util.dedup_eq_eraseDups, List.append_eq_nil_iff,
    List.filterMap_eq_nil_iff]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨e, p, c⟩ hr
  rcases c with (⟨n | l⟩ | u | _ | v)
  · rfl
  · simp [hlit e p l (mem_cellRows.mp hr)]
  all_goals rfl

end Checks

-- ANCHOR: shacl-agreement
theorem shacl_agreement {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : problems (O.schemaOf c) = [])
    (hD : dataProblems (d.view.get c) d.iri = []) :
    ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
      Violates (render (d.view.get c) d.iri) (exportRule (O.schemaOf c) r) t ↔
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations := by
  intro r hr t
  rw [rule_agree (SchemaOk.of_problems hP hX) (DataOk.of_dataProblems hD) r hr t]
  constructor
  · rintro ⟨e, rfl, ht, hh⟩
    obtain ⟨detail, hd⟩ := (mem_check_violations d c r e).mpr ⟨hr, ht, hh⟩
    exact ⟨e, detail, rfl, hd⟩
  · rintro ⟨e, detail, rfl, hd⟩
    obtain ⟨-, ht, hh⟩ := (mem_check_violations d c r e).mp ⟨detail, hd⟩
    exact ⟨e, rfl, ht, hh⟩
-- ANCHOR_END: shacl-agreement

theorem shacl_agreement_schema {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : problems (O.schemaOf c) = [])
    (hD : dataProblems (d.view.get c) d.iri = []) (shape : IRI) (t : RTerm) :
    Violation (render (d.view.get c) d.iri) (exportSchema (O.schemaOf c)) shape t ↔
      ∃ r ∈ (O.schemaOf c).allRules, (exportRule (O.schemaOf c) r).iri = shape ∧
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations := by
  simp only [Violation, exportSchema, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hs, hv⟩
    exact ⟨r, hr, hs, (shacl_agreement d c hP hX hD r hr t).mp hv⟩
  · rintro ⟨r, hr, hs, h⟩
    exact ⟨_, ⟨r, hr, rfl⟩, hs, (shacl_agreement d c hP hX hD r hr t).mpr h⟩

end Leanonia.Shacl
