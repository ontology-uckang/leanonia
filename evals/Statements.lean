import Leanonia

set_option autoImplicit false

namespace Statements
open Leanonia

theorem ac09_check_sound :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → d.Satisfies :=
  fun _ d => Leanonia.check_sound d

theorem ac09_check_complete :
    ∀ (O : Ontology) (d : Dataset O), d.Satisfies → (check d).violations = [] :=
  fun _ d => Leanonia.check_complete d

theorem ac09_check_settled :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → (check d).pending = [] →
      d.Satisfies ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p :=
  fun _ d => Leanonia.check_settled d

theorem ac09_preservation :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.Satisfies → d.apply step = .accepted d' r lc → d'.Satisfies :=
  fun _ d step d' r lc hs h => Leanonia.apply_preserves d step d' r lc hs h

theorem ac09_local_check :
    ∀ (O : Ontology) (d d' : Dataset O),
      d.Satisfies → (localCheck d d').findings = [] → d'.Satisfies :=
  fun _ d d' hs hf => Leanonia.localCheck_sound d d' hs hf

theorem ac09_preservation_rules :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.RulesHold → d.BindingsHold → d.apply step = .accepted d' r lc →
        d'.RulesHold ∧ d'.BindingsHold :=
  fun _ d step d' r lc hr hb h => Leanonia.apply_preserves_rules d step d' r lc hr hb h

theorem ac06_prefix :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.apply step = .accepted d' r lc → d' = d.append r ∧ d.Extends d' :=
  fun _ d step d' r lc h => Leanonia.apply_extends d step d' r lc h

theorem ac07_activation :
    ∀ (O : Ontology) (d d' : Dataset O), d.view.base = d'.view.base → d.iri = d'.iri →
      ∀ (b : Binding O.base O.Aspect O.schema) (e : NodeId), d.Active b e ↔ d'.Active b e :=
  fun _ d d' hbase hiri _ _ => by simp only [Dataset.Active, Graphs.Active, hbase, hiri]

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

section EventLevel

example (O : Ontology) (d : Dataset O) (ev : NodeId) (h1 : (ev, Status.committed) ∈ d.statuses)
    (h2 : (ev, Status.aborted) ∈ d.statuses) : ¬ d.Satisfies :=
  fun h => h.events.statuses ev h1 h2

example (O : Ontology) (d : Dataset O) (v : NodeId) (h : 2 ≤ (d.committedFills v).length) :
    ¬ d.Satisfies :=
  fun hs => absurd (hs.events.fills v) (by omega)

example (O : Ontology) (d : Dataset O) (v : NodeId) (x : Value NodeId) (h1 : d.fillOf? v = some x)
    (h2 : d.admits v x = false) : ¬ d.Satisfies :=
  fun hs => by simp [hs.events.accepted v x h1] at h2

example (O : Ontology) (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) (v : NodeId) (x : Value NodeId) (hl : d.live e = true)
    (hv : Slot.void v ∈ (d.graphs.get c).cells e p)
    (hx : Slot.filled x ∈ (d.graphs.get c).cells e p) : ¬ d.Satisfies :=
  fun hs => hs.voids c e p v x hl hv hx

end EventLevel

section Generic

example (O : Ontology) (d : Dataset O) (b : Binding O.base O.Aspect O.schema) (hb : b ∈ O.bindings)
    (e : NodeId) (ha : d.Active b e)
    (hl : (d.view.aspects b.left).hasType e b.leftClass = true)
    (hr : (d.view.aspects b.right).hasType e b.rightClass = false) : ¬ d.Satisfies :=
  fun hs => by simpa [hl, hr] using hs.bindings b hb e ha

example (O : Ontology) (d : Dataset O) (b : Binding O.base O.Aspect O.schema) (hb : b ∈ O.bindings)
    (e : NodeId) (ha : d.Active b e)
    (hl : (d.view.aspects b.left).hasType e b.leftClass = false)
    (hr : (d.view.aspects b.right).hasType e b.rightClass = true) : ¬ d.Satisfies :=
  fun hs => by simpa [hl, hr] using hs.bindings b hb e ha

end Generic

namespace BindingLevel

example (O : Ontology) (d : Dataset O) (h : O.bindings = []) :
    d.Satisfies ↔ d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold :=
  ⟨fun hs => ⟨hs.rules, hs.voids, hs.events⟩,
   fun hs => ⟨hs.1, hs.2.1, hs.2.2, fun b hb => absurd hb (by simp [h])⟩⟩

example (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold)
    (h : d.apply step = .accepted d' r lc) : d'.RulesHold ∧ d'.VoidsAlone ∧ d'.EventsHold :=
  Leanonia.localCheck_preserves_rules_voids_events d d' hs (Leanonia.apply_accepted d step d' r lc h).2

inductive BC where
  | thing
  deriving DecidableEq, Repr

inductive BP where
  | temp
  deriving DecidableEq, Repr

def u : IRI := ⟨"http://example.org/m#U"⟩

abbrev B : Schema where
  name := "default"
  shapeNamespace := "http://example.org/m/shapes/default#"
  Class := BC
  Property := BP
  classes := [.thing]
  properties := [.temp]
  classIri _ := ⟨"http://example.org/m#Thing"⟩
  propertyIri _ := ⟨"http://example.org/m#temp"⟩
  range _ := .quantity [u]

inductive XC where
  | x
  deriving DecidableEq, Repr

abbrev X : Schema where
  name := "left"
  shapeNamespace := "http://example.org/m/shapes/left#"
  Class := XC
  Property := Empty
  classes := [.x]
  properties := []
  classIri _ := ⟨"http://example.org/m#X"⟩
  propertyIri p := nomatch p
  range p := nomatch p

inductive YC where
  | y | ySub
  deriving DecidableEq, Repr

abbrev Y : Schema where
  name := "right"
  shapeNamespace := "http://example.org/m/shapes/right#"
  Class := YC
  Property := Empty
  classes := [.y, .ySub]
  properties := []
  classIri
    | .y => ⟨"http://example.org/m#Y"⟩
    | .ySub => ⟨"http://example.org/m#YSub"⟩
  propertyIri p := nomatch p
  range p := nomatch p
  parents
    | .ySub => [.y]
    | .y => []

inductive A where
  | left | right
  deriving DecidableEq, Repr

abbrev O : Ontology where
  name := "m"
  base := B
  Aspect := A
  aspects := [.left, .right]
  schema
    | .left => X
    | .right => Y
  graphIri
    | .left => ⟨"http://example.org/m/graph/left"⟩
    | .right => ⟨"http://example.org/m/graph/right"⟩
  bindings := [{ left := .left, leftClass := .x, right := .right, rightClass := .y,
                 when := .some (.prop .temp) (.atLeast (.quantity ⟨80, u⟩)) }]

def bnd : Binding O.base O.Aspect O.schema := O.bindings[0]

def graphs (cell : Slot NodeId Quantity) (gx : Graph X) (gy : Graph Y) : Graphs O :=
  { base := { types := [(⟨0⟩, .thing)], facts := [⟨⟨0⟩, .temp, cell⟩] }
    aspects := fun | .left => gx | .right => gy }

def iri : NodeId → IRI := fun _ => ⟨""⟩

def onlyX : Graph X := { types := [(⟨0⟩, .x)] }
def subY : Graph Y := { types := [(⟨0⟩, .ySub)] }

theorem cells_temp (cell : Slot NodeId Quantity) (gx : Graph X) (gy : Graph Y) :
    (graphs cell gx gy).base.cells ⟨0⟩ .temp = [cell.map id (fun q => .lit (.quantity q))] := by
  cases cell <;> rfl

theorem not_active_unless_filled (cell : Slot NodeId Quantity) (gx : Graph X) (gy : Graph Y)
    (h : ∀ q, cell ≠ .filled q) : ¬ (graphs cell gx gy).Active iri bnd ⟨0⟩ := by
  rintro ⟨-, x, hx, -⟩
  rw [Graph.Reach.prop_iff, cells_temp, List.mem_singleton] at hx
  cases cell with
  | filled q => exact h q rfl
  | unknown _ => cases hx
  | absent => cases hx
  | void _ => cases hx

theorem active_iff (q : Quantity) (gx : Graph X) (gy : Graph Y) :
    (graphs (.filled q) gx gy).Active iri bnd ⟨0⟩ ↔
      orderTest (· != .lt) (.quantity ⟨80, u⟩) (.lit (.quantity q)) = true := by
  constructor
  · rintro ⟨-, x, hx, ht⟩
    rw [Graph.Reach.prop_iff, cells_temp, List.mem_singleton] at hx
    cases hx
    exact ht
  · intro ht
    refine ⟨⟨.thing, rfl⟩, .lit (.quantity q), ?_, ht⟩
    show (graphs (.filled q) gx gy).base.Reach (.prop .temp) (.node ⟨0⟩) _
    rw [Graph.Reach.prop_iff, cells_temp]
    exact List.mem_singleton_self _

example : ¬ (graphs (.filled ⟨80.0, u⟩) onlyX {}).Binds iri bnd ⟨0⟩ := by
  intro h
  have := h ((active_iff _ _ _).mpr (by decide))
  exact absurd this (by decide)

example (gx : Graph X) (gy : Graph Y) : (graphs (.filled ⟨79.9, u⟩) gx gy).Binds iri bnd ⟨0⟩ :=
  fun ha => absurd ((active_iff _ _ _).mp ha) (by decide)

example (gx : Graph X) (gy : Graph Y) :
    (graphs (.filled ⟨95, ⟨"http://example.org/m#V"⟩⟩) gx gy).Binds iri bnd ⟨0⟩ :=
  fun ha => absurd ((active_iff _ _ _).mp ha) (by decide)

example (gx : Graph X) (gy : Graph Y) : (graphs (.void ⟨1⟩) gx gy).Binds iri bnd ⟨0⟩ :=
  fun ha => absurd ha (not_active_unless_filled _ _ _ (by intro q h; cases h))

example (gx : Graph X) (gy : Graph Y) : (graphs (.unknown none) gx gy).Binds iri bnd ⟨0⟩ :=
  fun ha => absurd ha (not_active_unless_filled _ _ _ (by intro q h; cases h))

example (gx : Graph X) (gy : Graph Y) : (graphs .absent gx gy).Binds iri bnd ⟨0⟩ :=
  fun ha => absurd ha (not_active_unless_filled _ _ _ (by intro q h; cases h))

example : (graphs (.filled ⟨85, u⟩) onlyX subY).Binds iri bnd ⟨0⟩ := fun _ => by decide

example : ¬ (graphs (.filled ⟨85, u⟩) {} subY).Binds iri bnd ⟨0⟩ := by
  intro h
  have := h ((active_iff _ _ _).mpr (by decide))
  exact absurd this (by decide)

def base85 : Graph B := { types := [(⟨0⟩, .thing)], facts := [⟨⟨0⟩, .temp, .filled ⟨85, u⟩⟩] }

def withY : Dataset O :=
  { graphs := { base := base85, aspects := fun | .left => onlyX | .right => subY } }

def withoutY : Dataset O :=
  { graphs := { base := base85, aspects := fun | .left => onlyX | .right => {} } }

theorem view_base_withY : withY.view.base = (graphs (.filled ⟨85, u⟩) onlyX subY).base := rfl
theorem view_base_withoutY : withoutY.view.base = (graphs (.filled ⟨85, u⟩) onlyX {}).base := rfl

example : withY.view.base = withoutY.view.base := by rw [view_base_withY, view_base_withoutY]; rfl
example : withY.iri = withoutY.iri := rfl

example : withY.Active bnd ⟨0⟩ ∧ withoutY.Active bnd ⟨0⟩ :=
  ⟨(active_iff _ onlyX subY).mpr (by decide), (active_iff _ onlyX {}).mpr (by decide)⟩

example : withY.view.Binds withY.iri bnd ⟨0⟩ := fun _ => by decide

example : ¬ withoutY.BindingsHold := by
  intro h
  have ha : withoutY.view.Active withoutY.iri bnd ⟨0⟩ :=
    (active_iff _ onlyX {}).mpr (by decide)
  have := h bnd (List.mem_singleton_self _) ⟨0⟩ ha
  exact absurd this (by decide)

end BindingLevel

namespace ClassifyLevel

inductive Class where
  | item | red | blue
  deriving DecidableEq, Repr

inductive Property where
  | link
  deriving DecidableEq, Repr

def toy (s : String) : IRI := ⟨"http://example.org/toy#" ++ s⟩

def redDef : Definition Class Property :=
  { cls := .red, expr := .and (.cls .item) (.some (.prop .link) (.cls .blue)) }

def blueDef : Definition Class Property :=
  { cls := .blue, expr := .and (.cls .item) (.some (.prop .link) (.cls .red)) }

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/toy/shapes#"
  Class := Class
  Property := Property
  classes := [.item, .red, .blue]
  properties := [.link]
  classIri
    | .item => toy "Item"
    | .red => toy "Red"
    | .blue => toy "Blue"
  propertyIri | .link => toy "link"
  range | .link => .entity .item
  defs := [redDef, blueDef]

def link (a b : Nat) : Fact schema := { subject := ⟨a⟩, prop := .link, slot := .filled ⟨b⟩ }

def graph : Graph schema where
  types := [(⟨0⟩, .item), (⟨1⟩, .item), (⟨2⟩, .item), (⟨2⟩, .blue), (⟨3⟩, .item), (⟨4⟩, .item),
    (⟨5⟩, .item), (⟨6⟩, .item)]
  facts := [link 0 1, link 1 2, link 3 4, link 4 3, link 5 1, link 5 2, link 6 6]

theorem isSubclass_eq {k c : Class} (h : schema.isSubclass k c = true) : k = c := by
  cases k <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem linked {n : NodeId} {x : Value NodeId}
    (h : graph.Reach (.prop .link) (.node n) (.filled x)) :
    ∃ m : NodeId, x = .node m ∧
      (n.idx, m.idx) ∈ [(0, 1), (1, 2), (3, 4), (4, 3), (5, 1), (5, 2), (6, 6)] := by
  rw [Graph.Reach.prop_iff] at h
  simp [Graph.cells, graph, link] at h
  obtain ⟨a, ⟨ha, rfl⟩, hs⟩ := h
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Slot.map, Range.encode] at hs <;> subst hs <;> exact ⟨_, rfl, by decide⟩

theorem typed {n : NodeId} {c : Class} (h : graph.hasType n c = true) :
    c = .item ∨ (n.idx = 2 ∧ c = .blue) := by
  obtain ⟨k, hk, hs⟩ := (Graph.hasType_iff graph n c).mp h
  cases isSubclass_eq hs
  cases c <;> simp [graph] at hk ⊢
  subst hk
  rfl

def least (n : NodeId) (c : Class) : Prop :=
  c = .item ∨ (n.idx, c) ∈ [(2, .blue), (1, .red), (0, .blue), (5, .red), (5, .blue)]

theorem least_closed : graph.Closed least := by
  intro n c hd
  rcases hd with h | ⟨-, d, hd, hc, hm⟩
  · rcases typed h with rfl | ⟨h2, rfl⟩
    · exact .inl rfl
    · exact .inr (by simp [h2])
  · simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
    · simp only [redDef, blueDef, Graph.Matches] at hm hc
      obtain ⟨-, x, hx, hb⟩ := hm
      obtain ⟨m, rfl, hl⟩ := linked hx
      cases isSubclass_eq hc
      simp only [Graph.Matches, least, reduceCtorEq, false_or] at hb
      right
      generalize n.idx = i at hl ⊢
      generalize m.idx = j at hl hb
      simp at hl hb ⊢
      omega

theorem not_classified : ¬ graph.Classified ⟨3⟩ .red := fun h => by
  have := h least least_closed
  simp [least] at this

theorem entity (i : Nat) (hi : i ≤ 6) : graph.Entity ⟨i⟩ :=
  .inl ⟨.item, by
    simp only [graph]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega⟩

theorem item {M : NodeId → Class → Prop} (hM : graph.Closed M) (i : Nat) (hi : i ≤ 6) :
    M ⟨i⟩ .item :=
  hM _ _ (.inl (by
    simp only [Graph.hasType, Graph.typesOf, graph]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega))

theorem one_red : graph.Classified ⟨1⟩ .red := fun M hM =>
  hM _ _ (.inr ⟨entity 1 (by omega), redDef, by simp [schema], by decide,
    item hM 1 (by omega), .node ⟨2⟩, .prop (by decide), hM _ _ (.inl (by decide))⟩)

theorem classified_through_cycle : graph.Classified ⟨0⟩ .blue := fun M hM =>
  hM _ _ (.inr ⟨entity 0 (by omega), blueDef, by simp [schema], by decide,
    item hM 0 (by omega), .node ⟨1⟩, .prop (by decide), one_red M hM⟩)

theorem multiple : graph.Classified ⟨5⟩ .red ∧ graph.Classified ⟨5⟩ .blue :=
  ⟨fun M hM => hM _ _ (.inr ⟨entity 5 (by omega), redDef, by simp [schema], by decide,
      item hM 5 (by omega), .node ⟨2⟩, .prop (by decide), hM _ _ (.inl (by decide))⟩),
   fun M hM => hM _ _ (.inr ⟨entity 5 (by omega), blueDef, by simp [schema], by decide,
      item hM 5 (by omega), .node ⟨1⟩, .prop (by decide), one_red M hM⟩)⟩

def loop : NodeId → Class → Prop :=
  fun n c => graph.hasType n c = true ∨ (n = ⟨3⟩ ∧ c = .red) ∨ (n = ⟨4⟩ ∧ c = .blue)

theorem loop_supported : ∀ n c, loop n c → graph.Derives loop n c := by
  rintro n c (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .inl h
  · exact .inr ⟨entity 3 (by omega), redDef, by simp [schema], by decide,
      .inl (by decide), .node ⟨4⟩, .prop (by decide), .inr (.inr ⟨rfl, rfl⟩)⟩
  · exact .inr ⟨entity 4 (by omega), blueDef, by simp [schema], by decide,
      .inl (by decide), .node ⟨3⟩, .prop (by decide), .inr (.inl ⟨rfl, rfl⟩)⟩

end ClassifyLevel

theorem ac09_classify : ∀ (O : Ontology) (d : Dataset O) (c : Context O.Aspect) (n : NodeId)
    (k : (O.schemaOf c).Class),
    n ∈ (d.view.get c).classify.instances k ↔ (d.view.get c).Classified n k :=
  fun _ d c n k => (d.view.get c).mem_instances n k

theorem ac09_classified_fixpoint : ∀ (S : Schema) (g : Graph S),
    (∀ n k, g.Derives g.Classified n k ↔ g.Classified n k) ∧
      ∀ M, g.Closed M → ∀ n k, g.Classified n k → M n k :=
  fun _ g => ⟨g.classified_fixpoint, fun _ hM _ _ h => g.classified_least hM h⟩

theorem ac09_classified_least :
    ClassifyLevel.graph.Classified ⟨0⟩ .blue ∧ ¬ ClassifyLevel.graph.Classified ⟨3⟩ .red ∧
      (∃ M, (∀ n k, M n k → ClassifyLevel.graph.Derives M n k) ∧ M ⟨3⟩ .red) ∧
      ClassifyLevel.graph.Classified ⟨5⟩ .red ∧ ClassifyLevel.graph.Classified ⟨5⟩ .blue :=
  ⟨ClassifyLevel.classified_through_cycle, ClassifyLevel.not_classified,
    ⟨ClassifyLevel.loop, ClassifyLevel.loop_supported, .inr (.inl ⟨rfl, rfl⟩)⟩,
    ClassifyLevel.multiple⟩

theorem ac09_shacl_agreement :
    ∀ (O : Ontology) (d : Dataset O) (c : Context O.Aspect),
      Schema.problems (O.schemaOf c) = [] → Shacl.problems (O.schemaOf c) = [] →
      Shacl.dataProblems (d.view.get c) d.iri = [] →
      ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
        Shacl.Violates (Shacl.render (d.view.get c) d.iri) (Shacl.exportRule (O.schemaOf c) r) t ↔
          ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations :=
  fun _ d c hP hX hD => Shacl.shacl_agreement d c hP hX hD

namespace ShaclLevel
open Leanonia.Shacl

inductive C where
  | thing
  deriving DecidableEq, Repr

inductive P where
  | p
  deriving DecidableEq, Repr

def requiredRule : Rule C P :=
  { name := "p-required", target := .classes [.thing], path := .prop .p, test := .minCount 1 }

abbrev S : Schema where
  name := "m"
  shapeNamespace := "http://example.org/m/shapes#"
  Class := C
  Property := P
  classes := [.thing]
  properties := [.p]
  classIri _ := ⟨"http://example.org/m#Thing"⟩
  propertyIri _ := ⟨"http://example.org/m#p"⟩
  className _ := "Thing"
  propertyName _ := "p"
  range _ := .decimal
  rules := [requiredRule]

abbrev O : Ontology := Ontology.single "m" S

def rangeRule : Rule S.Class S.Property :=
  { name := "range(p)", target := .subjectsOf .p, path := .prop .p, test := .each (.fits .decimal) }

def e0 : IRI := ⟨"http://example.org/m/e0"⟩

def withAbsent : Dataset O :=
  { names := #[e0], graphs := { base := { types := [(⟨0⟩, .thing)], facts := [⟨⟨0⟩, .p, .absent⟩] } } }

def G : DataGraph Blank := render (withAbsent.view.get .base) withAbsent.iri

theorem iri_zero : withAbsent.iri ⟨0⟩ = e0 := rfl

theorem mem_cells {e : NodeId} {q : P} {c : Cell} :
    c ∈ (withAbsent.view.get .base).cells e q ↔ e = ⟨0⟩ ∧ c = .absent := by
  cases q
  show c ∈ withAbsent.graphs.base.cells e .p ↔ _
  simp [Graph.cells, withAbsent]
  constructor
  · rintro ⟨w, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩

theorem mem_G {t : Triple Blank} :
    t ∈ G ↔ t = ⟨.iri e0, rdfType, .node (.iri ⟨"http://example.org/m#Thing"⟩)⟩ ∨
      t = ⟨.iri e0, ⟨"http://example.org/m#p"⟩, .node (.iri hrdfAbsent)⟩ := by
  rw [G, mem_render]
  constructor
  · rintro (⟨n, k, hk, rfl⟩ | ⟨e, q, c, hr, rfl⟩ | ⟨e, q, c, hr, ht⟩)
    · have : (n, k) = (⟨0⟩, .thing) := List.mem_singleton.mp hk
      cases this
      exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := mem_cells.mp (mem_cellRows.mp hr)
      exact Or.inr rfl
    · obtain ⟨rfl, rfl⟩ := mem_cells.mp (mem_cellRows.mp hr)
      simp [describe] at ht
  · rintro (rfl | rfl)
    · exact Or.inl ⟨⟨0⟩, .thing, List.mem_singleton_self _, rfl⟩
    · exact Or.inr (Or.inl ⟨⟨0⟩, .p, .absent, mem_cellRows.mpr (mem_cells.mpr ⟨rfl, rfl⟩), rfl⟩)

theorem nodes_zero {n : NodeId} (h : n ∈ nodes (withAbsent.view.get .base)) : n = ⟨0⟩ := by
  rcases hasNode_of_mem_nodes h with (⟨k, hk⟩ | ⟨q, c, hc⟩) | ⟨s, q, hc⟩
  · have : (n, k) = (⟨0⟩, .thing) := List.mem_singleton.mp hk
    cases this
    rfl
  · exact (mem_cells.mp hc).1
  · cases (mem_cells.mp hc).2

example : Schema.problems (O.schemaOf .base) = [] := by decide

example : Shacl.problems (O.schemaOf .base) = [] := by decide

example : Shacl.dataProblems (withAbsent.view.get .base) withAbsent.iri = [] := by
  apply dataProblems_eq_nil
  · intro a ha b hb _
    rw [nodes_zero ha, nodes_zero hb]
  · intro a ha
    rw [nodes_zero ha, iri_zero]
    decide
  · intro e q l h
    cases (mem_cells.mp h).2

example : Violates G (exportRule S requiredRule) (.node (.iri e0)) := by
  refine ⟨⟨.cls ⟨"http://example.org/m#Thing"⟩, List.mem_singleton_self _, ?_⟩, ?_⟩
  · exact ⟨.iri e0, _, rfl, mem_G.mpr (Or.inl rfl), .refl _⟩
  · rintro ⟨⟨l, -, hlen, hall⟩, -⟩
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hlen
    obtain ⟨hp, hn⟩ := hall y hy
    cases hp with
    | pred h =>
      rcases mem_G.mp h with h | h <;> simp only [Triple.mk.injEq] at h
      · exact absurd h.2.1 (by decide)
      · exact hn h.2.2

example (t : RTerm) : ¬ Violates G (exportRule S rangeRule) t := by
  rintro ⟨⟨_, ht, hf⟩, hn⟩
  simp only [exportRule, exportTarget, rangeRule, List.mem_singleton] at ht
  subst ht
  obtain ⟨s, o, rfl, -⟩ := hf
  apply hn
  intro y hy
  cases hy with
  | pred h =>
    rcases mem_G.mp h with h | h <;> simp only [Triple.mk.injEq] at h
    · exact absurd h.2.1 (by decide)
    · exact Or.inr (Or.inl h.2.2)

end ShaclLevel

end Statements
