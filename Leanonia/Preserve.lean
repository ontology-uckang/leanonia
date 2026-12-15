import Leanonia.Submit
import Leanonia.CheckSound

namespace Leanonia

theorem ValueTest.test_frame {C : Type} (h h' : NodeId → C → Bool) (iri iri' : NodeId → IRI)
    (t : ValueTest C) (hc : ∀ c ∈ t.classList, ∀ n, h n c = h' n c)
    (hi : t.readsIris = true → iri = iri') (x : Value NodeId) :
    t.test h iri x = t.test h' iri' x := by
  induction t with
  | isA c =>
    cases x with
    | node n => exact hc c (by simp [classList]) n
    | lit _ => rfl
  | fits r =>
    cases r <;> cases x <;> first
      | rfl
      | (simp only [ValueTest.test, Range.fits]; rw [hc _ (by simp [classList]) _])
      | (rename_i l; cases l <;> rfl)
  | unitIn _ => cases x <;> rfl
  | atLeast _ => cases x <;> rfl
  | atMost _ => cases x <;> rfl
  | greaterThan _ => cases x <;> rfl
  | lessThan _ => cases x <;> rfl
  | oneOf _ => simp [ValueTest.test, hi (by rfl)]
  | not t ih => simp [ValueTest.test, ih hc hi]
  | and a b iha ihb =>
    simp only [ValueTest.test]
    rw [iha (fun c hm => hc c (by simp [classList, hm])) (fun hr => hi (by simp [readsIris, hr])),
      ihb (fun c hm => hc c (by simp [classList, hm])) (fun hr => hi (by simp [readsIris, hr]))]
  | or a b iha ihb =>
    simp only [ValueTest.test]
    rw [iha (fun c hm => hc c (by simp [classList, hm])) (fun hr => hi (by simp [readsIris, hr])),
      ihb (fun c hm => hc c (by simp [classList, hm])) (fun hr => hi (by simp [readsIris, hr]))]

theorem Test.Holds_frame {C : Type} (vt vt' : ValueTest C → Value NodeId → Bool) (t : Test C)
    (V : Cell → Prop) (h : ∀ u ∈ t.valueTests, vt u = vt' u) :
    t.Holds vt V ↔ t.Holds vt' V := by
  cases t with
  | each u => simp only [Test.Holds, h u (by simp [valueTests])]
  | minCountOf n u => simp only [Test.Holds, h u (by simp [valueTests])]
  | maxCountOf n u => simp only [Test.Holds, h u (by simp [valueTests])]
  | minCount _ => exact Iff.rfl
  | maxCount _ => exact Iff.rfl
  | stated => exact Iff.rfl
  | consistent => exact Iff.rfl

namespace Graph
variable {S : Schema}

theorem filter_map_eq {α : Type} (l : List α) (subj : α → NodeId) (prop : α → S.Property)
    (cell : α → Cell) (e : NodeId) (p : S.Property) :
    (l.filter (fun a => subj a == e && prop a == p)).map cell =
      ((l.filterMap fun a => if prop a == p then some (subj a, cell a) else none).filter
        (·.1 == e)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases hp : prop a = p <;> by_cases he : subj a = e <;>
      simp [hp, he, ih]

theorem cells_eq (g : Graph S) (e : NodeId) (p : S.Property) :
    g.cells e p = (((g.propRows p).filter (·.1 == e)).map (·.2)).eraseDups := by
  rw [cells, propRows, List.filter_append, List.map_append,
    filter_map_eq g.facts Fact.subject Fact.prop (fun f => f.slot.map id (S.range f.prop).encode),
    filter_map_eq g.misfits Misfit.subject Misfit.prop (fun m => Slot.filled m.value)]

theorem cells_congr {g g' : Graph S} {p : S.Property} (h : g.propRows p = g'.propRows p)
    (e : NodeId) : g.cells e p = g'.cells e p := by
  rw [cells_eq, cells_eq, h]

theorem mem_classRows (g : Graph S) (k : S.Class) (n : NodeId) :
    n ∈ g.classRows k ↔ (n, k) ∈ g.types := by
  simp only [classRows, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n', c⟩, hmem, h⟩
    by_cases hc : c = k
    · subst hc
      simp at h
      exact h ▸ hmem
    · simp [hc] at h
  · intro h
    exact ⟨(n, k), h, by simp⟩

theorem hasType_congr {g g' : Graph S} {c : S.Class}
    (h : ∀ k, S.isSubclass k c = true → g.classRows k = g'.classRows k) (n : NodeId) :
    g.hasType n c = g'.hasType n c := by
  rw [Bool.eq_iff_iff, hasType_iff, hasType_iff]
  constructor
  · rintro ⟨k, hmem, hk⟩
    exact ⟨k, (mem_classRows g' k n).mp (h k hk ▸ (mem_classRows g k n).mpr hmem), hk⟩
  · rintro ⟨k, hmem, hk⟩
    exact ⟨k, (mem_classRows g k n).mp ((h k hk).symm ▸ (mem_classRows g' k n).mpr hmem), hk⟩

structure Agree (g g' : Graph S) (iri iri' : NodeId → IRI) (rd : Reads S) : Prop where
  cells : ∀ p ∈ rd.properties, ∀ e, g.cells e p = g'.cells e p
  types : ∀ c ∈ rd.classes, ∀ n, g.hasType n c = g'.hasType n c
  iris : rd.iris = true → iri = iri'

theorem Reach.frame {g g' : Graph S} {path : Path S.Property} {v : Value NodeId} {c : Cell}
    (h : g.Reach path v c) (hcells : ∀ p ∈ path.propList, ∀ e, g.cells e p = g'.cells e p) :
    g'.Reach path v c := by
  induction h with
  | @prop p e _ hc => exact .prop ((hcells p (by simp [Path.propList]) e) ▸ hc)
  | @inv p _ x hc => exact .inv ((hcells p (by simp [Path.propList]) x) ▸ hc)
  | seq _ _ ih1 ih2 =>
    exact .seq (ih1 fun p hp => hcells p (by simp [Path.propList, hp]))
      (ih2 fun p hp => hcells p (by simp [Path.propList, hp]))
  | plusOne _ ih => exact .plusOne (ih fun p hp => hcells p (by simpa [Path.propList] using hp))
  | plusMore _ _ ih1 ih2 =>
    exact .plusMore (ih1 fun p hp => hcells p (by simpa [Path.propList] using hp)) (ih2 hcells)

theorem Reach.frame_iff {g g' : Graph S} {path : Path S.Property} {v : Value NodeId} {c : Cell}
    (hcells : ∀ p ∈ path.propList, ∀ e, g.cells e p = g'.cells e p) :
    g.Reach path v c ↔ g'.Reach path v c :=
  ⟨fun h => h.frame hcells, fun h => h.frame fun p hp e => (hcells p hp e).symm⟩

theorem When_frame {g g' : Graph S} {iri iri' : NodeId → IRI} (cond : Condition S.Class S.Property)
    (hcells : ∀ p ∈ cond.propList, ∀ e, g.cells e p = g'.cells e p)
    (htypes : ∀ c ∈ cond.classList, ∀ n, g.hasType n c = g'.hasType n c)
    (hi : cond.readsIris = true → iri = iri') (e : NodeId) :
    g.When iri cond e ↔ g'.When iri' cond e := by
  induction cond generalizing e with
  | always => exact Iff.rfl
  | is c => simp only [When, htypes c (by simp [Condition.classList]) e]
  | some path t =>
    simp only [When]
    constructor
    · rintro ⟨x, hx, ht⟩
      refine ⟨x, (Reach.frame_iff hcells).mp hx, ?_⟩
      rw [← ValueTest.test_frame _ _ iri iri' t htypes hi]
      exact ht
    · rintro ⟨x, hx, ht⟩
      refine ⟨x, (Reach.frame_iff hcells).mpr hx, ?_⟩
      rw [ValueTest.test_frame _ _ iri iri' t htypes hi]
      exact ht
  | not c ih => simp only [When, ih hcells htypes hi]
  | and a b iha ihb =>
    simp only [When]
    rw [iha (fun p hp => hcells p (by simp [Condition.propList, hp]))
        (fun c hc => htypes c (by simp [Condition.classList, hc]))
        (fun hr => hi (by simp [Condition.readsIris, hr])),
      ihb (fun p hp => hcells p (by simp [Condition.propList, hp]))
        (fun c hc => htypes c (by simp [Condition.classList, hc]))
        (fun hr => hi (by simp [Condition.readsIris, hr]))]
  | or a b iha ihb =>
    simp only [When]
    rw [iha (fun p hp => hcells p (by simp [Condition.propList, hp]))
        (fun c hc => htypes c (by simp [Condition.classList, hc]))
        (fun hr => hi (by simp [Condition.readsIris, hr])),
      ihb (fun p hp => hcells p (by simp [Condition.propList, hp]))
        (fun c hc => htypes c (by simp [Condition.classList, hc]))
        (fun hr => hi (by simp [Condition.readsIris, hr]))]

theorem Targets_frame {g g' : Graph S} (t : Target S.Class S.Property)
    (hcells : ∀ p ∈ t.propList, ∀ e, g.cells e p = g'.cells e p)
    (htypes : ∀ c ∈ t.classList, ∀ n, g.hasType n c = g'.hasType n c) (e : NodeId) :
    g.Targets t e ↔ g'.Targets t e := by
  cases t with
  | classes cs =>
    simp only [Targets]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, (htypes c hc e) ▸ h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, (htypes c hc e).symm ▸ h⟩
  | subjectsOf p => simp only [Targets, hcells p (by simp [Target.propList]) e]

theorem Holds_frame {g g' : Graph S} {iri iri' : NodeId → IRI} {r : Rule S.Class S.Property}
    (ha : Agree g g' iri iri' r.reads) (e : NodeId) :
    g.Holds iri r e ↔ g'.Holds iri' r e := by
  have hwhen := When_frame (iri := iri) (iri' := iri') r.when
    (fun p hp => ha.cells p (by simp [Rule.reads, hp]))
    (fun c hc => ha.types c (by simp [Rule.reads, hc]))
    (fun hr => ha.iris (by simp [Rule.reads, hr])) e
  have hreach : g.Reach r.path (.node e) = g'.Reach r.path (.node e) :=
    funext fun _ => propext (Reach.frame_iff fun p hp => ha.cells p (by simp [Rule.reads, hp]))
  have hvt : ∀ u ∈ r.test.valueTests,
      (fun t x => t.test g.hasType iri x) u = (fun t x => t.test g'.hasType iri' x) u := by
    intro u hu
    funext x
    exact ValueTest.test_frame _ _ iri iri' u
      (fun c hc => ha.types c (by simp only [Rule.reads, List.mem_append, List.mem_flatMap]; grind))
      (fun hr => ha.iris (by simp only [Rule.reads, Bool.or_eq_true, List.any_eq_true]; grind)) x
  simp only [Holds, hwhen, hreach, Test.Holds_frame _ _ r.test _ hvt]

theorem Satisfies_frame {g g' : Graph S} {iri iri' : NodeId → IRI} {r : Rule S.Class S.Property}
    (ha : Agree g g' iri iri' r.reads) : g.Satisfies iri r ↔ g'.Satisfies iri' r := by
  have ht := Targets_frame (g := g) (g' := g') r.target
    (fun p hp => ha.cells p (by simp [Rule.reads, hp]))
    (fun c hc => ha.types c (by simp [Rule.reads, hc]))
  simp only [Satisfies, ht, Holds_frame ha]

theorem agree_of_not_touches (g g' : Graph S) (iri iri' : NodeId → IRI) (names : Bool)
    (hnames : names = false → iri = iri') (rd : Reads S)
    (h : rd.touches (g.changes g' names) = false) : Agree g g' iri iri' rd := by
  simp only [Reads.touches, changes, Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_false_iff,
    List.contains_iff_mem, List.mem_filter, not_and, Bool.not_eq_true] at h
  obtain ⟨⟨hp, hc⟩, hi⟩ := h
  refine ⟨fun p hmem e => ?_, fun c hmem n => ?_, fun hr => ?_⟩
  · have := hp p hmem (S.properties_complete p)
    simp only [bne_eq_false_iff_eq] at this
    exact cells_congr this e
  · apply hasType_congr
    intro k hk
    have := hc c hmem k
    by_cases hrow : g.classRows k = g'.classRows k
    · exact hrow
    · exact absurd hk (by simpa [S.classes_complete k, hrow] using this)
  · rcases hi with hi | hi
    · simp [hr] at hi
    · exact hnames hi

end Graph

variable {O : Ontology}

theorem contextCheck_rules {c : Context O.Aspect} (g g' : Graph (O.schemaOf c))
    (iri iri' : NodeId → IRI) (names : Bool) (hnames : names = false → iri = iri')
    (hs : ∀ r ∈ (O.schemaOf c).allRules, g.Satisfies iri r)
    (hf : (contextCheck c g g' iri iri' names).2 = []) :
    ∀ r ∈ (O.schemaOf c).allRules, g'.Satisfies iri' r := by
  intro r hr e ht
  by_cases hsel : r.reads.touches (g.changes g' names) = true
  · apply Classical.byContradiction
    intro hn
    obtain ⟨detail, hj⟩ := Option.ne_none_iff_exists'.mp
      fun h => hn ((Check.judge_eq_none g' iri' r e).mp h ht)
    have hold : Check.judge (Check.Index.build g) iri r e = none :=
      (Check.judge_eq_none g iri r e).mpr fun ht' => hs r hr e ht'
    have hm : Finding.rule c r e detail ∈ (contextCheck c g g' iri iri' names).2 := by
      simp only [contextCheck, List.mem_flatMap, List.mem_filterMap, List.mem_filter]
      exact ⟨e, Check.Index.mem_subjects g' r.target e ht, r, ⟨hr, hsel⟩, by simp [hj, hold]⟩
    rw [hf] at hm
    cases hm
  · have ha := Graph.agree_of_not_touches g g' iri iri' names hnames r.reads
      (by simpa using hsel)
    exact (Graph.Satisfies_frame ha).mp (hs r hr) e ht

theorem newVoidFindings_sound (d d' : Dataset O) (c : Context O.Aspect) (hs : d.VoidsAlone)
    (hf : newVoidFindings d d' c = []) (e : NodeId) (p : (O.schemaOf c).Property) (v : NodeId)
    (x : Value NodeId) (hl : d'.live e = true) (hv : Slot.void v ∈ (d'.graphs.get c).cells e p) :
    Slot.filled x ∉ (d'.graphs.get c).cells e p := by
  intro hx
  have hm : (e, p) ∈ (Check.Index.build (d'.graphs.get c)).mixedSlots d'.live :=
    (Check.Index.mem_mixedSlots _ _ e p).mpr ⟨hl, ⟨v, hv⟩, ⟨x, hx⟩⟩
  by_cases hold : (e, p) ∈ (Check.Index.build (d.graphs.get c)).mixedSlots d.live
  · obtain ⟨hl0, ⟨v0, hv0⟩, ⟨x0, hx0⟩⟩ := (Check.Index.mem_mixedSlots _ _ e p).mp hold
    exact hs c e p v0 x0 hl0 hv0 hx0
  · have hn : voidFinding c (Check.Index.build (d'.graphs.get c)) (e, p) ∈
        newVoidFindings d d' c := by
      simp only [newVoidFindings, List.mem_map, List.mem_filter]
      exact ⟨(e, p), ⟨hm, by simpa using hold⟩, rfl⟩
    rw [hf] at hn
    cases hn

theorem Graphs.Binds_frame {gs gs' : Graphs O} {iri iri' : NodeId → IRI} {b : Bind O}
    (hbase : Graph.Agree gs.base gs'.base iri iri' b.baseReads)
    (hleft : Graph.Agree (gs.aspects b.left) (gs'.aspects b.left) iri iri'
      (Reads.ofClass b.leftClass))
    (hright : Graph.Agree (gs.aspects b.right) (gs'.aspects b.right) iri iri'
      (Reads.ofClass b.rightClass))
    (e : NodeId) : gs.Binds iri b e ↔ gs'.Binds iri' b e := by
  have htypes : ∀ c, gs.base.hasType e c = gs'.base.hasType e c :=
    fun c => hbase.types c (O.base.classes_complete c) e
  have hwhen := Graph.When_frame (iri := iri) (iri' := iri') b.when (fun p hp => hbase.cells p hp)
    (fun c _ => hbase.types c (O.base.classes_complete c)) (fun hr => hbase.iris hr) e
  have hl := hleft.types b.leftClass (List.mem_singleton_self _) e
  have hr := hright.types b.rightClass (List.mem_singleton_self _) e
  simp only [Graphs.Binds, Graphs.Active, htypes, hwhen, hl, hr]

theorem Binding.agree_of_not_touched (gs gs' : Graphs O) (iri iri' : NodeId → IRI)
    (names : Bool) (hnames : names = false → iri = iri') (b : Bind O)
    (h : b.touched (gs.base.changes gs'.base names) gs gs' names = false) :
    Graph.Agree gs.base gs'.base iri iri' b.baseReads ∧
      Graph.Agree (gs.aspects b.left) (gs'.aspects b.left) iri iri' (Reads.ofClass b.leftClass) ∧
      Graph.Agree (gs.aspects b.right) (gs'.aspects b.right) iri iri'
        (Reads.ofClass b.rightClass) := by
  simp only [Binding.touched, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hb, hl⟩, hr⟩ := h
  exact ⟨Graph.agree_of_not_touches _ _ _ _ _ hnames _ hb,
    Graph.agree_of_not_touches _ _ _ _ _ hnames _ hl,
    Graph.agree_of_not_touches _ _ _ _ _ hnames _ hr⟩

theorem bindingCheck_sound (gs gs' : Graphs O) (iri iri' : NodeId → IRI) (names : Bool)
    (hnames : names = false → iri = iri') (hs : ∀ b ∈ O.bindings, ∀ e, gs.Binds iri b e)
    (hf : (bindingCheck gs gs' iri iri' names).2 = []) :
    ∀ b ∈ O.bindings, ∀ e, gs'.Binds iri' b e := by
  intro b hb e
  by_cases hsel : b.touched (gs.base.changes gs'.base names) gs gs' names = true
  · apply Classical.byContradiction
    intro hn
    have hm := (Check.mem_bindingFailures gs' iri' b e _).mpr ⟨hn, rfl⟩
    have hold : e ∉ (Check.bindingFailures (Check.Index.build gs.base) gs iri b).map (·.1) :=
      (Check.not_mem_bindingFailures gs iri b e).mpr (hs b hb e)
    have hpicked :
        b ∈ O.bindings.filter (·.touched (gs.base.changes gs'.base names) gs gs' names) :=
      List.mem_filter.mpr ⟨hb, hsel⟩
    have hne : (O.bindings.filter
        (·.touched (gs.base.changes gs'.base names) gs gs' names)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hpicked)
    have hfound : Finding.binding b e ((gs'.aspects b.left).hasType e b.leftClass) ∈
        (bindingCheck gs gs' iri iri' names).2 := by
      simp only [bindingCheck, hne, Bool.false_eq_true, ite_false, List.mem_flatMap,
        List.mem_filterMap]
      refine ⟨b, hpicked, _, hm, ?_⟩
      have hc : (Std.HashSet.ofList ((Check.bindingFailures (Check.Index.build gs.base) gs iri
          b).map (·.1))).contains e = false := by
        rw [Std.HashSet.contains_ofList]
        simpa using hold
      simp [hc]
    rw [hf] at hfound
    cases hfound
  · obtain ⟨hbase, hleft, hright⟩ :=
      Binding.agree_of_not_touched gs gs' iri iri' names hnames b (by simpa using hsel)
    exact (Graphs.Binds_frame hbase hleft hright e).mp (hs b hb e)

theorem iri_eq_of_names {d d' : Dataset O} (h : (d.names != d'.names) = false) :
    d.iri = d'.iri := by
  have hn : d.names = d'.names := by simpa using h
  funext n
  simp [Dataset.iri, hn]

theorem localCheck_preserves_rules_voids_events (d d' : Dataset O)
    (hs : d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold) (hf : (localCheck d d').findings = []) :
    d'.RulesHold ∧ d'.VoidsAlone ∧ d'.EventsHold := by
  simp only [localCheck, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_map,
    forall_exists_index, and_imp, List.map_eq_nil_iff] at hf
  obtain ⟨⟨⟨hparts, hvoids⟩, hevents⟩, -⟩ := hf
  have hpart : ∀ c, (contextCheck c (d.view.get c) (d'.view.get c) d.iri d'.iri
      (d.names != d'.names)).2 = [] := fun c => hparts _ c (Ontology.mem_contexts O c) rfl
  have hold : d.eventFindings = [] := (d.eventFindings_eq_nil_iff).mpr hs.2.2
  refine ⟨fun c => ?_, fun c => ?_, ?_⟩
  · exact contextCheck_rules _ _ _ _ _ iri_eq_of_names (hs.1 c) (hpart c)
  · exact newVoidFindings_sound d d' c hs.2.1 (hvoids c (Ontology.mem_contexts O c))
  · apply (d'.eventFindings_eq_nil_iff).mp
    have hnone : ∀ f, f ∉ d'.eventFindings := by simpa [hold] using hevents
    exact List.eq_nil_iff_forall_not_mem.mpr hnone

-- ANCHOR: local-check
theorem localCheck_sound (d d' : Dataset O) (hs : d.Satisfies)
    (hf : (localCheck d d').findings = []) : d'.Satisfies := by
  have hkept := localCheck_preserves_rules_voids_events d d' ⟨hs.rules, hs.voids, hs.events⟩ hf
  simp only [localCheck, List.append_eq_nil_iff] at hf
  exact ⟨hkept.1, hkept.2.1, hkept.2.2,
    bindingCheck_sound _ _ _ _ _ iri_eq_of_names hs.bindings hf.2⟩

theorem apply_preserves (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : d.Satisfies) (h : d.apply step = .accepted d' r lc) :
    d'.Satisfies :=
  localCheck_sound d d' hs (apply_accepted d step d' r lc h).2
-- ANCHOR_END: local-check

theorem localCheck_rules_sound (d d' : Dataset O) (hr : d.RulesHold) (hb : d.BindingsHold)
    (hf : (localCheck d d').findings = []) : d'.RulesHold ∧ d'.BindingsHold := by
  simp only [localCheck, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_map,
    forall_exists_index, and_imp] at hf
  obtain ⟨⟨⟨hparts, -⟩, -⟩, hbound⟩ := hf
  have hpart : ∀ c, (contextCheck c (d.view.get c) (d'.view.get c) d.iri d'.iri
      (d.names != d'.names)).2 = [] := fun c => hparts _ c (Ontology.mem_contexts O c) rfl
  exact ⟨fun c => contextCheck_rules _ _ _ _ _ iri_eq_of_names (hr c) (hpart c),
    bindingCheck_sound _ _ _ _ _ iri_eq_of_names hb hbound⟩

theorem apply_preserves_rules (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hr : d.RulesHold) (hb : d.BindingsHold)
    (h : d.apply step = .accepted d' r lc) : d'.RulesHold ∧ d'.BindingsHold :=
  localCheck_rules_sound d d' hr hb (apply_accepted d step d' r lc h).2

end Leanonia
