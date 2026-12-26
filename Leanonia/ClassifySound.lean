import Leanonia.Classify
import Leanonia.CheckSound

namespace Leanonia

namespace Graph
variable {S : Schema} (g : Graph S)

theorem Matches.mono {M M' : NodeId → S.Class → Prop} (h : ∀ n c, M n c → M' n c) :
    ∀ (e : ClassExpr S.Class S.Property) (v : Value NodeId), g.Matches M e v → g.Matches M' e v
  | .cls c, .node n, hm => h n c hm
  | .cls _, .lit _, hm => hm
  | .and a b, v, ⟨ha, hb⟩ => ⟨Matches.mono h a v ha, Matches.mono h b v hb⟩
  | .some _ e, _, ⟨x, hx, hm⟩ => ⟨x, hx, Matches.mono h e x hm⟩

theorem Derives.mono {M M' : NodeId → S.Class → Prop} (h : ∀ n c, M n c → M' n c)
    {n : NodeId} {k : S.Class} : g.Derives M n k → g.Derives M' n k
  | .inl hr => .inl hr
  | .inr ⟨hn, d, hd, hk, hm⟩ => .inr ⟨hn, d, hd, hk, Matches.mono g h d.expr _ hm⟩

theorem matches_some_some {M : NodeId → S.Class → Prop} (p q : Path S.Property)
    (e : ClassExpr S.Class S.Property) (v : Value NodeId) :
    g.Matches M (.some p (.some q e)) v ↔ g.Matches M (.some (.seq p q) e) v := by
  constructor
  · rintro ⟨x, hx, y, hy, hm⟩
    exact ⟨y, .seq hx hy, hm⟩
  · rintro ⟨y, hy, hm⟩
    cases hy with
    | seq hx hy => exact ⟨_, hx, y, hy, hm⟩
    | seqEnd _ hn _ => cases hn

theorem Classified.recorded {n : NodeId} {k : S.Class} (h : g.hasType n k = true) :
    g.Classified n k :=
  fun _ hM => hM n k (.inl h)

theorem classified_closed : g.Closed g.Classified :=
  fun n k h M hM => hM n k (Derives.mono g (fun _ _ hc => hc M hM) h)

theorem classified_fixpoint (n : NodeId) (k : S.Class) :
    g.Derives g.Classified n k ↔ g.Classified n k :=
  ⟨classified_closed g n k, fun h => h (g.Derives g.Classified)
    fun _ _ hd => Derives.mono g (classified_closed g) hd⟩

theorem classified_least {M : NodeId → S.Class → Prop} (hM : g.Closed M) {n : NodeId}
    {k : S.Class} (h : g.Classified n k) : M n k :=
  h M hM

theorem entity_of_classified {n : NodeId} {k : S.Class} (h : g.Classified n k) : g.Entity n := by
  have hc : g.Closed fun n k => g.Entity n ∧ g.Classified n k := by
    intro n k hd
    refine ⟨?_, classified_closed g n k (Derives.mono g (fun _ _ h => h.2) hd)⟩
    rcases hd with hr | ⟨hn, -⟩
    · obtain ⟨k', hk', -⟩ := (Graph.hasType_iff g n k).mp hr
      exact .inl ⟨k', hk'⟩
    · exact hn
  exact (h _ hc).1

theorem entity_iff_subject (n : NodeId) : g.Entity n ↔ n ∈ (Check.Index.build g).subjects := by
  constructor
  · rintro (⟨k, hk⟩ | ⟨p, c, hc⟩)
    · exact Check.Index.mem_subjects_of_type hk
    · exact Check.Index.mem_subjects_of_cell hc
  · intro h
    simp only [Check.Index.build, Util.mem_dedup, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨_, k⟩, hk, rfl⟩ | ⟨_, (⟨f, hf, rfl⟩ | ⟨m, hm, rfl⟩), rfl⟩
    · exact .inl ⟨k, hk⟩
    · refine .inr ⟨f.prop, f.slot.map id (S.range f.prop).encode, ?_⟩
      simp only [Graph.cells, List.mem_eraseDups, List.mem_append, List.mem_map, List.mem_filter]
      exact .inl ⟨f, ⟨hf, by simp⟩, rfl⟩
    · refine .inr ⟨m.prop, .filled m.value, ?_⟩
      simp only [Graph.cells, List.mem_eraseDups, List.mem_append, List.mem_map, List.mem_filter]
      exact .inr ⟨m, ⟨hm, by simp⟩, rfl⟩

end Graph

namespace Classification
variable {S : Schema}

theorem isSubclass_iff (c d : S.Class) : S.isSubclass c d = true ↔ d ∈ S.supers c := by
  simp [Schema.isSubclass]

theorem holds_iff (g : Graph S) (r : Classification S) (hidx : r.index = Check.Index.build g) :
    ∀ (e : ClassExpr S.Class S.Property) (v : Value NodeId),
      r.holds e v = true ↔ g.Matches (fun n c => r.has n c = true) e v
  | .cls c, .node n => Iff.rfl
  | .cls c, .lit l => by simp [holds, Graph.Matches]
  | .and a b, v => by
    simp only [holds, Bool.and_eq_true, Graph.Matches, holds_iff g r hidx a v,
      holds_iff g r hidx b v]
  | .some path e, v => by
    simp only [holds, List.any_eq_true, Graph.Matches, hidx, Check.Index.mem_follow]
    constructor
    · rintro ⟨cell, hcell, h⟩
      match cell, hcell, h with
      | .filled x, hcell, h => exact ⟨x, hcell, (holds_iff g r hidx e x).mp h⟩
    · rintro ⟨x, hx, hm⟩
      exact ⟨.filled x, hx, (holds_iff g r hidx e x).mpr hm⟩

theorem inferredAs_extend (r : Classification S) (adds : List (NodeId × List S.Class))
    (n : NodeId) (c : S.Class) :
    (r.extend adds).inferredAs n c = true ↔
      r.inferredAs n c = true ∨ ∃ cs, (n, cs) ∈ adds ∧ c ∈ cs := by
  simp only [extend, inferredAs]
  induction adds generalizing r with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨n', cs'⟩ := a
    rw [List.foldl_cons]
    have := ih { r with inferred := r.inferred.insert n' (r.inferred.getD n' [] ++ cs') }
    simp only at this
    rw [this, Std.HashMap.getD_insert]
    by_cases h : n' = n
    · subst h
      simp only [beq_self_eq_true, ite_true, List.contains_append, Bool.or_eq_true,
        List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro ((h1 | h1) | ⟨cs, h2, h3⟩)
        · exact .inl h1
        · exact .inr ⟨cs', .inl rfl, List.contains_iff_mem.mp h1⟩
        · exact .inr ⟨cs, .inr h2, h3⟩
      · rintro (h1 | ⟨cs, (rfl | h2), h3⟩)
        · exact .inl (.inl h1)
        · exact .inl (.inr (List.contains_iff_mem.mpr h3))
        · exact .inr ⟨cs, h2, h3⟩
    · have hb : (n' == n) = false := by simp [h]
      simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h1 | ⟨cs, h2, h3⟩)
        · exact .inl h1
        · exact .inr ⟨cs, .inr h2, h3⟩
      · rintro (h1 | ⟨cs, (⟨rfl, rfl⟩ | h2), h3⟩)
        · exact .inl h1
        · exact absurd rfl h
        · exact .inr ⟨cs, h2, h3⟩

theorem has_extend (r : Classification S) (adds : List (NodeId × List S.Class))
    (n : NodeId) (c : S.Class) :
    (r.extend adds).has n c = true ↔ r.has n c = true ∨ ∃ cs, (n, cs) ∈ adds ∧ c ∈ cs := by
  simp only [has, Bool.or_eq_true, inferredAs_extend]
  simp only [extend, or_assoc]

theorem mem_fresh (r : Classification S) {n : NodeId} {c : S.Class} (hc : c ∈ r.fresh n) :
    r.has n c = false ∧ ∃ d ∈ S.defs, r.holds d.expr (.node n) = true ∧ c ∈ S.supers d.cls := by
  simp only [fresh, List.mem_eraseDups, List.mem_flatMap] at hc
  obtain ⟨d, hd, hc⟩ := hc
  split at hc
  · rename_i hh
    simp only [Bool.and_eq_true] at hh
    simp only [List.mem_filter, Bool.not_eq_true'] at hc
    exact ⟨hc.2, d, hd, hh.2, hc.1⟩
  · cases hc

theorem mem_gains (r : Classification S) {frontier : List NodeId} {n : NodeId}
    {cs : List S.Class} (h : (n, cs) ∈ r.gains frontier) :
    n ∈ frontier ∧ cs = r.fresh n ∧ ∃ c, c ∈ cs := by
  simp only [gains, List.mem_filterMap] at h
  obtain ⟨n', hn', h⟩ := h
  split at h
  · cases h
  · rename_i hne
    cases h
    exact ⟨hn', rfl, List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using hne)⟩

theorem gains_subjects_eq_nil (r : Classification S) (h : r.gains r.index.subjects = [])
    {n : NodeId} (hn : n ∈ r.index.subjects) {d : Definition S.Class S.Property}
    (hd : d ∈ S.defs) (hh : r.holds d.expr (.node n) = true) {c : S.Class}
    (hc : c ∈ S.supers d.cls) : r.has n c = true := by
  apply Classical.byContradiction
  intro hnot
  simp only [Bool.not_eq_true] at hnot
  have hne : (r.fresh n).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    refine ⟨c, ?_⟩
    simp only [fresh, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨d, hd, ?_⟩
    have hm : c ∈ (S.supers d.cls).filter (!r.has n ·) := by simp [hc, hnot]
    have hne' : ((S.supers d.cls).filter (!r.has n ·)).isEmpty = false :=
      List.isEmpty_eq_false_iff_exists_mem.mpr ⟨c, hm⟩
    simp only [hne', Bool.not_false, hh, Bool.and_self, ite_true]
    exact hm
  have hmem : (n, r.fresh n) ∈ r.gains r.index.subjects := by
    simp only [gains, List.mem_filterMap]
    exact ⟨n, hn, by simp only [hne, Bool.false_eq_true, ite_false]⟩
  rw [h] at hmem
  cases hmem

theorem length_filter_mono {α : Type} (l : List α) (p q : α → Bool)
    (hqp : ∀ x ∈ l, q x = true → p x = true) : (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have ih := ih fun x hx => hqp x (List.mem_cons_of_mem _ hx)
    by_cases hq : q y = true
    · have hp := hqp y List.mem_cons_self hq
      simp [hq, hp, ih]
    · by_cases hp : p y = true
      · simp [hq, hp]; omega
      · simp [hq, hp, ih]

theorem length_filter_lt {α : Type} (l : List α) (p q : α → Bool)
    (hqp : ∀ x ∈ l, q x = true → p x = true) {x : α} (hx : x ∈ l) (hp : p x = true)
    (hq : q x = false) : (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    have hqp' : ∀ x ∈ l, q x = true → p x = true := fun x hx => hqp x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hx with rfl | hx
    · have := length_filter_mono l p q hqp'
      simp [hq, hp]; omega
    · have := ih hqp' hx
      by_cases hqy : q y = true
      · have hpy := hqp y List.mem_cons_self hqy
        simp [hqy, hpy, this]
      · by_cases hpy : p y = true
        · simp [hqy, hpy]; omega
        · simp [hqy, hpy, this]

def pairs (r : Classification S) : List (NodeId × S.Class) :=
  r.index.subjects.flatMap fun n => S.classes.map (n, ·)

def missing (r : Classification S) : Nat :=
  (r.pairs.filter fun (n, c) => !r.has n c).length

theorem length_pairs (r : Classification S) :
    r.pairs.length = r.index.subjects.length * S.classes.length := by
  simp only [pairs]
  generalize r.index.subjects = l
  induction l with
  | nil => simp
  | cons n l ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem missing_extend_lt (r : Classification S) {frontier : List NodeId}
    (hf : ∀ n ∈ frontier, n ∈ r.index.subjects) (h : r.gains frontier ≠ []) :
    (r.extend (r.gains frontier)).missing < r.missing := by
  obtain ⟨⟨n, cs⟩, hmem⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hn, rfl, c, hc⟩ := mem_gains r hmem
  obtain ⟨hhas, -⟩ := mem_fresh r hc
  have hpairs : (r.extend (r.gains frontier)).pairs = r.pairs := rfl
  simp only [missing, hpairs]
  apply length_filter_lt r.pairs _ _ _ (x := (n, c))
  · simp only [pairs, List.mem_flatMap, List.mem_map]
    exact ⟨n, hf n hn, c, S.classes_complete c, rfl⟩
  · simp [hhas]
  · simp only [Bool.not_eq_eq_eq_not]
    exact (has_extend r _ n c).mpr (.inr ⟨_, hmem, hc⟩) ▸ rfl
  · rintro ⟨n', c'⟩ - h'
    simp only [Bool.not_eq_true'] at h' ⊢
    cases hr : r.has n' c'
    · rfl
    · have := (has_extend r (r.gains frontier) n' c').mpr (.inl hr)
      rw [this] at h'
      cases h'

theorem extend_sound (g : Graph S) (r : Classification S) (hidx : r.index = Check.Index.build g)
    {frontier : List NodeId} (hf : ∀ n ∈ frontier, n ∈ r.index.subjects)
    (hs : ∀ n c, r.inferredAs n c = true → g.Classified n c) :
    ∀ n c, (r.extend (r.gains frontier)).inferredAs n c = true → g.Classified n c := by
  have hhas : ∀ n c, r.has n c = true → g.Classified n c := by
    intro n c h
    simp only [has, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hidx, Check.Index.hasType_build] at h
      exact Graph.Classified.recorded g h
    · exact hs n c h
  intro n c h
  rcases (inferredAs_extend r _ n c).mp h with h | ⟨cs, hmem, hc⟩
  · exact hs n c h
  · obtain ⟨hn, rfl, -⟩ := mem_gains r hmem
    obtain ⟨-, d, hd, hh, hsup⟩ := mem_fresh r hc
    have hent : g.Entity n := by
      have hn := hf n hn
      rw [hidx] at hn
      exact (g.entity_iff_subject n).mpr hn
    intro M hM
    exact hM n c (.inr ⟨hent, d, hd, (isSubclass_iff d.cls c).mpr hsup,
      Graph.Matches.mono g (fun n' c' h' => hhas n' c' h' M hM) d.expr _
        ((holds_iff g r hidx d.expr (.node n)).mp hh)⟩)

theorem mem_readers (r : Classification S)
    (hent : ∀ m, r.entities.contains m = true → m ∈ r.index.subjects)
    {adds : List (NodeId × List S.Class)} (hadds : ∀ p ∈ adds, p.1 ∈ r.index.subjects) :
    ∀ m ∈ Util.dedup (adds.flatMap (r.readers ·.1)), m ∈ r.index.subjects := by
  intro m hm
  simp only [Util.mem_dedup, List.mem_flatMap, readers, List.mem_cons] at hm
  obtain ⟨p, hp, rfl | hm⟩ := hm
  · exact hadds p hp
  · simp only [List.mem_filterMap] at hm
    obtain ⟨-, -, -, -, cell, -, hcell⟩ := hm
    match cell, hcell with
    | .filled (.node m'), hcell =>
      simp only at hcell
      split at hcell
      · rename_i hc
        cases hcell
        exact hent _ hc
      · cases hcell

structure Invariant (g : Graph S) (r : Classification S) (frontier : List NodeId) : Prop where
  index : r.index = Check.Index.build g
  entities : ∀ m, r.entities.contains m = true → m ∈ r.index.subjects
  frontier : ∀ n ∈ frontier, n ∈ r.index.subjects
  sound : ∀ n c, r.inferredAs n c = true → g.Classified n c

theorem Invariant.step {g : Graph S} {r : Classification S} {frontier : List NodeId}
    (h : Invariant g r frontier) :
    Invariant g (r.extend (r.gains frontier))
      (Util.dedup ((r.gains frontier).flatMap (r.readers ·.1))) :=
  { index := h.index
    entities := h.entities
    frontier := mem_readers r h.entities fun p hp => by
      obtain ⟨n, cs⟩ := p
      exact h.frontier n (mem_gains r hp).1
    sound := extend_sound g r h.index h.frontier h.sound }

theorem saturate_spec (g : Graph S) (fuel : Nat) (full : Bool) (frontier : List NodeId)
    (r : Classification S) (h : Invariant g r frontier)
    (hfull : full = true → frontier = r.index.subjects)
    (hfuel : 2 * r.missing + (if full then 0 else 1) < fuel) :
    (saturate fuel full frontier r).index = r.index ∧
      (∀ n c, (saturate fuel full frontier r).inferredAs n c = true → g.Classified n c) ∧
      (saturate fuel full frontier r).gains r.index.subjects = [] := by
  induction fuel generalizing full frontier r with
  | zero => omega
  | succ k ih =>
    simp only [saturate]
    split
    · rename_i he
      have he := List.isEmpty_iff.mp he
      split
      · rename_i hf
        exact ⟨rfl, h.sound, hfull hf ▸ he⟩
      · rename_i hf
        simp only [hf, Bool.false_eq_true, ite_false] at hfuel
        exact ih true r.index.subjects r ⟨h.index, h.entities, fun _ hn => hn, h.sound⟩
          (fun _ => rfl) (by simp only [ite_true]; omega)
    · rename_i he
      have hne : r.gains frontier ≠ [] := fun h' => by simp [h'] at he
      have hlt := missing_extend_lt r h.frontier hne
      exact ih false _ _ h.step (fun h' => by cases h') (by
        simp only [Bool.false_eq_true, ite_false]
        split at hfuel <;> omega)

end Classification

theorem Graph.classify_spec {S : Schema} (g : Graph S) :
    g.classify.index = Check.Index.build g ∧
      (∀ n c, g.classify.inferredAs n c = true → g.Classified n c) ∧
      g.classify.gains g.classify.index.subjects = [] := by
  let r0 : Classification S :=
    { index := Check.Index.build g
      entities := Std.HashSet.ofList (Check.Index.build g).subjects }
  have hinv : Classification.Invariant g r0 r0.index.subjects :=
    { index := rfl
      entities := fun m hm => by
        simp only [r0, Std.HashSet.contains_ofList] at hm
        exact List.contains_iff_mem.mp hm
      frontier := fun _ hn => hn
      sound := fun _ _ h => by simp [Classification.inferredAs, r0] at h }
  have hfuel : 2 * r0.missing + (if true = true then 0 else 1) <
      2 * ((Check.Index.build g).subjects.length * S.classes.length) + 1 := by
    have hle := List.length_filter_le (fun (p : NodeId × S.Class) => !r0.has p.1 p.2) r0.pairs
    rw [Classification.length_pairs] at hle
    simp only [Classification.missing, ite_true]
    dsimp only [r0] at hle ⊢
    omega
  obtain ⟨hidx, hsound, hquiet⟩ :=
    Classification.saturate_spec g _ true _ r0 hinv (fun _ => rfl) hfuel
  have hgoal : g.classify = Classification.saturate
      (2 * ((Check.Index.build g).subjects.length * S.classes.length) + 1) true
      r0.index.subjects r0 := rfl
  rw [hgoal]
  refine ⟨hidx, hsound, ?_⟩
  rw [hidx]
  exact hquiet

theorem Graph.classify_has_iff {S : Schema} (g : Graph S) (n : NodeId) (c : S.Class) :
    g.classify.has n c = true ↔ g.Classified n c := by
  obtain ⟨hidx, hsound, hquiet⟩ := g.classify_spec
  generalize g.classify = R at hidx hsound hquiet ⊢
  constructor
  · intro h
    simp only [Classification.has, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hidx, Check.Index.hasType_build] at h
      exact Graph.Classified.recorded g h
    · exact hsound n c h
  · intro h
    apply h
    intro n c hd
    rcases hd with hr | ⟨hn, d, hd, hc, hm⟩
    · simp only [Classification.has, hidx, Check.Index.hasType_build, hr, Bool.true_or]
    · have hn' : n ∈ R.index.subjects := by
        rw [hidx]
        exact (g.entity_iff_subject n).mp hn
      exact Classification.gains_subjects_eq_nil R hquiet hn' hd
        ((Classification.holds_iff g R hidx d.expr (.node n)).mpr hm)
        ((Classification.isSubclass_iff d.cls c).mp hc)

theorem Graph.mem_instances {S : Schema} (g : Graph S) (n : NodeId) (k : S.Class) :
    n ∈ g.classify.instances k ↔ g.Classified n k := by
  simp only [Classification.instances, List.mem_filter, g.classify_spec.1]
  constructor
  · rintro ⟨-, h⟩
    exact (g.classify_has_iff n k).mp h
  · intro h
    exact ⟨(g.entity_iff_subject n).mp (g.entity_of_classified h), (g.classify_has_iff n k).mpr h⟩

theorem mem_classify {O : Ontology} (d : Dataset O) (c : Context O.Aspect) (n : NodeId)
    (k : (O.schemaOf c).Class) :
    (∃ definitions,
        ({ context := c, entity := n, cls := k, recorded := (d.view.get c).hasType n k,
           definitions } : Membership O) ∈ (classify d).memberships) ↔
      k ∈ (O.schemaOf c).defined ∧ (d.view.get c).Classified n k := by
  simp only [classify, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨defs, _, ⟨c', -, rfl⟩, hm⟩
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨k', hk', n', hn', heq⟩ := hm
    simp only [Membership.mk.injEq] at heq
    obtain ⟨rfl, rfl, hkk, -⟩ := heq
    cases hkk
    exact ⟨hk', ((d.view.get c').mem_instances n' k').mp hn'⟩
  · rintro ⟨hk, h⟩
    refine ⟨((d.view.get c).classify).justifying n k, _, ⟨c, Ontology.mem_contexts O c, rfl⟩, ?_⟩
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨k, hk, n, ((d.view.get c).mem_instances n k).mpr h, ?_⟩
    rw [(d.view.get c).classify_spec.1, Check.Index.hasType_build]

end Leanonia
