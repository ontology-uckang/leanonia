import Leanonia.Query
import Leanonia.ClassifySound

namespace Leanonia

def Query.Extends (σ τ : Query.Assignment) : Prop := ∀ x v, σ x = some v → τ x = some v

theorem Query.Extends.refl (σ : Query.Assignment) : Query.Extends σ σ := fun _ _ h => h

theorem Query.Extends.trans {σ τ ρ : Query.Assignment} (h1 : Query.Extends σ τ)
    (h2 : Query.Extends τ ρ) : Query.Extends σ ρ :=
  fun x v h => h2 x v (h1 x v h)

theorem Query.Solution.assignment_cons (x : String) (v : Value NodeId) (β : Query.Solution)
    (y : String) :
    Query.Solution.assignment ((x, v) :: β) y = if y = x then some v else β.assignment y := by
  simp only [Query.Solution.assignment, List.lookup]
  by_cases h : y = x
  · simp [h]
  · have hne : (y == x) = false := by simpa using h
    simp [h, hne]

theorem Query.Term.value?_mono {find : IRI → Option NodeId} {σ τ : Query.Assignment}
    (h : Query.Extends σ τ) {t : Query.Term} {v : Value NodeId}
    (ht : t.value? find σ = some v) : t.value? find τ = some v := by
  cases t with
  | var x => exact h x v ht
  | node i => exact ht
  | lit l => exact ht

theorem Query.Term.bound_of_value? {find : IRI → Option NodeId} {σ : Query.Assignment}
    {t : Query.Term} {v : Value NodeId} (ht : t.value? find σ = some v) :
    ∀ x ∈ t.vars, (σ x).isSome := by
  cases t with
  | var x =>
    intro y hy
    simp only [Query.Term.vars, List.mem_singleton] at hy
    subst hy
    simp [Query.Term.value?] at ht
    simp [ht]
  | node i => simp [Query.Term.vars]
  | lit l => simp [Query.Term.vars]

theorem Graph.Sat.mono {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {σ τ : Query.Assignment} (h : Query.Extends σ τ) {a : Query.Atom S}
    (ha : g.Sat find σ a) : g.Sat find τ a := by
  cases a with
  | path s p o =>
    obtain ⟨v, w, hs, ho, hv, hr⟩ := ha
    exact ⟨v, w, Query.Term.value?_mono h hs, Query.Term.value?_mono h ho, hv, hr⟩
  | isA t c =>
    obtain ⟨n, ht, hc⟩ := ha
    exact ⟨n, Query.Term.value?_mono h ht, hc⟩

theorem Query.Term.bind_sound {find : IRI → Option NodeId} {β β' : Query.Solution}
    {t : Query.Term} {v : Value NodeId} (h : t.bind find β v = some β') :
    Query.Extends β.assignment β'.assignment ∧ t.value? find β'.assignment = some v := by
  unfold Query.Term.bind at h
  split at h
  · rename_i u hu
    split at h
    · rename_i huv
      cases h
      subst huv
      exact ⟨Query.Extends.refl _, hu⟩
    · cases h
  · rename_i hnone
    split at h
    · rename_i x
      cases h
      refine ⟨fun y w hy => ?_, ?_⟩
      · rw [Query.Solution.assignment_cons]
        by_cases hyx : y = x
        · subst hyx
          simp only [Query.Term.value?] at hnone
          rw [hnone] at hy
          cases hy
        · simp [hyx, hy]
      · simp [Query.Term.value?, Query.Solution.assignment_cons]
    · cases h

theorem Query.Term.bind_complete {find : IRI → Option NodeId} {β : Query.Solution}
    {σ : Query.Assignment} {t : Query.Term} {v : Value NodeId}
    (hβ : Query.Extends β.assignment σ) (ht : t.value? find σ = some v) :
    ∃ β', t.bind find β v = some β' ∧ Query.Extends β'.assignment σ := by
  unfold Query.Term.bind
  cases hb : t.value? find β.assignment with
  | some u =>
    have hu := Query.Term.value?_mono hβ hb
    rw [ht] at hu
    cases hu
    exact ⟨β, by simp, hβ⟩
  | none =>
    cases t with
    | var x =>
      refine ⟨(x, v) :: β, rfl, fun y w hy => ?_⟩
      rw [Query.Solution.assignment_cons] at hy
      by_cases hyx : y = x
      · subst hyx
        simp only [ite_true, Option.some.injEq] at hy
        subst hy
        exact ht
      · simp only [hyx, ite_false] at hy
        exact hβ y w hy
    | node i =>
      simp only [Query.Term.value?] at hb ht
      rw [hb] at ht
      cases ht
    | lit l => simp [Query.Term.value?] at hb

theorem Graph.Reach.plus_snoc {S : Schema} {g : Graph S} {a : Path S.Property}
    {w u : Value NodeId} {c : Cell} (h1 : g.Reach (.plus a) w (.filled u))
    (h2 : g.Reach a u c) : g.Reach (.plus a) w c := by
  generalize hp : Path.plus a = q at h1
  generalize hc : (Slot.filled u : Cell) = c1 at h1
  induction h1 with
  | plusOne h =>
    cases hp
    subst hc
    exact .plusMore h (.plusOne h2)
  | plusMore h h' _ ih =>
    cases hp
    exact .plusMore h (ih rfl hc)
  | _ => cases hp

theorem Graph.Reach.reverse {S : Schema} {g : Graph S} {p : Path S.Property}
    {v w : Value NodeId} (h : g.Reach p v (.filled w)) : g.Reach p.reverse w (.filled v) := by
  generalize hc : (Slot.filled w : Cell) = c at h
  induction h generalizing w with
  | prop hc' =>
    subst hc
    exact .inv hc'
  | inv hc' =>
    cases hc
    exact .prop hc'
  | seq _ _ ih1 ih2 => exact .seq (ih2 hc) (ih1 rfl)
  | seqEnd _ hn _ =>
    subst hc
    cases hn
  | altLeft _ ih => exact .altLeft (ih hc)
  | altRight _ ih => exact .altRight (ih hc)
  | plusOne _ ih => exact .plusOne (ih hc)
  | plusMore _ _ ih1 ih2 => exact Graph.Reach.plus_snoc (ih2 hc) (ih1 rfl)
  | starZero =>
    cases hc
    exact .starZero
  | starMore _ ih => exact .starMore (ih hc)

theorem Path.reverse_reverse {P : Type} (p : Path P) : p.reverse.reverse = p := by
  induction p with
  | prop _ => rfl
  | inv _ => rfl
  | seq a b iha ihb => simp [Path.reverse, iha, ihb]
  | alternative a b iha ihb => simp [Path.reverse, iha, ihb]
  | plus a ih => simp [Path.reverse, ih]
  | zeroOrMore a ih => simp [Path.reverse, ih]

theorem Graph.reach_reverse_iff {S : Schema} {g : Graph S} {p : Path S.Property}
    {v w : Value NodeId} : g.Reach p.reverse w (.filled v) ↔ g.Reach p v (.filled w) := by
  constructor
  · intro h
    have := Graph.Reach.reverse h
    rwa [Path.reverse_reverse] at this
  · exact Graph.Reach.reverse

theorem Graph.Reach.occurs {S : Schema} {g : Graph S} {p : Path S.Property} {v : Value NodeId}
    {c : Cell} (h : g.Reach p v c) : c = .filled v ∨ g.Occurs v := by
  induction h with
  | prop hc => exact Or.inr (Or.inl ⟨_, rfl, Or.inr ⟨_, _, hc⟩⟩)
  | inv hc => exact Or.inr (Or.inr ⟨_, _, hc⟩)
  | seq _ _ ih1 ih2 | plusMore _ _ ih1 ih2 =>
    rcases ih1 with h | h
    · injection h with h
      subst h
      exact ih2
    · exact Or.inr h
  | seqEnd _ _ _ ih | altLeft _ ih | altRight _ ih | plusOne _ ih | starMore _ ih => exact ih
  | starZero => exact Or.inl rfl

theorem Graph.Reach.occurs_of_not_nullable {S : Schema} {g : Graph S} {p : Path S.Property}
    {v : Value NodeId} {c : Cell} (h : g.Reach p v c) (hp : p.nullable = false) : g.Occurs v := by
  induction h with
  | prop hc => exact Or.inl ⟨_, rfl, Or.inr ⟨_, _, hc⟩⟩
  | inv hc => exact Or.inr ⟨_, _, hc⟩
  | seq h1 _ ih1 ih2 =>
    simp only [Path.nullable, Bool.and_eq_false_iff] at hp
    rcases hp with hp | hp
    · exact ih1 hp
    · rcases h1.occurs with h | h
      · injection h with h
        subst h
        exact ih2 hp
      · exact h
  | seqEnd h1 hn _ _ =>
    rcases h1.occurs with h | h
    · subst h
      cases hn
    · exact h
  | altLeft _ ih =>
    simp only [Path.nullable, Bool.or_eq_false_iff] at hp
    exact ih hp.1
  | altRight _ ih =>
    simp only [Path.nullable, Bool.or_eq_false_iff] at hp
    exact ih hp.2
  | plusOne _ ih => exact ih hp
  | plusMore _ _ ih1 _ => exact ih1 hp
  | starZero | starMore _ _ => simp [Path.nullable] at hp

theorem Graph.sat_path_iff {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {σ : Query.Assignment} {s o : Query.Term} {p : Path S.Property} (hp : p.nullable = false) :
    g.Sat find σ (.path s p o) ↔
      ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧ g.Reach p v (.filled w) := by
  constructor
  · rintro ⟨v, w, hs, ho, -, hr⟩
    exact ⟨v, w, hs, ho, hr⟩
  · rintro ⟨v, w, hs, ho, hr⟩
    exact ⟨v, w, hs, ho, hr.occurs_of_not_nullable hp, hr⟩

theorem Util.mem_group_iff {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (rows : List α)
    (keys : α → List κ) (k : κ) :
    k ∈ Util.group rows keys ↔ ∃ a, a ∈ (Util.group rows keys).getD k [] := by
  constructor
  · have hfile : ∀ (b : α) (ks : List κ) (m : Std.HashMap κ (List α)),
        k ∈ ks.foldl (fun m k => m.insert k (b :: m.getD k [])) m → k ∈ m ∨ k ∈ ks := by
      intro b ks
      induction ks with
      | nil => exact fun _ h => Or.inl h
      | cons k' ks ih =>
        intro m h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | h
        · rcases Std.HashMap.mem_insert.mp h with h | h
          · exact Or.inr (List.mem_cons.mpr (Or.inl (beq_iff_eq.mp h).symm))
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    have hrows : ∀ (m : Std.HashMap κ (List α)),
        k ∈ rows.foldl (fun m a => (keys a).foldl
          (fun m k => m.insert k (a :: m.getD k [])) m) m → k ∈ m ∨ ∃ a ∈ rows, k ∈ keys a := by
      induction rows with
      | nil => exact fun _ h => Or.inl h
      | cons b rest ih =>
        intro m h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | ⟨a, ha, hk⟩
        · rcases hfile b (keys b) m h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨b, List.mem_cons_self, h⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hk⟩
    intro h
    rcases hrows {} h with h | ⟨a, ha, hk⟩
    · simp at h
    · exact ⟨a, (Util.mem_group rows keys k a).mpr ⟨ha, hk⟩⟩
  · rintro ⟨a, ha⟩
    apply Classical.byContradiction
    intro hk
    rw [Std.HashMap.getD_eq_fallback hk] at ha
    cases ha

theorem Check.Index.mem_holders_iff {S : Schema} (g : Graph S) (v : Value NodeId) :
    v ∈ (Check.Index.build g).holders ↔ ∃ x p, Slot.filled v ∈ g.cells x p := by
  rw [show (Check.Index.build g).holders = Util.group _ _ from rfl, Util.mem_group_iff,
    ← show (Check.Index.build g).holders = Util.group _ _ from rfl]
  constructor
  · rintro ⟨⟨x, p, c⟩, h⟩
    obtain ⟨rfl, hc⟩ := (Check.Index.mem_holders_getD g v x p c).mp h
    exact ⟨x, p, hc⟩
  · rintro ⟨x, p, hc⟩
    exact ⟨_, (Check.Index.mem_holders_getD g v x p _).mpr ⟨rfl, hc⟩⟩

theorem Check.Index.mem_cells_iff {S : Schema} (g : Graph S) (n : NodeId) :
    n ∈ (Check.Index.build g).cells ↔ ∃ p c, c ∈ g.cells n p := by
  rw [show (Check.Index.build g).cells = Util.group _ _ from rfl, Util.mem_group_iff,
    ← show (Check.Index.build g).cells = Util.group _ _ from rfl]
  constructor
  · rintro ⟨⟨x, p, c⟩, h⟩
    obtain ⟨rfl, hc⟩ := (Check.Index.mem_cells_getD g n x p c).mp h
    exact ⟨p, c, hc⟩
  · rintro ⟨p, c, hc⟩
    exact ⟨_, (Check.Index.mem_cells_getD g n n p c).mpr ⟨rfl, hc⟩⟩

theorem Check.Index.mem_classes_iff {S : Schema} (g : Graph S) (n : NodeId) :
    n ∈ (Check.Index.build g).classes ↔ ∃ k, (n, k) ∈ g.types := by
  rw [show (Check.Index.build g).classes = Util.group _ _ from rfl, Util.mem_group_iff]
  simp only [Util.mem_group, List.mem_flatMap, List.mem_map, List.mem_singleton,
    Check.Index.closure_eq_supers]
  constructor
  · rintro ⟨_, ⟨⟨m, c⟩, hc, k, -, rfl⟩, rfl⟩
    exact ⟨c, hc⟩
  · rintro ⟨k, hk⟩
    exact ⟨(n, k), ⟨(n, k), hk, k, Schema.mem_supers_self S k, rfl⟩, rfl⟩

theorem Query.occurs_build {S : Schema} (g : Graph S) (v : Value NodeId) :
    Query.occurs (Check.Index.build g) v = true ↔ g.Occurs v := by
  simp only [Query.occurs, Bool.or_eq_true, Std.HashMap.contains_iff_mem,
    Check.Index.mem_holders_iff, Graph.Occurs, Graph.Entity]
  cases v with
  | node n =>
    simp only [Bool.or_eq_true, Std.HashMap.contains_iff_mem, Check.Index.mem_cells_iff,
      Check.Index.mem_classes_iff, Value.node.injEq, exists_eq_left']
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  | lit l => simp

theorem Query.mem_starts {S : Schema} {g : Graph S} {v : Value NodeId} :
    v ∈ Query.starts (Check.Index.build g) ↔ g.Occurs v := by
  simp only [Query.starts, Util.mem_dedup, List.mem_append, List.mem_map, Std.HashMap.mem_keys,
    Check.Index.mem_holders_iff, Graph.Occurs, ← Graph.entity_iff_subject]
  constructor
  · rintro (⟨n, hn, rfl⟩ | h)
    · exact Or.inl ⟨n, rfl, hn⟩
    · exact Or.inr h
  · rintro (⟨n, rfl, hn⟩ | h)
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr h

theorem Query.mem_ends {S : Schema} (g : Graph S) (p : Path S.Property) (v v' w : Value NodeId) :
    (v', w) ∈ Query.ends (Check.Index.build g) p v ↔ v' = v ∧ g.Reach p v (.filled w) := by
  simp only [Query.ends, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq,
    ← Check.Index.mem_follow]
  constructor
  · rintro ⟨c, hc, x, hx, rfl, rfl⟩
    cases c <;> simp [Slot.filled?] at hx
    subst hx
    exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hw⟩
    exact ⟨.filled w, hw, w, rfl, rfl, rfl⟩

theorem Query.pairs_sound {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {s o : Query.Term} {p : Path S.Property} {v w : Value NodeId}
    (h : (v, w) ∈ Query.pairs (Check.Index.build g) find β s p o) :
    g.Reach p v (.filled w) := by
  unfold Query.pairs at h
  split at h
  · split at h
    · obtain ⟨rfl, hr⟩ := (Query.mem_ends g p _ v w).mp h
      exact hr
    · cases h
  · simp only [List.mem_filter, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨⟨w', v', hm, h1, h2⟩, -⟩ := h
    subst h1 h2
    obtain ⟨rfl, hr⟩ := (Query.mem_ends g p.reverse _ w' v').mp hm
    exact Graph.reach_reverse_iff.mp hr
  · obtain ⟨u, -, hm⟩ := List.mem_flatMap.mp h
    have ⟨hv, hr⟩ := (Query.mem_ends g p u v w).mp hm
    subst hv
    exact hr

theorem Query.pairs_occurs {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {s o : Query.Term} {p : Path S.Property} {v w : Value NodeId}
    (h : (v, w) ∈ Query.pairs (Check.Index.build g) find β s p o) : g.Occurs v := by
  unfold Query.pairs at h
  split at h
  · split at h
    · rename_i hv
      obtain ⟨rfl, -⟩ := (Query.mem_ends g p _ v w).mp h
      exact (Query.occurs_build g _).mp hv
    · cases h
  · exact (Query.occurs_build g v).mp (List.mem_filter.mp h).2
  · obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨rfl, -⟩ := (Query.mem_ends g p u v w).mp hm
    exact Query.mem_starts.mp hu

theorem Query.pairs_complete {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {σ : Query.Assignment} {s o : Query.Term} {p : Path S.Property}
    {v w : Value NodeId} (hβ : Query.Extends β.assignment σ) (hs : s.value? find σ = some v)
    (ho : o.value? find σ = some w) (hv : g.Occurs v) (hr : g.Reach p v (.filled w)) :
    (v, w) ∈ Query.pairs (Check.Index.build g) find β s p o := by
  have hk := (Query.occurs_build g v).mpr hv
  unfold Query.pairs
  split
  · rename_i v' hv'
    have := Query.Term.value?_mono hβ hv'
    rw [hs] at this
    cases this
    rw [ite_eq_left hk]
    exact (Query.mem_ends g p v v w).mpr ⟨rfl, hr⟩
  · rename_i w' _ hw'
    have := Query.Term.value?_mono hβ hw'
    rw [ho] at this
    cases this
    refine List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨(w, v), (Query.mem_ends g p.reverse w w v).mpr ⟨rfl, Graph.reach_reverse_iff.mpr hr⟩,
        rfl⟩, hk⟩
  · exact List.mem_flatMap.mpr
      ⟨v, Query.mem_starts.mpr hv, (Query.mem_ends g p v v w).mpr ⟨rfl, hr⟩⟩

theorem Query.members_sound {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {t : Query.Term} {c : S.Class} {v : Value NodeId}
    (h : v ∈ Query.members (Check.Index.build g) find β t c) :
    ∃ n, v = .node n ∧ g.hasType n c = true := by
  unfold Query.members at h
  have hf := (List.mem_filter.mp h).2
  cases v with
  | node n => exact ⟨n, rfl, by rwa [Check.Index.hasType_build] at hf⟩
  | lit _ => cases hf

theorem Query.members_complete {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {σ : Query.Assignment} {t : Query.Term} {c : S.Class} {n : NodeId}
    (hβ : Query.Extends β.assignment σ) (ht : t.value? find σ = some (.node n))
    (hc : g.hasType n c = true) : .node n ∈ Query.members (Check.Index.build g) find β t c := by
  unfold Query.members
  refine List.mem_filter.mpr ⟨?_, by simpa [Check.Index.hasType_build] using hc⟩
  split
  · rename_i u hu
    have := Query.Term.value?_mono hβ hu
    rw [ht] at this
    cases this
    exact List.mem_singleton_self _
  · obtain ⟨k, hk, -⟩ := (Graph.hasType_iff g n c).mp hc
    exact List.mem_map_of_mem (Check.Index.mem_subjects_of_type hk)

theorem Query.step_sound {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β β' : Query.Solution} {a : Query.Atom S}
    (h : β' ∈ Query.step (Check.Index.build g) find β a) :
    Query.Extends β.assignment β'.assignment ∧ g.Sat find β'.assignment a := by
  cases a with
  | path s p o =>
    obtain ⟨⟨v, w⟩, hvw, hb⟩ := List.mem_filterMap.mp h
    obtain ⟨β1, h1, h2⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨e1, hs⟩ := Query.Term.bind_sound h1
    obtain ⟨e2, ho⟩ := Query.Term.bind_sound h2
    exact ⟨e1.trans e2, v, w, Query.Term.value?_mono e2 hs, ho, Query.pairs_occurs hvw,
      Query.pairs_sound hvw⟩
  | isA t c =>
    obtain ⟨v, hv, hb⟩ := List.mem_filterMap.mp h
    obtain ⟨e, ht⟩ := Query.Term.bind_sound hb
    obtain ⟨n, rfl, hc⟩ := Query.members_sound hv
    exact ⟨e, n, ht, hc⟩

theorem Query.step_complete {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {σ : Query.Assignment} {a : Query.Atom S}
    (hβ : Query.Extends β.assignment σ) (ha : g.Sat find σ a) :
    ∃ β' ∈ Query.step (Check.Index.build g) find β a,
      Query.Extends β'.assignment σ ∧ ∀ x ∈ a.vars, (β'.assignment x).isSome := by
  cases a with
  | path s p o =>
    obtain ⟨v, w, hs, ho, hv, hr⟩ := ha
    obtain ⟨β1, h1, e1⟩ := Query.Term.bind_complete hβ hs
    obtain ⟨β2, h2, e2⟩ := Query.Term.bind_complete e1 ho
    refine ⟨β2, List.mem_filterMap.mpr ⟨(v, w), Query.pairs_complete hβ hs ho hv hr,
      by simp [h1, h2]⟩, e2, ?_⟩
    have ⟨f1, hs1⟩ := Query.Term.bind_sound h1
    have ⟨f2, ho2⟩ := Query.Term.bind_sound h2
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Query.Term.bound_of_value? (Query.Term.value?_mono f2 hs1) x hx
    · exact Query.Term.bound_of_value? ho2 x hx
  | isA t c =>
    obtain ⟨n, ht, hc⟩ := ha
    obtain ⟨β1, h1, e1⟩ := Query.Term.bind_complete hβ ht
    refine ⟨β1, List.mem_filterMap.mpr ⟨.node n, Query.members_complete hβ ht hc, h1⟩, e1, ?_⟩
    exact Query.Term.bound_of_value? (Query.Term.bind_sound h1).2

theorem Query.solve_sound {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    (pattern : List (Query.Atom S)) {β β' : Query.Solution}
    (h : β' ∈ Query.solve (Check.Index.build g) find pattern β) :
    Query.Extends β.assignment β'.assignment ∧ ∀ a ∈ pattern, g.Sat find β'.assignment a := by
  induction pattern generalizing β with
  | nil =>
    simp only [Query.solve, List.mem_singleton] at h
    subst h
    exact ⟨Query.Extends.refl _, by simp⟩
  | cons a rest ih =>
    obtain ⟨β1, h1, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨e1, ha⟩ := Query.step_sound h1
    obtain ⟨e2, hrest⟩ := ih h2
    refine ⟨e1.trans e2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Graph.Sat.mono e2 ha
    · exact hrest b hb

theorem Query.solve_complete {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    (pattern : List (Query.Atom S)) {β : Query.Solution} {σ : Query.Assignment}
    (hβ : Query.Extends β.assignment σ) (hσ : ∀ a ∈ pattern, g.Sat find σ a) :
    ∃ β' ∈ Query.solve (Check.Index.build g) find pattern β,
      Query.Extends β'.assignment σ ∧
        ∀ x ∈ pattern.flatMap Query.Atom.vars, (β'.assignment x).isSome := by
  induction pattern generalizing β with
  | nil => exact ⟨β, by simp [Query.solve], hβ, by simp⟩
  | cons a rest ih =>
    obtain ⟨β1, h1, e1, hb1⟩ := Query.step_complete hβ (hσ a List.mem_cons_self)
    obtain ⟨β2, h2, e2, hb2⟩ := ih e1 (fun b hb => hσ b (List.mem_cons_of_mem _ hb))
    refine ⟨β2, List.mem_flatMap.mpr ⟨β1, h1, h2⟩, e2, fun x hx => ?_⟩
    rcases List.mem_append.mp (List.flatMap_cons ▸ hx) with hx | hx
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hb1 x hx)
      rw [(Query.solve_sound rest h2).1 x u hu]
      rfl
    · exact hb2 x hx

theorem Query.mapM_extends {σ τ : Query.Assignment} (h : Query.Extends σ τ) (l : List String)
    (hl : ∀ x ∈ l, (σ x).isSome) : l.mapM σ = l.mapM τ := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hl x List.mem_cons_self)
    simp only [List.mapM_cons, hu, h x u hu,
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]

theorem Graph.mem_rows {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String)
    (hsel : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars) (r : List (Value NodeId)) :
    r ∈ g.rows find pattern select ↔ g.Answers find pattern select r := by
  simp only [Graph.rows, List.mem_filterMap]
  constructor
  · rintro ⟨β, hβ, hr⟩
    exact ⟨β.assignment, (Query.solve_sound pattern hβ).2, hr⟩
  · rintro ⟨σ, hσ, hr⟩
    obtain ⟨β, hβ, e, hb⟩ := Query.solve_complete pattern (β := []) (fun _ _ h => by cases h) hσ
    refine ⟨β, hβ, ?_⟩
    rw [Query.mapM_extends e select (fun x hx => hb x (hsel x hx)), hr]

theorem Query.lookup_table {f : IRI → Option NodeId} {l : List IRI} {i : IRI}
    {r : Option NodeId} (h : (l.map fun j => (j, f j)).lookup i = some r) : r = f i := by
  induction l with
  | nil => cases h
  | cons j rest ih =>
    simp only [List.map_cons, List.lookup] at h
    split at h
    · rename_i hij
      cases h
      rw [beq_iff_eq.mp hij]
    · exact ih h

theorem Query.finder_eq {O : Ontology} (q : Query O) (d : Dataset O) : q.finder d = d.find? := by
  funext i
  simp only [Query.finder]
  cases h : List.lookup i ((q.pattern.flatMap Query.Atom.iris).map fun i => (i, d.find? i)) with
  | none => rfl
  | some r => exact Query.lookup_table h

theorem Query.mem_run {O : Ontology} (q : Query O) (d : Dataset O) (row : List (Value IRI)) :
    row ∈ q.run d ↔ q.Answers d row := by
  simp only [Query.run, Util.mem_dedup, List.mem_map, Query.finder_eq,
    Graph.mem_rows _ _ _ _ q.selected, Query.Answers]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩

theorem Query.nodup_run {O : Ontology} (q : Query O) (d : Dataset O) : (q.run d).Nodup :=
  Util.nodup_dedup _

theorem Query.mem_lines {O : Ontology} (q : Query O) (d : Dataset O) (l : String) :
    l ∈ q.lines d ↔ ∃ row ∈ q.run d, Query.line row = l := by
  simp [Query.lines, List.mem_mergeSort, Util.mem_dedup]

theorem Query.nodup_lines {O : Ontology} (q : Query O) (d : Dataset O) : (q.lines d).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Util.nodup_dedup _)

end Leanonia
