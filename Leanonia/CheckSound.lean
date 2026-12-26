import Leanonia.Check

namespace Leanonia

namespace Util

theorem size_le_length {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (s : Std.HashSet α)
    (l : List α) (h : ∀ x, s.contains x = true → x ∈ l) : s.size ≤ l.length := by
  rw [← Std.HashSet.length_toList]
  exact List.Nodup.length_le_of_subset (Std.HashSet.distinct_toList.imp ne_of_beq_false)
    fun x hx => h x (Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hx))

theorem size_add_length_le {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s s' : Std.HashSet α} {l : List α} (hl : l.Nodup) (hnew : ∀ x ∈ l, s.contains x = false)
    (hsub : ∀ x, s.contains x = true ∨ x ∈ l → s'.contains x = true) :
    s.size + l.length ≤ s'.size := by
  rw [← Std.HashSet.length_toList, ← Std.HashSet.length_toList (m := s'), ← List.length_append]
  apply List.Nodup.length_le_of_subset
  · rw [List.nodup_append]
    refine ⟨Std.HashSet.distinct_toList.imp ne_of_beq_false, hl, ?_⟩
    rintro a ha _ hb rfl
    rw [Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem, hnew a hb] at ha
    cases ha
  · intro x hx
    rw [Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem]
    apply hsub
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hx))
    · exact Or.inr hx

end Util

theorem Slot.mem_filterMap_filled? {cells : List Cell} {x : Value NodeId} :
    x ∈ cells.filterMap Slot.filled? ↔ Slot.filled x ∈ cells := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    cases c <;> simp only [Slot.filled?, reduceCtorEq, Option.some.injEq] at h
    exact h ▸ hc
  · exact fun h => ⟨_, h, rfl⟩

theorem Graph.Reach.plus_induction {S : Schema} {g : Graph S} {a : Path S.Property}
    (Q : Value NodeId → Prop) (R : Cell → Prop)
    (hQ : ∀ w x, Q w → g.Reach a w (.filled x) → Q x) (hR : ∀ w c, Q w → g.Reach a w c → R c)
    {v : Value NodeId} {c : Cell} (hv : Q v) (h : g.Reach (.plus a) v c) : R c := by
  generalize hp : Path.plus a = q at h
  induction h with
  | plusOne h1 =>
    cases hp
    exact hR _ _ hv h1
  | plusMore h1 _ _ ih2 =>
    cases hp
    exact ih2 (hQ _ _ hv h1) rfl
  | _ => cases hp

theorem Schema.mem_supers_self (S : Schema) (c : S.Class) : c ∈ S.supers c := by
  unfold Schema.supers
  generalize S.classes.length = n
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => simp only [Nat.repeat]; exact List.mem_append_left _ ih

theorem Schema.isSubclass_self (S : Schema) (c : S.Class) : S.isSubclass c c = true := by
  simp [Schema.isSubclass, S.mem_supers_self c]

namespace Graph
variable {S : Schema}

theorem hasType_iff (g : Graph S) (n : NodeId) (c : S.Class) :
    g.hasType n c = true ↔ ∃ k, (n, k) ∈ g.types ∧ S.isSubclass k c = true := by
  simp only [hasType, typesOf, List.any_eq_true, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨k, ⟨⟨n', k'⟩, ⟨hmem, hn⟩, rfl⟩, hk⟩
    simp at hn
    subst hn
    exact ⟨_, hmem, hk⟩
  · rintro ⟨k, hmem, hk⟩
    exact ⟨k, ⟨(n, k), ⟨hmem, by simp⟩, rfl⟩, hk⟩

theorem members_contains (g : Graph S) (c : S.Class) (n : NodeId) :
    (g.members c).contains n = g.hasType n c := by
  rw [Bool.eq_iff_iff, Graph.members, Std.HashSet.contains_ofList, Graph.hasType_iff]
  simp only [List.contains_iff_mem, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n', k⟩, hmem, h⟩
    by_cases hk : S.isSubclass k c = true
    · simp only [hk, ite_true, Option.some.injEq] at h
      exact ⟨k, h ▸ hmem, hk⟩
    · simp [hk] at h
  · rintro ⟨k, hmem, hk⟩
    exact ⟨(n, k), hmem, by simp [hk]⟩

theorem typed_iff (g : Graph S) (e : NodeId) :
    e ∈ g.types.map (·.1) ↔ ∃ c, g.hasType e c = true := by
  simp only [List.mem_map, Graph.hasType_iff]
  constructor
  · rintro ⟨⟨n, k⟩, hmem, rfl⟩
    exact ⟨k, k, hmem, S.isSubclass_self k⟩
  · rintro ⟨_, k, hmem, -⟩
    exact ⟨(e, k), hmem, rfl⟩

end Graph

namespace Check

theorem plusCells.go_succ (step : Value NodeId → List Cell) (fuel : Nat)
    (seen : Std.HashSet (Value NodeId)) (frontier : List (Value NodeId))
    (rounds : List (List Cell)) :
    ∃ (seen' : Std.HashSet (Value NodeId)) (fresh : List (Value NodeId)),
      (∀ y, seen'.contains y = true ↔
        seen.contains y = true ∨ Slot.filled y ∈ frontier.flatMap step) ∧
      (∀ y, y ∈ fresh ↔ Slot.filled y ∈ frontier.flatMap step ∧ seen.contains y = false) ∧
      fresh.Nodup ∧
      plusCells.go step (fuel + 1) seen frontier rounds =
        if fresh.isEmpty then (frontier.flatMap step :: rounds).reverse.flatten
        else plusCells.go step fuel seen' fresh.reverse (frontier.flatMap step :: rounds) := by
  rw [plusCells.go]
  split
  next seen' fresh heq =>
    obtain ⟨hc, hm, hnd⟩ := Util.foldl_fresh_spec (fun _ _ _ => rfl) heq
    refine ⟨seen', fresh, fun y => ?_, fun y => ?_, hnd, rfl⟩
    · rw [hc, Slot.mem_filterMap_filled?]
    · rw [hm, Slot.mem_filterMap_filled?]

theorem plusCells.go_sound (step : Value NodeId → List Cell) (P : Value NodeId → Prop)
    (hP : ∀ w x, P w → Slot.filled x ∈ step w → P x) (c : Cell) (fuel : Nat) :
    ∀ seen frontier rounds, (∀ w ∈ frontier, P w) →
      (∀ l ∈ rounds, c ∈ l → ∃ w, P w ∧ c ∈ step w) →
      c ∈ plusCells.go step fuel seen frontier rounds → ∃ w, P w ∧ c ∈ step w := by
  induction fuel with
  | zero =>
    intro seen frontier rounds _ hr hc
    rw [plusCells.go] at hc
    simp only [List.mem_flatten, List.mem_reverse] at hc
    obtain ⟨l, hl, hcl⟩ := hc
    exact hr l hl hcl
  | succ fuel ih =>
    intro seen frontier rounds hfr hr hc
    obtain ⟨seen', fresh, -, hfresh, -, hgo⟩ := plusCells.go_succ step fuel seen frontier rounds
    have hr' : ∀ l ∈ frontier.flatMap step :: rounds, c ∈ l → ∃ w, P w ∧ c ∈ step w := by
      intro l hl hcl
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨w, hw, hcw⟩ := List.mem_flatMap.mp hcl
        exact ⟨w, hfr w hw, hcw⟩
      · exact hr l hl hcl
    rw [hgo] at hc
    split at hc
    · simp only [List.mem_flatten, List.mem_reverse] at hc
      obtain ⟨l, hl, hcl⟩ := hc
      exact hr' l hl hcl
    · refine ih seen' fresh.reverse _ (fun x hx => ?_) hr' hc
      obtain ⟨hx, -⟩ := (hfresh x).mp (List.mem_reverse.mp hx)
      obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
      exact hP w x (hfr w hw) hxw

theorem plusCells_sound (step : Value NodeId → List Cell) (P : Value NodeId → Prop)
    (hP : ∀ w x, P w → Slot.filled x ∈ step w → P x) (fuel : Nat) (start : Value NodeId)
    (hstart : P start) (c : Cell) (hc : c ∈ plusCells step fuel start) :
    ∃ w, P w ∧ c ∈ step w :=
  plusCells.go_sound step P hP c fuel _ [start] [] (by simpa using hstart) (by simp) hc

theorem plusCells.go_complete (step : Value NodeId → List Cell) (start : Value NodeId)
    (U : List (Value NodeId)) (hU : ∀ w x, Slot.filled x ∈ step w → x = w ∨ x ∈ U) (fuel : Nat) :
    ∀ seen frontier rounds,
      (∀ x, seen.contains x = true → x = start ∨ x ∈ U) →
      (∀ w ∈ frontier, seen.contains w = true) →
      (∀ l ∈ rounds, ∀ x, Slot.filled x ∈ l → seen.contains x = true) →
      (∀ w, seen.contains w = true → w ∉ frontier → ∀ c ∈ step w, ∃ l ∈ rounds, c ∈ l) →
      U.length + 2 ≤ seen.size + fuel →
      ∀ w, (seen.contains w = true ∨ Slot.filled w ∈ plusCells.go step fuel seen frontier rounds) →
        ∀ c ∈ step w, c ∈ plusCells.go step fuel seen frontier rounds := by
  induction fuel with
  | zero =>
    intro seen _ _ hseen _ _ _ hsize
    have hle := Util.size_le_length seen (start :: U) fun x hx => by
      rcases hseen x hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hx
    rw [List.length_cons] at hle
    omega
  | succ fuel ih =>
    intro seen frontier rounds hseen hfr hr hdone hsize
    obtain ⟨seen', fresh, hc', hfresh, hnd, hgo⟩ := plusCells.go_succ step fuel seen frontier rounds
    have hexp : ∀ w, seen.contains w = true → ∀ c ∈ step w,
        ∃ l ∈ frontier.flatMap step :: rounds, c ∈ l := by
      intro w hw c hc
      by_cases hwf : w ∈ frontier
      · exact ⟨_, List.mem_cons_self, List.mem_flatMap.mpr ⟨w, hwf, hc⟩⟩
      · obtain ⟨l, hl, hcl⟩ := hdone w hw hwf c hc
        exact ⟨l, List.mem_cons_of_mem _ hl, hcl⟩
    rw [hgo]
    split
    next hempty =>
      intro w hw c hc
      simp only [List.mem_flatten, List.mem_reverse] at hw ⊢
      apply hexp w _ c hc
      rcases hw with hw | ⟨l, hl, hwl⟩
      · exact hw
      · rcases List.mem_cons.mp hl with rfl | hl
        · cases hs : seen.contains w
          · have hw' := (hfresh w).mpr ⟨hwl, hs⟩
            rw [List.isEmpty_iff.mp hempty] at hw'
            cases hw'
          · rfl
        · exact hr l hl w hwl
    next hne =>
      have hgrow := Util.size_add_length_le hnd (fun x hx => ((hfresh x).mp hx).2)
        fun x hx => (hc' x).mpr (hx.imp id fun hx => ((hfresh x).mp hx).1)
      have hpos : 0 < fresh.length := List.length_pos_iff.mpr (by simpa using hne)
      intro u hu
      refine ih seen' fresh.reverse _ ?_ ?_ ?_ ?_ (by omega) u ?_
      · intro x hx
        rcases (hc' x).mp hx with hx | hx
        · exact hseen x hx
        · obtain ⟨w, hwf, hxw⟩ := List.mem_flatMap.mp hx
          rcases hU w x hxw with rfl | hxU
          · exact hseen x (hfr x hwf)
          · exact Or.inr hxU
      · exact fun w hw => (hc' w).mpr (Or.inr ((hfresh w).mp (List.mem_reverse.mp hw)).1)
      · intro l hl x hx
        rcases List.mem_cons.mp hl with rfl | hl
        · exact (hc' x).mpr (Or.inr hx)
        · exact (hc' x).mpr (Or.inl (hr l hl x hx))
      · intro w hw hwf c hc
        apply hexp w _ c hc
        rcases (hc' w).mp hw with hw | hw
        · exact hw
        · cases hs : seen.contains w
          · exact absurd (List.mem_reverse.mpr ((hfresh w).mpr ⟨hw, hs⟩)) hwf
          · rfl
      · rcases hu with hu | hu
        · exact Or.inl ((hc' u).mpr (Or.inl hu))
        · exact Or.inr hu

theorem plusCells_closed (step : Value NodeId → List Cell) (U : List (Value NodeId))
    (hU : ∀ w x, Slot.filled x ∈ step w → x = w ∨ x ∈ U) (fuel : Nat) (hfuel : U.length + 1 ≤ fuel)
    (start w : Value NodeId) (hw : w = start ∨ Slot.filled w ∈ plusCells step fuel start) :
    ∀ c ∈ step w, c ∈ plusCells step fuel start := by
  refine plusCells.go_complete step start U hU fuel _ [start] [] ?_ ?_ ?_ ?_ ?_ w ?_
  · intro x hx
    simp only [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false,
      beq_iff_eq] at hx
    exact Or.inl hx.symm
  · simp
  · simp
  · intro x hx hxf
    simp only [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false,
      beq_iff_eq] at hx
    simp [hx] at hxf
  · simp only [Std.HashSet.size_insert, Std.HashSet.size_empty, Std.HashSet.not_mem_empty,
      ite_false]
    omega
  · rcases hw with rfl | hw
    · exact Or.inl (by simp)
    · exact Or.inr hw

namespace Index
variable {S : Schema}

theorem mem_cells_getD (g : Graph S) (e s : NodeId) (q : S.Property) (c : Cell) :
    (s, q, c) ∈ (Index.build g).cells.getD e [] ↔ s = e ∧ c ∈ g.cells s q := by
  simp only [Index.build, Util.mem_group]
  simp [Graph.cells, and_assoc]
  grind

theorem mem_holders_getD (g : Graph S) (v : Value NodeId) (s : NodeId) (q : S.Property)
    (c : Cell) :
    (s, q, c) ∈ (Index.build g).holders.getD v [] ↔ c = .filled v ∧ c ∈ g.cells s q := by
  simp only [Index.build, Util.mem_group]
  cases c <;> simp [Graph.cells, and_assoc] <;> grind

theorem mem_holders_of_cell {g : Graph S} {s : NodeId} {q : S.Property} {x : Value NodeId}
    (h : Slot.filled x ∈ g.cells s q) : x ∈ (Index.build g).holders := by
  have hrow := (mem_holders_getD g x s q (.filled x)).mpr ⟨rfl, h⟩
  apply Classical.byContradiction
  intro hx
  rw [Std.HashMap.getD_eq_fallback hx] at hrow
  cases hrow

theorem mem_subjects_of_cell {g : Graph S} {s : NodeId} {q : S.Property} {c : Cell}
    (h : c ∈ g.cells s q) : s ∈ (Index.build g).subjects := by
  simp only [Index.build, Util.mem_dedup]
  simp [Graph.cells] at h ⊢
  grind

theorem mem_subjects_of_type {g : Graph S} {s : NodeId} {k : S.Class} (h : (s, k) ∈ g.types) :
    s ∈ (Index.build g).subjects := by
  simp only [Index.build, Util.mem_dedup]
  simp
  grind

theorem closure_eq_supers (S : Schema) (c : S.Class) :
    (((S.classes.map fun c => (c, S.supers c)).find? (·.1 == c)).map (·.2)).getD [c] =
      S.supers c := by
  have hc := S.classes_complete c
  generalize S.classes = l at hc ⊢
  induction l with
  | nil => cases hc
  | cons a l ih =>
    by_cases h : a = c
    · subst h
      simp
    · have hc' : c ∈ l := by simpa [Ne.symm h] using hc
      simpa [h] using ih hc'

theorem hasType_build (g : Graph S) : (Index.build g).hasType = g.hasType := by
  funext n k
  simp only [Index.hasType, Index.build, Graph.hasType, closure_eq_supers]
  rw [Bool.eq_iff_iff]
  simp [Util.mem_group, Graph.typesOf, Schema.isSubclass]
  constructor <;> rintro ⟨a, b, h1, h2, h3⟩ <;> exact ⟨a, b, h1, h3, h2⟩

theorem mem_cellsAt (g : Graph S) (e : NodeId) (p : S.Property) (c : Cell) :
    c ∈ (Index.build g).cellsAt e p ↔ c ∈ g.cells e p := by
  simp [Index.cellsAt, Util.mem_dedup, mem_cells_getD]

theorem mem_holdersOf (g : Graph S) (v : Value NodeId) (p : S.Property) (x : NodeId) :
    x ∈ (Index.build g).holdersOf v p ↔ Slot.filled v ∈ g.cells x p := by
  simp [Index.holdersOf, Util.mem_dedup, mem_holders_getD]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨x, p, h, rfl, rfl⟩

theorem mem_voids (g : Graph S) (e : NodeId) (p : S.Property) (v : NodeId) :
    (p, v) ∈ (Index.build g).voids e ↔ Slot.void v ∈ g.cells e p := by
  simp [Index.voids, mem_cells_getD]
  constructor
  · rintro ⟨a, q, c, ⟨rfl, hc⟩, h⟩
    cases c <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact hc
  · exact fun h => ⟨e, p, .void v, ⟨rfl, h⟩, rfl⟩

theorem mem_values_of_reach {g : Graph S} {path : Path S.Property} {v : Value NodeId} {c : Cell}
    (h : g.Reach path v c) (x : Value NodeId) (hx : c = .filled x) :
    x = v ∨ x ∈ (Index.build g).holders.keys ++ (Index.build g).subjects.map Value.node := by
  induction h generalizing x with
  | prop hc =>
    subst hx
    exact Or.inr (List.mem_append_left _ (Std.HashMap.mem_keys.mpr (mem_holders_of_cell hc)))
  | inv hc =>
    cases hx
    exact Or.inr (List.mem_append_right _ (List.mem_map_of_mem (mem_subjects_of_cell hc)))
  | seq _ _ ih1 ih2 =>
    rcases ih2 x hx with rfl | h
    · exact ih1 _ rfl
    · exact Or.inr h
  | seqEnd _ hn _ =>
    subst hx
    cases hn
  | altLeft _ ih => exact ih x hx
  | altRight _ ih => exact ih x hx
  | plusOne _ ih => exact ih x hx
  | plusMore _ _ ih1 ih2 =>
    rcases ih2 x hx with rfl | h
    · exact ih1 _ rfl
    · exact Or.inr h
  | starZero =>
    cases hx
    exact Or.inl rfl
  | starMore _ ih => exact ih x hx

theorem mem_plusCells (g : Graph S) (a : Path S.Property)
    (iha : ∀ v c, c ∈ (Index.build g).follow a v ↔ g.Reach a v c) (v : Value NodeId) (c : Cell) :
    c ∈ plusCells ((Index.build g).follow a) (Index.build g).fuel v ↔ g.Reach (.plus a) v c := by
  constructor
  · intro hc
    obtain ⟨w, hw, hcw⟩ := plusCells_sound _
      (fun w => ∀ c, g.Reach (.plus a) w c → g.Reach (.plus a) v c)
      (fun w x hw hx c hc => hw c (.plusMore ((iha w _).mp hx) hc)) _ v (fun _ h => h) c hc
    exact hw c (.plusOne ((iha w c).mp hcw))
  · let U := (Index.build g).holders.keys ++ (Index.build g).subjects.map Value.node
    have hU : ∀ w x, Slot.filled x ∈ (Index.build g).follow a w → x = w ∨ x ∈ U :=
      fun w x hx => mem_values_of_reach ((iha w _).mp hx) x rfl
    have hfuel : U.length + 1 ≤ (Index.build g).fuel := by
      simp [U, Index.build]
    have hclosed := plusCells_closed _ U hU _ hfuel v
    exact Graph.Reach.plus_induction (fun w => w = v ∨ Slot.filled w ∈ plusCells _ _ v)
      (· ∈ plusCells _ _ v)
      (fun w x hw hx => Or.inr (hclosed w hw _ ((iha w _).mpr hx)))
      (fun w c hw hc => hclosed w hw c ((iha w c).mpr hc)) (Or.inl rfl)

theorem mem_follow (g : Graph S) (path : Path S.Property) (v : Value NodeId) (c : Cell) :
    c ∈ (Index.build g).follow path v ↔ g.Reach path v c := by
  induction path generalizing v c with
  | prop p =>
    cases v with
    | node e => rw [Index.follow, mem_cellsAt, Graph.Reach.prop_iff]
    | lit l =>
      rw [Index.follow]
      exact ⟨nofun, nofun⟩
  | inv p =>
    simp only [Index.follow, List.mem_map, mem_holdersOf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact .inv hx
    · intro h
      cases h with
      | inv hx => exact ⟨_, hx, rfl⟩
  | seq a b iha ihb =>
    simp only [Index.follow, Util.mem_dedup, List.mem_flatMap]
    constructor
    · rintro ⟨c', hc', hc⟩
      cases c' with
      | filled w => exact .seq ((iha v _).mp hc') ((ihb w c).mp hc)
      | _ =>
        cases hb : b.nullable <;> simp only [hb, ite_true, ite_false, List.mem_singleton,
          List.not_mem_nil, Bool.false_eq_true] at hc
        subst hc
        exact .seqEnd ((iha v _).mp hc') rfl hb
    · intro h
      cases h with
      | seq h1 h2 => exact ⟨_, (iha _ _).mpr h1, (ihb _ _).mpr h2⟩
      | seqEnd h1 hn hb =>
        refine ⟨c, (iha _ _).mpr h1, ?_⟩
        cases c with
        | filled w => cases hn
        | _ => simp [hb]
  | alternative a b iha ihb =>
    simp only [Index.follow, Util.mem_dedup, List.mem_append]
    constructor
    · rintro (h | h)
      · exact .altLeft ((iha v c).mp h)
      · exact .altRight ((ihb v c).mp h)
    · intro h
      cases h with
      | altLeft h => exact Or.inl ((iha v c).mpr h)
      | altRight h => exact Or.inr ((ihb v c).mpr h)
  | plus a iha =>
    rw [Index.follow, Util.mem_dedup]
    exact mem_plusCells g a iha v c
  | zeroOrMore a iha =>
    rw [Index.follow, Util.mem_dedup, List.mem_cons, mem_plusCells g a iha v c]
    constructor
    · rintro (rfl | h)
      · exact .starZero
      · exact .starMore h
    · intro h
      cases h with
      | starZero => exact Or.inl rfl
      | starMore h => exact Or.inr h

theorem frame_build (g : Graph S) (iri : NodeId → IRI) :
    (Index.build g).frame iri = g.frame iri := by
  simp only [Index.frame, Graph.frame, hasType_build, mem_follow]

theorem nodup_follow (idx : Index S) (path : Path S.Property) (v : Value NodeId) :
    (idx.follow path v).Nodup := by
  cases path with
  | prop p =>
    cases v with
    | node e => exact Util.nodup_dedup _
    | lit l => exact List.nodup_nil
  | inv p =>
    exact List.Pairwise.map _ (fun a b hab h => hab (by cases h; rfl)) (Util.nodup_dedup _)
  | seq a b => exact Util.nodup_dedup _
  | alternative a b => exact Util.nodup_dedup _
  | plus a => exact Util.nodup_dedup _
  | zeroOrMore a => exact Util.nodup_dedup _

theorem isTarget_build (g : Graph S) (t : Target S.Class S.Property) (e : NodeId) :
    (Index.build g).isTarget t e = true ↔ g.Targets t e := by
  cases t with
  | classes cs => simp [Index.isTarget, Graph.Targets, hasType_build]
  | subjectsOf p =>
    simp only [Index.isTarget, Graph.Targets, List.any_eq_true]
    constructor
    · rintro ⟨⟨s, q, c⟩, hrow, hq⟩
      obtain ⟨rfl, hc⟩ := (mem_cells_getD g e s q c).mp hrow
      simp only [beq_iff_eq] at hq
      subst hq
      exact List.ne_nil_of_mem hc
    · intro h
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨(e, p, c), (mem_cells_getD g e e p c).mpr ⟨rfl, hc⟩, by simp⟩
  | objectsOf p =>
    simp only [Index.isTarget, Graph.Targets, List.any_eq_true]
    constructor
    · rintro ⟨⟨s, q, c⟩, hrow, hq⟩
      obtain ⟨rfl, hc⟩ := (mem_holders_getD g (.node e) s q c).mp hrow
      simp only [beq_iff_eq] at hq
      subst hq
      exact ⟨s, hc⟩
    · rintro ⟨s, hc⟩
      exact ⟨(s, p, .filled (.node e)), (mem_holders_getD g (.node e) s p _).mpr ⟨rfl, hc⟩, by simp⟩

theorem mem_candidates (g : Graph S) (t : Target S.Class S.Property) (e : NodeId) :
    g.Targets t e → e ∈ (Index.build g).candidates t := by
  cases t with
  | classes cs =>
    rintro ⟨c, -, hc⟩
    simp only [Graph.hasType, Graph.typesOf, List.any_eq_true, List.mem_map, List.mem_filter,
      beq_iff_eq] at hc
    obtain ⟨_, ⟨⟨n, k⟩, ⟨hk, rfl⟩, rfl⟩, -⟩ := hc
    exact mem_subjects_of_type hk
  | subjectsOf p =>
    intro h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
    exact mem_subjects_of_cell hc
  | objectsOf p =>
    rintro ⟨s, hs⟩
    have ht := (isTarget_build g (.objectsOf p) e).mpr ⟨s, hs⟩
    simp only [Index.candidates, Util.mem_dedup, List.mem_append, List.mem_filterMap]
    exact Or.inr ⟨.node e, Std.HashMap.mem_keys.mpr (mem_holders_of_cell hs), by simp [ht]⟩

theorem mem_mixedSlots (g : Graph S) (live : NodeId → Bool) (e : NodeId) (p : S.Property) :
    (e, p) ∈ (Index.build g).mixedSlots live ↔
      live e = true ∧ (∃ v, Slot.void v ∈ g.cells e p) ∧ ∃ x, Slot.filled x ∈ g.cells e p := by
  simp only [Index.mixedSlots, List.mem_flatMap, List.mem_filterMap, List.mem_eraseDups,
    List.mem_map]
  constructor
  · rintro ⟨e', -, p', ⟨⟨q, v⟩, hv, rfl⟩, h⟩
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true',
        Bool.not_eq_false] at hc
      obtain ⟨hne, hl⟩ := hc
      obtain ⟨y, hy⟩ := List.isEmpty_eq_false_iff_exists_mem.mp hne
      obtain ⟨cell, hcell, hfy⟩ := List.mem_filterMap.mp hy
      cases cell with
      | filled z =>
        cases hfy
        exact ⟨hl, ⟨v, (mem_voids g e' q v).mp hv⟩, ⟨y, (mem_cellsAt g e' q _).mp hcell⟩⟩
      | _ => cases hfy
  · rintro ⟨hl, ⟨v, hv⟩, ⟨x, hx⟩⟩
    refine ⟨e, mem_subjects_of_cell hv, p, ⟨(p, v), (mem_voids g e p v).mpr hv, rfl⟩, ?_⟩
    have hne : ((Index.build g |>.cellsAt e p).filterMap Slot.filled?).isEmpty = false :=
      List.isEmpty_eq_false_iff_exists_mem.mpr
        ⟨x, List.mem_filterMap.mpr ⟨.filled x, (mem_cellsAt g e p _).mpr hx, rfl⟩⟩
    simp [hne, hl]

end Index

theorem atLeast_eq_none (n : Nat) (counted cells : List Cell) :
    atLeast n counted cells = none ↔ n ≤ counted.length := by
  unfold atLeast
  split
  next h => simp [h]
  next h =>
    simp only [h, iff_false]
    repeat' split
    all_goals simp

theorem atMost_eq_none (n : Nat) (counted : List Cell) :
    atMost n counted = none ↔ counted.length ≤ n := by
  unfold atMost
  split <;> simp_all

theorem le_length_filter_iff (n : Nat) (cells : List Cell) (P : Cell → Bool) (hnd : cells.Nodup) :
    n ≤ (cells.filter P).length ↔ Count.AtLeast n (fun c => c ∈ cells ∧ P c = true) := by
  constructor
  · intro h
    exact ⟨cells.filter P, List.Pairwise.filter P hnd, h, fun c hc => List.mem_filter.mp hc⟩
  · rintro ⟨l, hl, hn, hall⟩
    exact Nat.le_trans hn (hl.length_le_of_subset fun c hc => List.mem_filter.mpr (hall c hc))

theorem length_filter_le_iff (n : Nat) (cells : List Cell) (P : Cell → Bool) (hnd : cells.Nodup) :
    (cells.filter P).length ≤ n ↔ Count.AtMost n (fun c => c ∈ cells ∧ P c = true) := by
  constructor
  · intro h l hl hall
    exact Nat.le_trans (hl.length_le_of_subset fun c hc => List.mem_filter.mpr (hall c hc)) h
  · intro h
    exact h _ (List.Pairwise.filter P hnd) fun c hc => List.mem_filter.mp hc

theorem noVoid_iff (sure : Bool) (cells other : List Cell) :
    noVoid sure cells other = true ↔
      (sure = true → ∀ v, Slot.void v ∉ cells ∧ Slot.void v ∉ other) := by
  unfold noVoid
  cases sure with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_append, true_implies]
    constructor
    · intro h v
      constructor <;> intro hv
      · have := h _ (Or.inl hv)
        simp [Slot.void?] at this
      · have := h _ (Or.inr hv)
        simp [Slot.void?] at this
    · intro h c hc
      cases c with
      | void v => exact absurd hc (not_or.mpr (h v))
      | _ => rfl

theorem eachPair_iff (ok : Value NodeId → Value NodeId → Bool) (cells other : List Cell) :
    eachPair ok cells other = true ↔
      ∀ x y, Slot.filled x ∈ cells → Slot.filled y ∈ other → ok x y = true := by
  unfold eachPair
  rw [List.all_eq_true]
  constructor
  · intro h x y hx hy
    have := h _ hx
    rw [List.all_eq_true] at this
    exact this _ hy
  · intro h c hc
    rw [List.all_eq_true]
    intro o ho
    cases c <;> cases o <;> first | rfl | exact h _ _ hc ho

theorem ordered_eq_none (strict : Bool) (cells other : List Cell) :
    ordered strict cells other = none ↔
      ∀ x y, Slot.filled x ∈ cells → Slot.filled y ∈ other → before strict x y = true := by
  unfold ordered
  split
  next h =>
    simp only [true_iff]
    intro x y hx hy
    rw [List.flatMap_eq_nil_iff] at h
    have := h x (Slot.mem_filterMap_filled?.mpr hx)
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
    simpa using this y (Slot.mem_filterMap_filled?.mpr hy)
  next h =>
    simp only [reduceCtorEq, false_iff]
    intro hall
    apply h
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro y hy
    simp [hall x y (Slot.mem_filterMap_filled?.mp hx) (Slot.mem_filterMap_filled?.mp hy)]

mutual

theorem ValueTest.passes_iff {S : Schema} (idx : Index S) (iri : NodeId → IRI) :
    ∀ (t : ValueTest S.Class S.Property) (sure : Bool) (x : Value NodeId),
      ValueTest.passes idx iri sure t x = true ↔ t.Reads (idx.frame iri) sure x
  | .not t, sure, x => by
    rw [ValueTest.passes, ValueTest.Reads, Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr (ValueTest.passes_iff idx iri t (!sure) x)
  | .and a b, sure, x => by
    rw [ValueTest.passes, ValueTest.Reads, Bool.and_eq_true]
    exact and_congr (ValueTest.passes_iff idx iri a sure x) (ValueTest.passes_iff idx iri b sure x)
  | .or a b, sure, x => by
    rw [ValueTest.passes, ValueTest.Reads, Bool.or_eq_true]
    exact or_congr (ValueTest.passes_iff idx iri a sure x) (ValueTest.passes_iff idx iri b sure x)
  | .property path t, sure, x => by
    rw [ValueTest.passes, ValueTest.Reads]
    exact Test.passes_iff idx iri t sure x _ (Index.nodup_follow idx path x)
  | .isA _, _, _ | .fits _, _, _ | .unitIn _, _, _ | .atLeast _, _, _ | .atMost _, _, _
  | .greaterThan _, _, _ | .lessThan _, _, _ | .oneOf _, _, _ | .minLength _, _, _
  | .maxLength _, _, _ | .pattern _ _ _, _, _ => Iff.rfl

theorem Test.passes_iff {S : Schema} (idx : Index S) (iri : NodeId → IRI) :
    ∀ (t : Test S.Class S.Property) (sure : Bool) (e : Value NodeId) (cells : List Cell),
      cells.Nodup →
        (Test.passes idx iri sure t e cells = true ↔ t.Reads (idx.frame iri) sure e (· ∈ cells))
  | .stated, _, _, cells, _ => by
    simp only [Test.passes, Test.Reads]
    cases cells with
    | nil => simp
    | cons c rest => exact ⟨fun _ => ⟨c, List.mem_cons_self⟩, fun _ => rfl⟩
  | .minCount n, _, _, cells, hnd => by
    simp only [Test.passes, Test.Reads]
    rw [decide_eq_true_iff]
    exact le_length_filter_iff n cells _ hnd
  | .maxCount n, _, _, cells, hnd => by
    simp only [Test.passes, Test.Reads]
    rw [decide_eq_true_iff]
    exact length_filter_le_iff n cells _ hnd
  | .each t, sure, _, cells, _ => by
    simp only [Test.passes, Test.Reads]
    rw [List.all_eq_true]
    cases sure with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h x hx
        exact (ValueTest.passes_iff idx iri t false x).mp (h _ hx)
      · intro h c hc
        cases c with
        | filled x => exact (ValueTest.passes_iff idx iri t false x).mpr (h x hc)
        | _ => rfl
    | true =>
      simp only [ite_true]
      constructor
      · intro h
        exact ⟨fun x hx => (ValueTest.passes_iff idx iri t true x).mp (h _ hx),
          fun v hv => by simpa using h _ hv⟩
      · rintro ⟨h, hv⟩ c hc
        cases c with
        | filled x => exact (ValueTest.passes_iff idx iri t true x).mpr (h x hc)
        | void v => exact absurd hc (hv v)
        | _ => rfl
  | .minCountOf n t, sure, _, cells, hnd => by
    simp only [Test.passes, Test.Reads]
    rw [decide_eq_true_iff]
    refine (le_length_filter_iff n cells _ hnd).trans
      (Count.atLeast_congr fun c => and_congr Iff.rfl ?_)
    cases c with
    | filled x => exact ValueTest.passes_iff idx iri t sure x
    | unknown u => simp
    | absent => simp
    | void v => cases sure <;> simp
  | .maxCountOf n t, sure, _, cells, hnd => by
    simp only [Test.passes, Test.Reads]
    rw [decide_eq_true_iff]
    refine (length_filter_le_iff n cells _ hnd).trans
      (Count.atMost_congr fun c => and_congr Iff.rfl ?_)
    cases c with
    | filled x => exact ValueTest.passes_iff idx iri t (!sure) x
    | unknown u => simp
    | absent => simp
    | void v => simp
  | .consistent, sure, _, cells, _ => by
    simp only [Test.passes, Test.Reads]
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.any_eq_true]
    refine not_congr (and_congr ?_ Iff.rfl)
    cases sure with
    | false =>
      simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨c, hc, h⟩
        cases c with
        | filled x => exact ⟨x, hc⟩
        | _ => simp [Slot.filled?] at h
      · rintro ⟨x, hx⟩
        exact ⟨_, hx, rfl⟩
    | true =>
      simp only [Bool.true_and, ite_true]
      constructor
      · rintro ⟨c, hc, h⟩
        cases c with
        | filled x => exact Or.inl ⟨x, hc⟩
        | void v => exact Or.inr ⟨v, hc⟩
        | _ => simp [Slot.filled?, Slot.void?] at h
      · rintro (⟨x, hx⟩ | ⟨v, hv⟩)
        · exact ⟨_, hx, rfl⟩
        · exact ⟨_, hv, rfl⟩
  | .equals p, sure, e, cells, _ => by
    simp only [Test.passes, Test.Reads, Index.frame]
    rw [Bool.and_eq_true, Bool.and_eq_true, noVoid_iff, List.all_eq_true, List.all_eq_true]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨h1, h2⟩ x
      exact ⟨fun hx => by simpa using h1 _ hx, fun hx => by simpa using h2 _ hx⟩
    · intro h
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · cases c with
        | filled x => simpa using (h x).mp hc
        | _ => rfl
      · cases c with
        | filled x => simpa using (h x).mpr hc
        | _ => rfl
  | .disjoint p, sure, e, cells, _ => by
    simp only [Test.passes, Test.Reads, Index.frame]
    rw [Bool.and_eq_true, noVoid_iff, List.all_eq_true]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro h x ⟨hx, hy⟩
      have := h _ hx
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this hy
    · intro h c hc
      cases c with
      | filled x => simpa using fun hy => h x ⟨hc, hy⟩
      | _ => rfl
  | .lessThan p, sure, e, cells, _ => by
    simp only [Test.passes, Test.Reads, Index.frame]
    rw [Bool.and_eq_true, noVoid_iff, eachPair_iff]
  | .lessThanOrEquals p, sure, e, cells, _ => by
    simp only [Test.passes, Test.Reads, Index.frame]
    rw [Bool.and_eq_true, noVoid_iff, eachPair_iff]
  | .not t, sure, e, cells, hnd => by
    simp only [Test.passes, Test.Reads]
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr (Test.passes_iff idx iri t (!sure) e cells hnd)

end

theorem Index.when_build {S : Schema} (g : Graph S) (iri : NodeId → IRI)
    (cond : Condition S.Class S.Property) (sure : Bool) (e : NodeId) :
    (Index.build g).when iri sure cond e = true ↔ g.When iri sure cond e := by
  induction cond generalizing sure with
  | always => simp [Index.when, Graph.When]
  | is c => simp [Index.when, Graph.When, Index.hasType_build]
  | some path t =>
    simp only [Index.when, Graph.When, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, h⟩
      cases c with
      | filled x =>
        refine ⟨x, (Index.mem_follow g path _ _).mp hc, ?_⟩
        rw [← Index.frame_build g iri]
        exact (ValueTest.passes_iff _ iri t sure x).mp h
      | _ => cases h
    · rintro ⟨x, hx, h⟩
      refine ⟨.filled x, (Index.mem_follow g path _ _).mpr hx, ?_⟩
      rw [← Index.frame_build g iri] at h
      exact (ValueTest.passes_iff _ iri t sure x).mpr h
  | not c ih =>
    rw [Index.when, Graph.When, Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr (ih (!sure))
  | and a b iha ihb => simp only [Index.when, Graph.When, Bool.and_eq_true, iha, ihb]
  | or a b iha ihb => simp only [Index.when, Graph.When, Bool.or_eq_true, iha, ihb]

theorem Test.verdict_not {S : Schema} (idx : Index S) (iri : NodeId → IRI)
    (t : Test S.Class S.Property) (e : Value NodeId) (cells : List Cell) (hnd : cells.Nodup) :
    Test.verdict idx iri (.not t) e cells = match Test.verdict idx iri t e cells with
      | .satisfied => .violated
      | .violated => .satisfied
      | .pending => .pending := by
  have hmono : Test.passes idx iri true t e cells = true →
      Test.passes idx iri false t e cells = true := fun h =>
    (Test.passes_iff idx iri t false e cells hnd).mpr
      (Test.reads_mono _ t e _ ((Test.passes_iff idx iri t true e cells hnd).mp h))
  simp only [Test.verdict, Test.passes, Bool.not_false, Bool.not_true, Bool.not_not]
  cases h1 : Test.passes idx iri true t e cells <;> cases h2 : Test.passes idx iri false t e cells <;>
    simp_all

theorem Test.judge_eq_none {S : Schema} (idx : Index S) (iri : NodeId → IRI)
    (t : Test S.Class S.Property) (e : Value NodeId) (cells : List Cell) (hnd : cells.Nodup) :
    Test.judge idx iri t e cells = none ↔ t.Holds (idx.frame iri) e (· ∈ cells) := by
  cases t with
  | stated =>
    simp only [Test.judge, Test.Holds, Test.Reads]
    split
    next h => simp_all
    next h =>
      simp only [List.isEmpty_iff] at h
      simp only [true_iff]
      exact List.exists_mem_of_ne_nil _ h
  | minCount n => rw [Test.judge, atLeast_eq_none]; exact le_length_filter_iff n cells _ hnd
  | maxCount n => rw [Test.judge, atMost_eq_none]; exact length_filter_le_iff n cells _ hnd
  | each t =>
    simp only [Test.judge, Test.Holds, Test.Reads, Bool.false_eq_true, ite_false]
    split
    next h =>
      rw [List.filterMap_eq_nil_iff] at h
      simp only [true_iff]
      intro x hx
      exact (ValueTest.passes_iff idx iri t false x).mp (by simpa using h _ hx)
    next h =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      apply h
      rw [List.filterMap_eq_nil_iff]
      intro c hc
      cases c with
      | filled x => simp [(ValueTest.passes_iff idx iri t false x).mpr (hall x hc)]
      | _ => rfl
  | minCountOf n t =>
    rw [Test.judge, atLeast_eq_none, Test.Holds, Test.Reads]
    refine (le_length_filter_iff n cells _ hnd).trans
      (Count.atLeast_congr fun c => and_congr Iff.rfl ?_)
    cases c with
    | filled x => exact ValueTest.passes_iff idx iri t false x
    | _ => simp [Slot.mayMatch]
  | maxCountOf n t =>
    rw [Test.judge, atMost_eq_none, Test.Holds, Test.Reads]
    refine (length_filter_le_iff n cells _ hnd).trans
      (Count.atMost_congr fun c => and_congr Iff.rfl ?_)
    cases c with
    | filled x => exact ValueTest.passes_iff idx iri t true x
    | _ => simp [Slot.passes]
  | consistent =>
    simp only [Test.judge, Test.Holds, Test.Reads, Bool.false_eq_true, ite_false]
    split
    next h =>
      simp only [Bool.or_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff,
        List.filterMap_eq_nil_iff] at h
      simp only [true_iff, not_and]
      rintro ⟨x, hx⟩ ⟨m, hm, hmk⟩
      rcases h with h | h
      · exact h m hm hmk
      · simpa [Slot.filled?] using h _ hx
    next h =>
      simp only [Bool.or_eq_true, not_or, List.isEmpty_iff] at h
      simp only [reduceCtorEq, false_iff, Classical.not_not]
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ h.1
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h.2
      exact ⟨⟨x, Slot.mem_filterMap_filled?.mp hx⟩, m, List.mem_filter.mp hm⟩
  | equals p =>
    simp only [Test.judge, Test.Holds, Test.Reads, Index.frame, Bool.false_eq_true,
      false_implies, and_true]
    split
    next h1 h2 =>
      simp only [true_iff]
      rw [List.filter_eq_nil_iff] at h1 h2
      intro x
      constructor
      · intro hx
        simpa [-List.mem_filterMap, Slot.mem_filterMap_filled?] using
          h1 x (Slot.mem_filterMap_filled?.mpr hx)
      · intro hy
        simpa [-List.mem_filterMap, Slot.mem_filterMap_filled?] using
          h2 x (Slot.mem_filterMap_filled?.mpr hy)
    next h =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      apply h
      · rw [List.filter_eq_nil_iff]
        intro x hx
        simp [-List.mem_filterMap, Slot.mem_filterMap_filled?,
          (hall x).mp (Slot.mem_filterMap_filled?.mp hx)]
      · rw [List.filter_eq_nil_iff]
        intro x hx
        simp [-List.mem_filterMap, Slot.mem_filterMap_filled?,
          (hall x).mpr (Slot.mem_filterMap_filled?.mp hx)]
  | disjoint p =>
    simp only [Test.judge, Test.Holds, Test.Reads, Index.frame, Bool.false_eq_true,
      false_implies, and_true]
    split
    next h =>
      simp only [true_iff]
      rintro x ⟨hx, hy⟩
      rw [List.filter_eq_nil_iff] at h
      exact h x (Slot.mem_filterMap_filled?.mpr hx)
        (by simpa using Slot.mem_filterMap_filled?.mpr hy)
    next h =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      apply h
      rw [List.filter_eq_nil_iff]
      intro x hx hy
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hy
      exact hall x ⟨Slot.mem_filterMap_filled?.mp hx, Slot.mem_filterMap_filled?.mp hy⟩
  | lessThan p | lessThanOrEquals p =>
    simp only [Test.judge, Test.Holds, Test.Reads, Index.frame, ordered_eq_none, Bool.false_eq_true,
      false_implies, and_true]
  | not t =>
    simp only [Test.judge, Test.Holds, Test.Reads, Bool.not_false]
    rw [← Test.passes_iff idx iri t true e cells hnd]
    cases Test.passes idx iri true t e cells <;> simp

theorem judge_eq_none {S : Schema} (g : Graph S) (iri : NodeId → IRI)
    (r : Rule S.Class S.Property) (e : NodeId) :
    judge (Index.build g) iri r e = none ↔ (g.Targets r.target e → g.Holds iri r e) := by
  have hreach : g.Reach r.path (.node e) = (· ∈ (Index.build g).follow r.path (.node e)) :=
    funext fun c => propext (Index.mem_follow g r.path (.node e) c).symm
  rw [judge, Graph.Holds, hreach, ← Index.frame_build g iri,
    ← Test.judge_eq_none _ _ _ _ _ (Index.nodup_follow _ _ _)]
  split
  next h =>
    rw [Bool.and_eq_true, Index.isTarget_build, Index.when_build] at h
    exact ⟨fun hn _ _ => hn, fun hn => hn h.1 h.2⟩
  next h =>
    rw [Bool.and_eq_true, Index.isTarget_build, Index.when_build] at h
    exact ⟨fun _ ht hw => absurd ⟨ht, hw⟩ h, fun _ => rfl⟩

theorem mem_bindingFailures {O : Ontology} (gs : Graphs O) (iri : NodeId → IRI)
    (b : Bind O) (e : NodeId) (l : Bool) :
    (e, l) ∈ bindingFailures (Index.build gs.base) gs iri b ↔
      ¬ gs.Binds iri b e ∧ l = (gs.aspects b.left).hasType e b.leftClass := by
  simp only [bindingFailures, List.mem_filterMap, Util.mem_dedup, Graph.members_contains,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Graphs.Binds, Graphs.Active, Graph.typed_iff]
  constructor
  · rintro ⟨e', hty, h⟩
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun hb => hc.1 (hb ⟨hty, (Index.when_build _ _ _ _ _).mp hc.2⟩), rfl⟩
    · cases h
  · rintro ⟨hn, rfl⟩
    have hty : ∃ c, gs.base.hasType e c = true :=
      Classical.byContradiction fun h => hn fun ha => absurd ha.1 h
    have hw : gs.base.When iri true b.when e :=
      Classical.byContradiction fun h => hn fun ha => absurd ha.2 h
    have hd : (gs.aspects b.left).hasType e b.leftClass ≠
        (gs.aspects b.right).hasType e b.rightClass :=
      fun heq => hn fun _ => heq
    refine ⟨e, hty, ?_⟩
    rw [ite_eq_left ⟨hd, (Index.when_build _ _ _ _ _).mpr hw⟩]

theorem not_mem_bindingFailures {O : Ontology} (gs : Graphs O) (iri : NodeId → IRI)
    (b : Bind O) (e : NodeId) :
    e ∉ (bindingFailures (Index.build gs.base) gs iri b).map (·.1) ↔ gs.Binds iri b e := by
  simp only [List.mem_map, not_exists, not_and]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (e, _) ((mem_bindingFailures gs iri b e _).mpr ⟨hn, rfl⟩) rfl
  · rintro hb ⟨e', l⟩ hm rfl
    exact ((mem_bindingFailures gs iri b e' l).mp hm).1 hb

end Check

theorem Ontology.mem_contexts (O : Ontology) (c : Context O.Aspect) : c ∈ O.contexts := by
  cases c with
  | base => simp [Ontology.contexts]
  | aspect a => simp [Ontology.contexts, O.aspects_complete a]

theorem voidFindings_shape {O : Ontology} {d : Dataset O} {c : Context O.Aspect} {f : Finding O}
    (h : f ∈ voidFindings d c) :
    ∃ e p voids values, f = Finding.voidWithValue c e p voids values := by
  simp only [voidFindings, voidFinding, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  exact ⟨_, _, _, _, rfl⟩

theorem mem_check_violations {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (r : Rule (O.schemaOf c).Class (O.schemaOf c).Property) (e : NodeId) :
    (∃ detail, Finding.rule c r e detail ∈ (check d).violations) ↔
      r ∈ (O.schemaOf c).allRules ∧ (d.view.get c).Targets r.target e ∧
        ¬ (d.view.get c).Holds d.iri r e := by
  simp only [check, Check.context, bindingFindings, List.flatMap_map, List.mem_append,
    List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_map, reduceCtorEq,
    and_false, exists_false, or_false]
  constructor
  · rintro ⟨detail, ⟨c', -, r', hr, e', -, detail', hj, hf⟩ | ⟨c', -, hm⟩⟩
    · cases hf
      have hn : ¬ ((d.view.get c).Targets r.target e → (d.view.get c).Holds d.iri r e) := by
        rw [← Check.judge_eq_none, hj]
        simp
      exact ⟨hr, Classical.byContradiction fun ht => hn fun h => absurd h ht,
        fun hh => hn fun _ => hh⟩
    · obtain ⟨_, _, _, _, h⟩ := voidFindings_shape hm
      cases h
  · rintro ⟨hr, ht, hn⟩
    obtain ⟨detail, hj⟩ := Option.ne_none_iff_exists'.mp
      fun h => hn ((Check.judge_eq_none _ _ _ _).mp h ht)
    exact ⟨detail, Or.inl ⟨c, Ontology.mem_contexts O c, r, hr, e,
      Check.Index.mem_candidates _ _ _ ht, detail, hj, rfl⟩⟩

theorem mem_check_void {O : Ontology} (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) :
    (∃ voids values, Finding.voidWithValue c e p voids values ∈ (check d).violations) ↔
      (e, p) ∈ (Check.Index.build (d.graphs.get c)).mixedSlots d.live := by
  constructor
  · rintro ⟨voids, values, hm⟩
    simp only [check, Check.context, bindingFindings, List.flatMap_map, List.mem_append,
      List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_map, reduceCtorEq,
      and_false, exists_false, false_or, or_false] at hm
    obtain ⟨c', -, hm⟩ := hm
    simp only [voidFindings, voidFinding, List.mem_map] at hm
    obtain ⟨⟨e', p'⟩, hs, h⟩ := hm
    simp only [Finding.voidWithValue.injEq] at h
    obtain ⟨rfl, rfl, hp, -, -⟩ := h
    cases hp
    exact hs
  · intro hs
    let cells := (Check.Index.build (d.graphs.get c)).cellsAt e p
    refine ⟨cells.filterMap Slot.void?, cells.filterMap Slot.filled?, ?_⟩
    simp only [check, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inr ⟨c, Ontology.mem_contexts O c,
      List.mem_map.mpr ⟨(e, p), hs, rfl⟩⟩))

theorem mem_check_event {O : Ontology} (d : Dataset O) (f : EventFinding) :
    Finding.event f ∈ (check d).violations ↔ f ∈ d.eventFindings := by
  simp only [check, Check.context, bindingFindings, List.flatMap_map, List.mem_append,
    List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_map,
    Finding.event.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, false_or,
    or_false]
  constructor
  · rintro (⟨_, -, hm⟩ | h)
    · obtain ⟨_, _, _, _, h⟩ := voidFindings_shape hm
      cases h
    · exact h
  · exact Or.inr

theorem mem_check_pending {O : Ontology} (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) (v : NodeId) :
    ({ context := c, entity := e, slot := p, void := v } : Pending O) ∈ (check d).pending ↔
      Slot.void v ∈ (d.view.get c).cells e p := by
  simp only [check, Check.context, List.flatMap_map, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c', -, e', -, ⟨p', v'⟩, hpv, hq⟩
    cases hq
    exact (Check.Index.mem_voids _ _ _ _).mp hpv
  · intro h
    exact ⟨c, Ontology.mem_contexts O c, e, Check.Index.mem_subjects_of_cell h, (p, v),
      (Check.Index.mem_voids _ _ _ _).mpr h, rfl⟩

theorem bindingFindings_eq_nil_iff {O : Ontology} (gs : Graphs O) (iri : NodeId → IRI) :
    bindingFindings gs iri = [] ↔ ∀ b ∈ O.bindings, ∀ e, gs.Binds iri b e := by
  simp only [bindingFindings, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
  constructor
  · intro h b hb e
    apply (Check.not_mem_bindingFailures gs iri b e).mp
    simp [h b hb]
  · intro h b hb
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨e, l⟩ hm
    exact ((Check.mem_bindingFailures gs iri b e l).mp hm).1 (h b hb e)

theorem mem_check_binding {O : Ontology} (d : Dataset O) (b : Bind O) (e : NodeId) (l : Bool) :
    Finding.binding b e l ∈ (check d).violations ↔
      b ∈ O.bindings ∧ ¬ d.view.Binds d.iri b e ∧
        l = (d.view.aspects b.left).hasType e b.leftClass := by
  simp only [check, Check.context, bindingFindings, List.flatMap_map, List.mem_append,
    List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_map, reduceCtorEq,
    and_false, exists_false, false_or, or_false]
  constructor
  · rintro (⟨_, -, hm⟩ | ⟨b', hb', ⟨e', l'⟩, hm, h⟩)
    · obtain ⟨_, _, _, _, h⟩ := voidFindings_shape hm
      cases h
    · cases h
      exact ⟨hb', (Check.mem_bindingFailures _ _ _ _ _).mp hm⟩
  · rintro ⟨hb, hm⟩
    exact Or.inr ⟨b, hb, (e, l), (Check.mem_bindingFailures _ _ _ _ _).mpr hm, rfl⟩

-- ANCHOR: check-sound
theorem check_sound {O : Ontology} (d : Dataset O) :
    (check d).violations = [] → d.Satisfies := by
  intro hv
  refine ⟨fun c r hr e ht => ?_, fun c e p v x hl hvoid hx => ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    obtain ⟨detail, hm⟩ := (mem_check_violations d c r e).2 ⟨hr, ht, hn⟩
    rw [hv] at hm
    cases hm
  · obtain ⟨voids, values, hm⟩ := (mem_check_void d c e p).2
      ((Check.Index.mem_mixedSlots _ _ e p).2 ⟨hl, ⟨v, hvoid⟩, ⟨x, hx⟩⟩)
    rw [hv] at hm
    cases hm
  · apply (d.eventFindings_eq_nil_iff).mp
    match hf : d.eventFindings with
    | [] => rfl
    | f :: _ =>
      have hm := (mem_check_event d f).mpr (by simp [hf])
      rw [hv] at hm
      cases hm
  · apply (bindingFindings_eq_nil_iff d.view d.iri).mp
    simp only [check, List.append_eq_nil_iff] at hv
    exact hv.2
-- ANCHOR_END: check-sound

theorem check_complete {O : Ontology} (d : Dataset O) :
    d.Satisfies → (check d).violations = [] := by
  intro hs
  match hv : (check d).violations with
  | [] => rfl
  | .rule c r e detail :: _ =>
    have hm : Finding.rule c r e detail ∈ (check d).violations := by simp [hv]
    obtain ⟨hr, ht, hn⟩ := (mem_check_violations d c r e).1 ⟨detail, hm⟩
    exact absurd (hs.rules c r hr e ht) hn
  | .voidWithValue c e p voids values :: _ =>
    obtain ⟨hl, ⟨v, hvoid⟩, ⟨x, hx⟩⟩ := (Check.Index.mem_mixedSlots _ _ e p).1
      ((mem_check_void d c e p).1 ⟨voids, values, by simp [hv]⟩)
    exact absurd hx (hs.voids c e p v x hl hvoid)
  | .event f :: _ =>
    have hm := (mem_check_event d f).1 (by simp [hv])
    rw [(d.eventFindings_eq_nil_iff).mpr hs.events] at hm
    cases hm
  | .binding b e l :: _ =>
    obtain ⟨hb, hn, -⟩ := (mem_check_binding d b e l).1 (by simp [hv])
    exact absurd (hs.bindings b hb e) hn

theorem check_settled {O : Ontology} (d : Dataset O) :
    (check d).violations = [] → (check d).pending = [] →
      d.Satisfies ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p := by
  intro hnv hnp
  refine ⟨check_sound d hnv, ?_⟩
  intro c e p v hmem
  have hm := (mem_check_pending d c e p v).2 hmem
  rw [hnp] at hm
  cases hm

end Leanonia
