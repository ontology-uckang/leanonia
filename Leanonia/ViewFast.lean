import Std.Data.HashMap
import Std.Data.HashSet
import Leanonia.Event

namespace Leanonia

namespace Util

def group {α κ : Type} [BEq κ] [Hashable κ] (rows : List α) (keys : α → List κ) :
    Std.HashMap κ (List α) :=
  rows.foldl (fun m a => (keys a).foldl (fun m k => m.insert k (a :: m.getD k [])) m) {}

def dedup {α : Type} [BEq α] [Hashable α] (l : List α) : List α :=
  (l.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, x :: out))
    ((∅ : Std.HashSet α), ([] : List α))).2.reverse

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

theorem group_getD {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (rows : List α)
    (key : α → κ) (k : κ) :
    (group rows fun a => [key a]).getD k [] = (rows.filter (key · == k)).reverse := by
  suffices ∀ (m : Std.HashMap κ (List α)),
      (rows.foldl (fun m a => [key a].foldl (fun m k => m.insert k (a :: m.getD k [])) m) m).getD
        k [] = (rows.filter (key · == k)).reverse ++ m.getD k [] by
    simpa [group] using this {}
  induction rows with
  | nil => intro m; simp
  | cons a rest ih =>
    intro m
    rw [List.foldl_cons, ih]
    by_cases h : key a = k
    · simp [h]
    · simp [h, Std.HashMap.getD_insert]

section Fresh
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
  {f : Std.HashSet α × List α → α → Std.HashSet α × List α}
  (hf : ∀ s new x, f (s, new) x = if s.contains x then (s, new) else (s.insert x, x :: new))
include hf

theorem contains_foldl_fresh (xs : List α) (s : Std.HashSet α) (new : List α) (y : α) :
    (xs.foldl f (s, new)).1.contains y = true ↔ s.contains y = true ∨ y ∈ xs := by
  induction xs generalizing s new with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, hf]
    by_cases hx : s.contains x = true
    · rw [ite_eq_left hx, ih]
      grind
    · rw [ite_eq_right hx, ih]
      grind

theorem mem_foldl_fresh (xs : List α) (s : Std.HashSet α) (new : List α) (y : α) :
    y ∈ (xs.foldl f (s, new)).2 ↔ y ∈ new ∨ (y ∈ xs ∧ s.contains y = false) := by
  induction xs generalizing s new with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, hf]
    by_cases hx : s.contains x = true
    · rw [ite_eq_left hx, ih]
      grind
    · rw [ite_eq_right hx, ih]
      grind

theorem nodup_foldl_fresh (xs : List α) (s : Std.HashSet α) (new : List α)
    (hs : ∀ y ∈ new, s.contains y = true) (hnew : new.Nodup) : (xs.foldl f (s, new)).2.Nodup := by
  induction xs generalizing s new with
  | nil => exact hnew
  | cons x xs ih =>
    rw [List.foldl_cons, hf]
    by_cases hx : s.contains x = true
    · rw [ite_eq_left hx]
      exact ih s new hs hnew
    · rw [ite_eq_right hx]
      apply ih
      · grind
      · grind

theorem foldl_fresh_spec {xs : List α} {s s' : Std.HashSet α} {fresh : List α}
    (h : xs.foldl f (s, []) = (s', fresh)) :
    (∀ y, s'.contains y = true ↔ s.contains y = true ∨ y ∈ xs) ∧
      (∀ y, y ∈ fresh ↔ y ∈ xs ∧ s.contains y = false) ∧ fresh.Nodup := by
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · simpa [h] using contains_foldl_fresh hf xs s [] y
  · simpa [h] using mem_foldl_fresh hf xs s [] y
  · simpa [h] using nodup_foldl_fresh hf xs s [] (by simp) List.nodup_nil

theorem foldl_fresh_eq (xs : List α) (s : Std.HashSet α) (new : List α) :
    (xs.foldl f (s, new)).2.reverse = new.reverse ++ (xs.filter (!s.contains ·)).eraseDups := by
  induction xs generalizing s new with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, hf]
    by_cases hx : s.contains x = true
    · rw [ite_eq_left hx, ih]
      simp [hx]
    · rw [ite_eq_right hx, ih]
      simp only [List.reverse_cons, List.filter_cons, hx, Bool.not_false, ite_true,
        List.eraseDups_cons, List.filter_filter, List.append_assoc, List.singleton_append]
      congr 3
      apply List.filter_congr
      intro y _
      rw [Std.HashSet.contains_insert]
      grind

end Fresh

theorem mem_dedup {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) (a : α) :
    a ∈ dedup l ↔ a ∈ l := by
  rw [dedup, List.mem_reverse, mem_foldl_fresh (fun _ _ _ => rfl)]
  simp

theorem nodup_dedup {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) :
    (dedup l).Nodup := by
  rw [dedup]
  exact (nodup_foldl_fresh (fun _ _ _ => rfl) l ∅ [] (by simp) List.nodup_nil).perm
    (List.reverse_perm _).symm

theorem dedup_eq_eraseDups {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) :
    dedup l = l.eraseDups := by
  rw [dedup, foldl_fresh_eq (fun _ _ _ => rfl), List.filter_eq_self.mpr (by simp)]
  simp

end Util

structure EventIndex where
  begun : Std.HashSet NodeId
  begunCommitted : Std.HashSet NodeId
  ended : Std.HashSet NodeId
  aborted : Std.HashSet NodeId
  filledVoids : List NodeId
  fills : Std.HashMap NodeId (List (NodeId × NodeId × Value NodeId))

def EventIndex.build {O : Ontology} (d : Dataset O) : EventIndex :=
  let ids (s : Status) := Std.HashSet.ofList (d.statuses.filterMap fun (e, s') =>
    if s' == s then some e else none)
  let committedIds := ids .committed
  let abortedIds := ids .aborted
  let committed := d.events.filter fun ev =>
    committedIds.contains ev.id && !abortedIds.contains ev.id
  { begun := Std.HashSet.ofList (d.events.flatMap (·.begins))
    begunCommitted := Std.HashSet.ofList (committed.flatMap (·.begins))
    ended := Std.HashSet.ofList (committed.flatMap (·.ends))
    aborted := abortedIds
    filledVoids := Util.dedup (committed.flatMap (·.fills.map (·.1)))
    fills := Util.group (committed.flatMap fun ev => ev.fills.map fun f => (f.1, ev.id, f.2))
      fun row => [row.1] }

namespace EventIndex
variable (ix : EventIndex)

def live (e : NodeId) : Bool :=
  (!ix.begun.contains e || ix.begunCommitted.contains e) && !ix.ended.contains e

def committedFills (v : NodeId) : List (NodeId × Value NodeId) :=
  ((ix.fills.getD v []).reverse.map fun row => row.2).eraseDups

end EventIndex

structure VoidIndex (S : Schema) where
  accepts : Std.HashMap NodeId (List (NodeId × S.Class))
  ranges : Std.HashMap NodeId (List (NodeId × Range S.Class))
  types : Std.HashMap NodeId (List (NodeId × S.Class))

def VoidIndex.build {S : Schema} (g : Graph S) : VoidIndex S :=
  { accepts := Util.group g.accepts fun row => [row.1]
    ranges := Util.group (g.facts.filterMap fun f => match f.slot with
        | .void w => some (w, S.range f.prop)
        | _ => none) fun row => [row.1]
    types := Util.group g.types fun row => [row.1] }

namespace VoidIndex
variable {S : Schema} (vi : VoidIndex S)

def isA (live : NodeId → Bool) (n : NodeId) (c : S.Class) : Bool :=
  live n && (vi.types.getD n []).any fun row => S.isSubclass row.2 c

def admits (live : NodeId → Bool) (v : NodeId) (x : Value NodeId) : Bool :=
  (vi.accepts.getD v []).all (fun row => match x with
      | .node n => vi.isA live n row.2
      | .lit _ => false) &&
    (vi.ranges.getD v []).all fun row => Range.fits (vi.isA live) row.2 x

end VoidIndex

namespace Dataset
variable {O : Ontology} (d : Dataset O)

def acceptedFills (ix : EventIndex) : Std.HashMap NodeId (Value NodeId) :=
  let candidates := ix.filledVoids.filterMap fun v => match ix.committedFills v with
    | [(_, x)] => some (v, x)
    | _ => none
  let refused := Std.HashSet.ofList (O.contexts.flatMap fun c =>
    let vi := VoidIndex.build (d.graphs.get c)
    (candidates.filter fun (v, x) => !vi.admits ix.live v x).map (·.1))
  Std.HashMap.ofList (candidates.filter fun (v, x) => x.refs.all ix.live && !refused.contains v)

def viewFast : Graphs O :=
  let ix := EventIndex.build d
  let accepted := d.acceptedFills ix
  let fill (v : NodeId) : Option (Value NodeId) := accepted.get? v
  { base := d.graphs.base.resolve ix.live fill
    aspects := fun a => (d.graphs.aspects a).resolve ix.live fill }

def eventFindingsFast : List EventFinding :=
  let ix := EventIndex.build d
  let accepted := d.acceptedFills ix
  let conflicting := (d.statuses.filterMap fun (ev, s) =>
    if s == .committed && ix.aborted.contains ev then some ev else none).eraseDups
  conflicting.map .conflicting ++ ix.filledVoids.filterMap fun v =>
    match ix.committedFills v with
    | [] => none
    | [(ev, x)] => if accepted.contains v then none else some (.refused v ev x)
    | _ => some (.overfilled v)

end Dataset

namespace EventIndex
variable {O : Ontology} (d : Dataset O)

theorem contains_ids (s : Status) (n : NodeId) :
    (d.statuses.filterMap fun x => if x.2 == s then some x.1 else none).contains n =
      d.statuses.contains (n, s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, s'⟩, hm, h⟩
    by_cases hs : s' = s
    · subst hs
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact hm
    · simp [hs] at h
  · intro h
    exact ⟨(n, s), h, by simp⟩

theorem aborted_contains (n : NodeId) :
    (EventIndex.build d).aborted.contains n = d.statuses.contains (n, .aborted) := by
  simp only [EventIndex.build, Std.HashSet.contains_ofList, contains_ids]

theorem live_eq : (EventIndex.build d).live = d.live := by
  funext e
  simp only [EventIndex.live, EventIndex.build, Std.HashSet.contains_ofList, contains_ids,
    Dataset.live, Dataset.isCommitted]
  congr 1
  · congr 1
    · apply Bool.eq_iff_iff.mpr
      simp [List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_flatMap]
    · apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_filter, List.any_eq_true,
        Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
      constructor
      · rintro ⟨ev, ⟨hev, hc⟩, hb⟩
        exact ⟨ev, ⟨hev, hb⟩, hc⟩
      · rintro ⟨ev, ⟨hev, hb⟩, hc⟩
        exact ⟨ev, ⟨hev, hc⟩, hb⟩
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_filter, List.any_eq_true,
      Bool.and_eq_true]
    constructor
    · rintro ⟨ev, ⟨hev, hc⟩, he⟩
      exact ⟨ev, hev, he, hc⟩
    · rintro ⟨ev, hev, he, hc⟩
      exact ⟨ev, ⟨hev, hc⟩, he⟩

theorem committedFills_eq : (EventIndex.build d).committedFills = d.committedFills := by
  funext v
  simp only [EventIndex.committedFills, EventIndex.build, Util.group_getD, List.reverse_reverse,
    Std.HashSet.contains_ofList, contains_ids, Dataset.committedFills, Dataset.isCommitted]
  congr 1
  simp [List.filter_flatMap, List.filter_map, List.map_flatMap, Function.comp_def]

theorem filledVoids_eq : (EventIndex.build d).filledVoids = d.filledVoids := by
  simp only [EventIndex.build, Std.HashSet.contains_ofList, contains_ids, Util.dedup_eq_eraseDups,
    Dataset.filledVoids, Dataset.isCommitted]

end EventIndex

namespace VoidIndex
variable {S : Schema} (g : Graph S) (live : NodeId → Bool)

theorem isA_eq : (VoidIndex.build g).isA live = g.isA live := by
  funext n c
  simp [VoidIndex.isA, VoidIndex.build, Util.group_getD, Graph.isA, Graph.typesOf]

theorem admits_eq (v : NodeId) (x : Value NodeId) :
    (VoidIndex.build g).admits live v x = g.admits live v x := by
  simp only [VoidIndex.admits, isA_eq]
  simp only [VoidIndex.build, Util.group_getD, Graph.admits, Graph.fits]
  congr 1
  · simp only [List.all_reverse]
    apply List.all_congr rfl
    intro row
    cases x <;> rfl
  · simp only [List.all_reverse, List.all_filter, List.all_filterMap]
    apply List.all_congr rfl
    intro f
    rcases f with ⟨s, p, slot⟩
    cases slot <;> rfl

end VoidIndex

namespace Dataset
variable {O : Ontology} (d : Dataset O)

theorem acceptedFills_get? : (d.acceptedFills (EventIndex.build d)).get? = d.acceptedFill := by
  funext v
  unfold acceptedFills
  extract_lets cands refused
  have hcands : ∀ w y, (w, y) ∈ cands ↔ ∃ ev, d.committedFills w = [(ev, y)] := by
    intro w y
    simp only [cands, List.mem_filterMap, EventIndex.filledVoids_eq, EventIndex.committedFills_eq]
    constructor
    · rintro ⟨w', -, h⟩
      split at h
      · rename_i ev x hf
        cases h
        exact ⟨ev, hf⟩
      · cases h
    · rintro ⟨ev, hf⟩
      exact ⟨w, (d.mem_filledVoids w).mpr (by simp [hf]), by simp [hf]⟩
  have hnodup : cands.Pairwise (fun a b => (a.1 == b.1) = false) := by
    have hnd : (EventIndex.build d).filledVoids.Nodup := Util.nodup_dedup _
    apply hnd.filterMap
    intro a a' hne b hb b' hb'
    split at hb <;> split at hb' <;> cases hb <;> cases hb'
    simpa using hne
  have hrefused : ∀ w y, (w, y) ∈ cands → (refused.contains w = true ↔
      ∃ c ∈ O.contexts, (d.graphs.get c).admits d.live w y = false) := by
    intro w y hy
    simp only [refused, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap,
      List.mem_map, List.mem_filter, VoidIndex.admits_eq, EventIndex.live_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨c, hc, ⟨w', y'⟩, ⟨hy', ha⟩, rfl⟩
      obtain ⟨ev, hf⟩ := (hcands w' y).mp hy
      obtain ⟨ev', hf'⟩ := (hcands w' y').mp hy'
      rw [hf] at hf'
      cases hf'
      exact ⟨c, hc, ha⟩
    · rintro ⟨c, hc, ha⟩
      exact ⟨c, hc, (w, y), ⟨hy, ha⟩, rfl⟩
  have hadmits : ∀ y, (v, y) ∈ cands →
      (d.admits v y = true ↔ y.refs.all d.live = true ∧ refused.contains v = false) := by
    intro y hy
    simp only [Dataset.admits, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hl, ha⟩
      refine ⟨hl, ?_⟩
      cases hc : refused.contains v
      · rfl
      · obtain ⟨c, hc', ha'⟩ := (hrefused v y hy).mp hc
        rw [ha c hc'] at ha'
        cases ha'
    · rintro ⟨hl, hr⟩
      refine ⟨hl, fun c hc => ?_⟩
      cases ha : (d.graphs.get c).admits d.live v y
      · have := (hrefused v y hy).mpr ⟨c, hc, ha⟩
        rw [hr] at this
        cases this
      · rfl
  simp only [Dataset.acceptedFill, fillOf?_eq, Std.HashMap.get?_eq_getElem?]
  by_cases hk : ∃ y, (v, y) ∈ cands ∧ d.admits v y = true
  · obtain ⟨y, hy, ha⟩ := hk
    obtain ⟨ev, hf⟩ := (hcands v y).mp hy
    obtain ⟨hl, hr⟩ := (hadmits y hy).mp ha
    rw [Std.HashMap.getElem?_ofList_of_mem BEq.rfl (hnodup.filter _)
      (List.mem_filter.mpr ⟨hy, by simp [hl, hr, EventIndex.live_eq]⟩), hf,
      Option.filter_some_pos ha]
  · rw [Std.HashMap.getElem?_ofList_of_contains_eq_false]
    · split
      · rename_i ev y hf
        have hy := (hcands v y).mpr ⟨ev, hf⟩
        rw [Option.filter_some_neg (Bool.eq_false_iff.mpr fun ha => hk ⟨y, hy, ha⟩)]
      · rfl
    · simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map, List.mem_filter]
      rintro ⟨⟨w, y⟩, ⟨hy, hp⟩, hw⟩
      simp only at hw hp
      subst hw
      rw [EventIndex.live_eq, Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact hk ⟨y, hy, (hadmits y hy).mpr hp⟩

@[csimp] theorem view_eq_viewFast : @Dataset.view = @Dataset.viewFast := by
  funext O d
  simp only [Dataset.view, Dataset.viewFast, EventIndex.live_eq, acceptedFills_get?]

@[csimp] theorem eventFindings_eq_fast : @Dataset.eventFindings = @Dataset.eventFindingsFast := by
  funext O d
  simp only [Dataset.eventFindings, Dataset.eventFindingsFast, Dataset.conflicting,
    EventIndex.aborted_contains, EventIndex.filledVoids_eq, EventIndex.committedFills_eq]
  congr 2
  funext v
  match hf : d.committedFills v with
  | [] => rfl
  | [(ev, x)] =>
    have hc : (d.acceptedFills (EventIndex.build d)).contains v = d.admits v x := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?,
        acceptedFills_get?, acceptedFill, fillOf?_eq, hf, Option.filter_some]
      cases d.admits v x <;> rfl
    simp only [hc]
  | _ :: _ :: _ => rfl

def committedFillsFast (v : NodeId) : List (NodeId × Value NodeId) :=
  (EventIndex.build d).committedFills v

@[csimp] theorem committedFills_eq_fast : @Dataset.committedFills = @Dataset.committedFillsFast := by
  funext O d v
  simp only [Dataset.committedFillsFast, EventIndex.committedFills_eq]

end Dataset

end Leanonia
