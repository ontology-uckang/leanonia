import Leanonia.View

namespace Leanonia

namespace Dataset
variable {O : Ontology} (d : Dataset O)

def committedFills (v : NodeId) : List (NodeId × Value NodeId) :=
  ((d.events.filter (fun ev => d.isCommitted ev.id)).flatMap
      (fun ev => (ev.fills.filter (·.1 == v)).map (fun f => (ev.id, f.2)))).eraseDups

theorem fillOf?_eq (v : NodeId) :
    d.fillOf? v = match d.committedFills v with
      | [(_, x)] => some x
      | _ => none := rfl

def conflicting : List NodeId :=
  (d.statuses.filterMap fun (ev, s) =>
    if s == .committed && d.statuses.contains (ev, .aborted) then some ev else none).eraseDups

def filledVoids : List NodeId :=
  ((d.events.filter (fun ev => d.isCommitted ev.id)).flatMap (·.fills.map (·.1))).eraseDups

end Dataset

inductive EventFinding where
  | conflicting (event : NodeId)
  | overfilled (void : NodeId)
  | refused (void : NodeId) (event : NodeId) (value : Value NodeId)
  deriving DecidableEq, Repr

namespace Dataset
variable {O : Ontology} (d : Dataset O)

def eventFindings : List EventFinding :=
  d.conflicting.map .conflicting ++ d.filledVoids.filterMap fun v =>
    match d.committedFills v with
    | [] => none
    | [(ev, x)] => if d.admits v x then none else some (.refused v ev x)
    | _ => some (.overfilled v)

structure EventsHold : Prop where
  statuses : ∀ ev, (ev, Status.committed) ∈ d.statuses → (ev, Status.aborted) ∉ d.statuses
  fills : ∀ v, (d.committedFills v).length ≤ 1
  accepted : ∀ v x, d.fillOf? v = some x → d.admits v x = true

theorem mem_conflicting (ev : NodeId) :
    ev ∈ d.conflicting ↔
      (ev, Status.committed) ∈ d.statuses ∧ (ev, Status.aborted) ∈ d.statuses := by
  simp only [conflicting, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, s⟩, hmem, h⟩
    by_cases hs : s = .committed
    · subst hs
      by_cases ha : (e, Status.aborted) ∈ d.statuses
      · simp [ha] at h
        exact h ▸ ⟨hmem, ha⟩
      · simp [ha] at h
    · simp [hs] at h
  · rintro ⟨hc, ha⟩
    exact ⟨(ev, .committed), hc, by simp [ha]⟩

theorem mem_committedFills (v ev : NodeId) (x : Value NodeId) :
    (ev, x) ∈ d.committedFills v ↔
      ∃ e ∈ d.events, d.isCommitted e.id = true ∧ e.id = ev ∧ (v, x) ∈ e.fills := by
  simp only [committedFills, List.mem_eraseDups, List.mem_flatMap, List.mem_filter,
    List.mem_map, Prod.mk.injEq, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, hc⟩, ⟨w, y⟩, ⟨hf, rfl⟩, rfl, rfl⟩
    exact ⟨e, he, hc, rfl, hf⟩
  · rintro ⟨e, he, hc, rfl, hf⟩
    exact ⟨e, ⟨he, hc⟩, (v, x), ⟨hf, rfl⟩, rfl, rfl⟩

theorem mem_filledVoids (v : NodeId) : v ∈ d.filledVoids ↔ d.committedFills v ≠ [] := by
  constructor
  · intro h hnil
    simp only [filledVoids, List.mem_eraseDups, List.mem_flatMap, List.mem_filter,
      List.mem_map] at h
    obtain ⟨e, ⟨he, hc⟩, ⟨w, x⟩, hf, rfl⟩ := h
    have := (d.mem_committedFills w e.id x).mpr ⟨e, he, hc, rfl, hf⟩
    rw [hnil] at this
    cases this
  · intro h
    obtain ⟨⟨ev, x⟩, hm⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨e, he, hc, -, hf⟩ := (d.mem_committedFills v ev x).mp hm
    simp only [filledVoids, List.mem_eraseDups, List.mem_flatMap, List.mem_filter, List.mem_map]
    exact ⟨e, ⟨he, hc⟩, (v, x), hf, rfl⟩

theorem eventFindings_eq_nil_iff : d.eventFindings = [] ↔ d.EventsHold := by
  simp only [eventFindings, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filterMap_eq_nil_iff]
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨fun ev h1 h2 => ?_, fun v => ?_, fun v x hx => ?_⟩
    · have := (d.mem_conflicting ev).mpr ⟨h1, h2⟩
      rw [hc] at this
      cases this
    · match hf : d.committedFills v with
      | [] => simp
      | [_] => simp
      | a :: b :: rest =>
        have := hv v ((d.mem_filledVoids v).mpr (by simp [hf]))
        simp [hf] at this
    · rw [fillOf?_eq] at hx
      match hf : d.committedFills v with
      | [(ev, y)] =>
        rw [hf] at hx
        have hxy : y = x := Option.some.inj hx
        subst hxy
        simpa [hf] using hv v ((d.mem_filledVoids v).mpr (by simp [hf]))
      | [] => simp [hf] at hx
      | _ :: _ :: _ => simp [hf] at hx
  · intro h
    refine ⟨?_, fun v _ => ?_⟩
    · match hc : d.conflicting with
      | [] => rfl
      | ev :: _ =>
        have hm : ev ∈ d.conflicting := by simp [hc]
        obtain ⟨h1, h2⟩ := (d.mem_conflicting ev).mp hm
        exact absurd h2 (h.statuses ev h1)
    · match hf : d.committedFills v with
      | [] => rfl
      | [(ev, x)] =>
        have hx : d.fillOf? v = some x := by rw [fillOf?_eq, hf]
        simp [h.accepted v x hx]
      | a :: b :: rest =>
        have := h.fills v
        simp [hf] at this

end Dataset

end Leanonia
