import Leanonia
import Library
import Plant

set_option autoImplicit false

namespace Leanonia

def Path.propList {P : Type} : Path P → List P
  | .prop p => [p]
  | .inv p => [p]
  | .seq a b => a.propList ++ b.propList
  | .plus a => a.propList

def ValueTest.classList {C : Type} : ValueTest C → List C
  | .isA c => [c]
  | .fits (.entity c) => [c]
  | .not t => t.classList
  | .and a b => a.classList ++ b.classList
  | .or a b => a.classList ++ b.classList
  | _ => []

def ValueTest.readsIris {C : Type} : ValueTest C → Bool
  | .oneOf _ => true
  | .not t => t.readsIris
  | .and a b => a.readsIris || b.readsIris
  | .or a b => a.readsIris || b.readsIris
  | _ => false

def Condition.propList {C P : Type} : Condition C P → List P
  | .some path _ => path.propList
  | .not c => c.propList
  | .and a b => a.propList ++ b.propList
  | .or a b => a.propList ++ b.propList
  | _ => []

def Condition.classList {C P : Type} : Condition C P → List C
  | .is c => [c]
  | .some _ t => t.classList
  | .not c => c.classList
  | .and a b => a.classList ++ b.classList
  | .or a b => a.classList ++ b.classList
  | .always => []

def Condition.readsIris {C P : Type} : Condition C P → Bool
  | .some _ t => t.readsIris
  | .not c => c.readsIris
  | .and a b => a.readsIris || b.readsIris
  | .or a b => a.readsIris || b.readsIris
  | _ => false

def Target.propList {C P : Type} : Target C P → List P
  | .classes _ => []
  | .subjectsOf p => [p]

def Target.classList {C P : Type} : Target C P → List C
  | .classes cs => cs
  | .subjectsOf _ => []

def Test.valueTests {C : Type} : Test C → List (ValueTest C)
  | .each t | .minCountOf _ t | .maxCountOf _ t => [t]
  | _ => []

structure Reads (S : Schema) where
  properties : List S.Property
  classes : List S.Class
  iris : Bool

def Rule.reads {S : Schema} (r : Rule S.Class S.Property) : Reads S :=
  { properties := r.target.propList ++ r.path.propList ++ r.when.propList
    classes := r.target.classList ++ r.test.valueTests.flatMap ValueTest.classList ++ r.when.classList
    iris := r.test.valueTests.any ValueTest.readsIris || r.when.readsIris }

namespace Graph
variable {S : Schema}

def propRows (g : Graph S) (p : S.Property) : List (NodeId × Cell) :=
  g.facts.filterMap (fun f =>
      if f.prop == p then some (f.subject, f.slot.map id (S.range f.prop).encode) else none) ++
    g.misfits.filterMap (fun m => if m.prop == p then some (m.subject, Slot.filled m.value) else none)

def classRows (g : Graph S) (k : S.Class) : List NodeId :=
  g.types.filterMap fun (n, c) => if c == k then some n else none

end Graph

structure Changes (S : Schema) where
  properties : List S.Property
  classes : List S.Class
  names : Bool

def Graph.changes {S : Schema} (g g' : Graph S) (names : Bool) : Changes S :=
  { properties := S.properties.filter fun p => g.propRows p != g'.propRows p
    classes := S.classes.filter fun k => g.classRows k != g'.classRows k
    names }

def Reads.touches {S : Schema} (rd : Reads S) (ch : Changes S) : Bool :=
  rd.properties.any (ch.properties.contains ·) ||
    rd.classes.any (fun c => ch.classes.any (S.isSubclass · c)) || (rd.iris && ch.names)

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

end Graph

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

namespace Graph
variable {S : Schema}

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

end Graph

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
      (fun t x => ValueTest.test g.hasType iri t x) u = (fun t x => t.test g'.hasType iri' x) u := by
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

def Dataset.view_eq_viewFastStatement : Prop := @Dataset.view = @Dataset.viewFast

def Dataset.eventFindings_eq_fastStatement : Prop :=
  @Dataset.eventFindings = @Dataset.eventFindingsFast

def Slot.void? {Ref α : Type} : Slot Ref α → Option Ref
  | .void v => some v
  | _ => none

def Check.Index.mixedSlots {S : Schema} (idx : Check.Index S) (live : NodeId → Bool) :
    List (NodeId × S.Property) :=
  idx.subjects.flatMap fun e => ((idx.voids e).map (·.1)).eraseDups.filterMap fun p =>
    if ((idx.cellsAt e p).filterMap Slot.filled?).isEmpty || !live e then none else some (e, p)

theorem Check.Index.mem_mixedSlots {S : Schema} (g : Graph S) (live : NodeId → Bool)
    (e : NodeId) (p : S.Property) :
    (e, p) ∈ (Check.Index.build g).mixedSlots live ↔
      live e = true ∧ (∃ v, Slot.void v ∈ g.cells e p) ∧ ∃ x, Slot.filled x ∈ g.cells e p := by
  simp only [Check.Index.mixedSlots, List.mem_flatMap, List.mem_filterMap, List.mem_eraseDups,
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
        exact ⟨hl, ⟨v, (Check.Index.mem_voids g e' q v).mp hv⟩,
          ⟨y, (Check.Index.mem_cellsAt g e' q _).mp hcell⟩⟩
      | _ => cases hfy
  · rintro ⟨hl, ⟨v, hv⟩, ⟨x, hx⟩⟩
    refine ⟨e, Check.Index.mem_subjects_of_cell hv, p,
      ⟨(p, v), (Check.Index.mem_voids g e p v).mpr hv, rfl⟩, ?_⟩
    have hne : ((Check.Index.build g |>.cellsAt e p).filterMap Slot.filled?).isEmpty = false :=
      List.isEmpty_eq_false_iff_exists_mem.mpr
        ⟨x, List.mem_filterMap.mpr ⟨.filled x, (Check.Index.mem_cellsAt g e p _).mpr hx, rfl⟩⟩
    simp [hne, hl]

namespace M5

inductive Finding (O : Ontology) where
  | rule (context : Context O.Aspect)
      (rule : Rule (O.schemaOf context).Class (O.schemaOf context).Property)
      (entity : NodeId) (detail : Check.Detail)
  | voidWithValue (context : Context O.Aspect) (entity : NodeId)
      (property : (O.schemaOf context).Property) (voids : List NodeId)
      (values : List (Value NodeId))
  | event (finding : EventFinding)

def Finding.ofCheck {O : Ontology} : Leanonia.Finding O → Finding O
  | .rule c r e detail => .rule c r e detail

structure Result (O : Ontology) where
  violations : List (Finding O)
  pending : List (Pending O)
  entities : Nat

variable {O : Ontology}

def RulesHold (d : Dataset O) : Prop :=
  ∀ c, ∀ r ∈ (O.schemaOf c).allRules, (d.view.get c).Satisfies d.iri r

def VoidsAlone (d : Dataset O) : Prop :=
  ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property) (v : NodeId)
    (x : Value NodeId), d.live e = true → Slot.void v ∈ (d.graphs.get c).cells e p →
      Slot.filled x ∉ (d.graphs.get c).cells e p

structure Satisfies (d : Dataset O) : Prop where
  rules : RulesHold d
  voids : VoidsAlone d
  events : d.EventsHold

def voidFinding (c : Context O.Aspect) (idx : Check.Index (O.schemaOf c))
    (slot : NodeId × (O.schemaOf c).Property) : Finding O :=
  let cells := idx.cellsAt slot.1 slot.2
  .voidWithValue c slot.1 slot.2 (cells.filterMap Slot.void?) (cells.filterMap Slot.filled?)

def voidFindings (d : Dataset O) (c : Context O.Aspect) : List (Finding O) :=
  let idx := Check.Index.build (d.graphs.get c)
  (idx.mixedSlots d.live).map (voidFinding c idx)

def check (d : Dataset O) : Result O :=
  let base := Leanonia.check d
  { violations := base.violations.map Finding.ofCheck ++ O.contexts.flatMap (voidFindings d) ++
      d.eventFindings.map .event
    pending := base.pending
    entities := base.entities }

theorem voidFindings_shape {d : Dataset O} {c : Context O.Aspect} {f : Finding O}
    (h : f ∈ voidFindings d c) :
    ∃ e p voids values, f = Finding.voidWithValue c e p voids values := by
  simp only [voidFindings, voidFinding, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  exact ⟨_, _, _, _, rfl⟩

theorem ofCheck_eq_rule {f : Leanonia.Finding O} {c : Context O.Aspect}
    {r : Rule (O.schemaOf c).Class (O.schemaOf c).Property} {e : NodeId} {detail : Check.Detail} :
    Finding.ofCheck f = .rule c r e detail ↔ f = .rule c r e detail := by
  cases f
  simp only [Finding.ofCheck, Finding.rule.injEq, Leanonia.Finding.rule.injEq]

theorem mem_check_rule (d : Dataset O) (c : Context O.Aspect)
    (r : Rule (O.schemaOf c).Class (O.schemaOf c).Property) (e : NodeId) :
    (∃ detail, Finding.rule c r e detail ∈ (check d).violations) ↔
      r ∈ (O.schemaOf c).allRules ∧ (d.view.get c).Targets r.target e ∧
        ¬ (d.view.get c).Holds d.iri r e := by
  rw [← mem_check_violations d c r e]
  simp only [check, List.mem_append, List.mem_map, List.mem_flatMap, ofCheck_eq_rule,
    exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨detail, hm | ⟨c', -, hm⟩⟩
    · exact ⟨detail, hm⟩
    · obtain ⟨_, _, _, _, h⟩ := voidFindings_shape hm
      cases h
  · rintro ⟨detail, hm⟩
    exact ⟨detail, Or.inl hm⟩

theorem mem_check_void (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) :
    (∃ voids values, Finding.voidWithValue c e p voids values ∈ (check d).violations) ↔
      (e, p) ∈ (Check.Index.build (d.graphs.get c)).mixedSlots d.live := by
  constructor
  · rintro ⟨voids, values, hm⟩
    simp only [check, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with (⟨f, -, hf⟩ | ⟨c', -, hm⟩) | ⟨g, -, hg⟩
    · cases f
      simp [Finding.ofCheck] at hf
    · simp only [voidFindings, voidFinding, List.mem_map] at hm
      obtain ⟨⟨e', p'⟩, hs, h⟩ := hm
      simp only [Finding.voidWithValue.injEq] at h
      obtain ⟨rfl, rfl, hp, -, -⟩ := h
      cases hp
      exact hs
    · cases hg
  · intro hs
    let cells := (Check.Index.build (d.graphs.get c)).cellsAt e p
    refine ⟨cells.filterMap Slot.void?, cells.filterMap Slot.filled?, ?_⟩
    simp only [check, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨c, Ontology.mem_contexts O c, List.mem_map.mpr ⟨(e, p), hs, rfl⟩⟩)

theorem mem_check_event (d : Dataset O) (f : EventFinding) :
    Finding.event f ∈ (check d).violations ↔ f ∈ d.eventFindings := by
  simp only [check, List.mem_append, List.mem_map, List.mem_flatMap, Finding.event.injEq,
    exists_eq_right]
  constructor
  · rintro ((⟨g, -, hg⟩ | ⟨_, -, hvf⟩) | h)
    · cases g
      simp [Finding.ofCheck] at hg
    · obtain ⟨_, _, _, _, h⟩ := voidFindings_shape hvf
      cases h
    · exact h
  · exact Or.inr

theorem mem_check_pending (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) (v : NodeId) :
    ({ context := c, entity := e, slot := p, void := v } : Pending O) ∈ (check d).pending ↔
      Slot.void v ∈ (d.view.get c).cells e p :=
  Leanonia.mem_check_pending d c e p v

theorem check_sound (d : Dataset O) : (check d).violations = [] → Satisfies d := by
  intro hv
  refine ⟨fun c r hr e ht => ?_, fun c e p v x hl hvoid hx => ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    obtain ⟨detail, hm⟩ := (mem_check_rule d c r e).2 ⟨hr, ht, hn⟩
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

theorem check_complete (d : Dataset O) : Satisfies d → (check d).violations = [] := by
  intro hs
  match hv : (check d).violations with
  | [] => rfl
  | .rule c r e detail :: _ =>
    obtain ⟨hr, ht, hn⟩ := (mem_check_rule d c r e).1 ⟨detail, by simp [hv]⟩
    exact absurd (hs.rules c r hr e ht) hn
  | .voidWithValue c e p voids values :: _ =>
    obtain ⟨hl, ⟨v, hvoid⟩, ⟨x, hx⟩⟩ := (Check.Index.mem_mixedSlots _ _ e p).1
      ((mem_check_void d c e p).1 ⟨voids, values, by simp [hv]⟩)
    exact absurd hx (hs.voids c e p v x hl hvoid)
  | .event f :: _ =>
    have hm := (mem_check_event d f).1 (by simp [hv])
    rw [(d.eventFindings_eq_nil_iff).mpr hs.events] at hm
    cases hm

theorem check_settled (d : Dataset O) :
    (check d).violations = [] → (check d).pending = [] →
      Satisfies d ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p := by
  intro hnv hnp
  refine ⟨check_sound d hnv, fun c e p v hmem => ?_⟩
  have hm := (mem_check_pending d c e p v).2 hmem
  rw [hnp] at hm
  cases hm

end M5

namespace Statements

theorem ac09_check_sound :
    ∀ (O : Ontology) (d : Dataset O), (M5.check d).violations = [] → M5.Satisfies d :=
  fun _ d => M5.check_sound d

theorem ac09_check_complete :
    ∀ (O : Ontology) (d : Dataset O), M5.Satisfies d → (M5.check d).violations = [] :=
  fun _ d => M5.check_complete d

theorem ac09_check_settled :
    ∀ (O : Ontology) (d : Dataset O), (M5.check d).violations = [] → (M5.check d).pending = [] →
      M5.Satisfies d ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p :=
  fun _ d => M5.check_settled d

theorem rules_part_unchanged : ∀ (O : Ontology) (d : Dataset O), M5.RulesHold d ↔ d.Satisfies :=
  fun _ _ => Iff.rfl

end Statements

namespace M5
variable {O : Ontology}

structure LocalCheck (O : Ontology) where
  rules : List (Context O.Aspect × String)
  findings : List (Finding O)

def contextCheck (c : Context O.Aspect) (g g' : Graph (O.schemaOf c)) (iri iri' : NodeId → IRI)
    (names : Bool) : List String × List (Finding O) :=
  let selected := (O.schemaOf c).allRules.filter (·.reads.touches (g.changes g' names))
  let idx := Check.Index.build g
  let idx' := Check.Index.build g'
  (selected.map (·.name), idx'.subjects.flatMap fun e => selected.filterMap fun r =>
    match Check.judge idx' iri' r e with
    | some detail =>
      if (Check.judge idx iri r e).isNone then some (Finding.rule c r e detail) else none
    | none => none)

def newVoidFindings (d d' : Dataset O) (c : Context O.Aspect) : List (Finding O) :=
  let old := (Check.Index.build (d.graphs.get c)).mixedSlots d.live
  let idx' := Check.Index.build (d'.graphs.get c)
  ((idx'.mixedSlots d'.live).filter (!old.contains ·)).map (voidFinding c idx')

def localCheck (d d' : Dataset O) : LocalCheck O :=
  let before := d.view
  let after := d'.view
  let names := d.names != d'.names
  let parts := O.contexts.map fun c =>
    (c, contextCheck c (before.get c) (after.get c) d.iri d'.iri names)
  let old := d.eventFindings
  { rules := parts.flatMap fun part => part.2.1.map (part.1, ·)
    findings := parts.flatMap (·.2.2) ++ O.contexts.flatMap (newVoidFindings d d') ++
      (d'.eventFindings.filter fun f => !old.contains f).map Finding.event }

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

theorem newVoidFindings_sound (d d' : Dataset O) (c : Context O.Aspect) (hs : VoidsAlone d)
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

theorem iri_eq_of_names {d d' : Dataset O} (h : (d.names != d'.names) = false) :
    d.iri = d'.iri := by
  have hn : d.names = d'.names := by simpa using h
  funext n
  simp [Dataset.iri, hn]

theorem localCheck_sound (d d' : Dataset O) (hs : Satisfies d)
    (hf : (localCheck d d').findings = []) : Satisfies d' := by
  simp only [localCheck, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_map,
    forall_exists_index, and_imp, List.map_eq_nil_iff] at hf
  obtain ⟨⟨hparts, hvoids⟩, hevents⟩ := hf
  have hpart : ∀ c, (contextCheck c (d.view.get c) (d'.view.get c) d.iri d'.iri
      (d.names != d'.names)).2 = [] := fun c => hparts _ c (Ontology.mem_contexts O c) rfl
  have hold : d.eventFindings = [] := (d.eventFindings_eq_nil_iff).mpr hs.events
  refine ⟨fun c => ?_, fun c => ?_, ?_⟩
  · exact contextCheck_rules _ _ _ _ _ iri_eq_of_names (hs.rules c) (hpart c)
  · exact newVoidFindings_sound d d' c hs.voids (hvoids c (Ontology.mem_contexts O c))
  · apply (d'.eventFindings_eq_nil_iff).mp
    have hnone : ∀ f, f ∉ d'.eventFindings := by simpa [hold] using hevents
    exact List.eq_nil_iff_forall_not_mem.mpr hnone

inductive Step (O : Ontology) where
  | submit (action : Action O) (args : Args)
  | commit (event : IRI)
  | abort (event : IRI)

inductive Outcome (O : Ontology) where
  | accepted (after : Dataset O) (added : Records O) (checked : LocalCheck O)
  | rejected (tried : Dataset O) (added : Records O) (checked : LocalCheck O)
  | error (reasons : List String)

def Range.kind {S : Schema} : Range S.Class → String
  | .string | .text => "a string"
  | .boolean => "a boolean"
  | .integer => "an integer"
  | .decimal => "a decimal"
  | .date => "a date"
  | .quantity _ => "a quantity"
  | .entity c => s!"a {S.className c}"
  | .anyEntity => "an IRI"

def checkArgs (d : Dataset O) (a : Action O) (args : Args) : List String :=
  let names := a.params.map (·.1)
  let given := args.map (·.1)
  let current := d.view.base
  let isCurrent (i : IRI) (c : O.base.Class) : Bool := match d.find? i with
    | some n => current.hasType n c
    | none => false
  (args.filter (!names.contains ·.1)).map (fun arg =>
      s!"{a.name} has no argument {arg.1}; it takes {", ".intercalate names}") ++
    (Util.duplicates given).map (s!"argument {·} is given twice") ++
    (names.filter (!given.contains ·)).map (s!"missing argument {·}") ++
    a.params.filterMap fun (name, range) =>
      match args.lookup name with
      | none => none
      | some x =>
        if (range.decode x).isNone then some s!"argument {name} must be {Range.kind range}"
        else match range, x with
          | .entity c, .node i =>
            if isCurrent i c then none
            else some s!"argument {name}: {i.val} is not a {O.base.className c} in the current state"
          | _, _ => none

def Entry.subject? {S : Schema} : Entry S → Option IRI
  | .node s _ _ => some s
  | .accepts _ _ => none

def Entry.declaredVoid? {S : Schema} : Entry S → Option IRI
  | .accepts v _ => some v
  | .node _ _ _ => none

def Entry.heldVoids {S : Schema} : Entry S → List IRI
  | .node _ _ stmts => stmts.filterMap fun
    | .slot _ (.void v) => some v
    | .raw _ (.void v) => some v
    | _ => none
  | .accepts _ _ => []

def Entry.parts {S : Schema} (e : Entry S) : Option IRI × Option IRI × List IRI :=
  (Entry.subject? e, Entry.declaredVoid? e, Entry.heldVoids e)

def entryParts (r : Records O) : List (Option IRI × Option IRI × List IRI) :=
  r.base.map Entry.parts ++ O.aspects.flatMap fun a => (r.aspects a).map Entry.parts

def openVoids (d : Dataset O) : List IRI :=
  let view := d.view
  O.contexts.flatMap fun c => (view.get c).facts.filterMap fun f => match f.slot with
    | .void v => some (d.iri v)
    | _ => none

def structural (d : Dataset O) (r : Records O) : List String :=
  let isNew (i : IRI) := (d.find? i).isNone
  let current (i : IRI) := match d.find? i with
    | some n => d.live n
    | none => false
  let open_ := openVoids d
  let begun := r.events.flatMap (·.begins)
  let parts := entryParts r
  (if r.statuses.isEmpty then [] else ["an action records no statuses; commit and abort do"]) ++
    (if r.events.isEmpty then ["an action records at least one event"] else []) ++
    (r.events.filter (!isNew ·.id)).map (s!"event {·.id.val} already exists") ++
    (Util.duplicates (r.events.map (·.id))).map (s!"event {·.val} is recorded twice") ++
    (begun.filter (!isNew ·)).map (s!"{·.val} already exists; an event begins only new entities") ++
    (Util.duplicates begun).map (s!"{·.val} is begun twice") ++
    (r.events.flatMap fun ev => (ev.ends.filter (!current ·)).map
      (s!"{ev.id.val} ends {·.val}, which is not in the current state")) ++
    (r.events.flatMap fun ev => (ev.ends.filter (ev.begins.contains ·)).map
      (s!"{ev.id.val} begins and ends {·.val}")) ++
    (r.events.flatMap fun ev => (ev.fills.filter (!open_.contains ·.1)).map
      (s!"{ev.id.val} fills {·.1.val}, which is not an open void")) ++
    (parts.filterMap fun (s, _, _) => s.filter (!begun.contains ·)).map
      (s!"{·.val} is recorded without an event that begins it") ++
    (parts.filterMap fun (_, v, _) => v.filter (!isNew ·)).map
      (s!"{·.val} already exists; accepts declares only new voids") ++
    (parts.flatMap fun (_, _, vs) => vs.filter fun v => !isNew v && !open_.contains v).map
      (s!"{·.val} is not an open void")

def commitAll (r : Records O) : Records O :=
  { statuses := r.events.map fun ev => (ev.id, .committed) }

def submit (d : Dataset O) (a : Action O) (args : Args) : Outcome O :=
  match checkArgs d a args with
  | _ :: _ => .error (checkArgs d a args)
  | [] =>
    match a.run d args with
    | .error message => .error [s!"{a.name}: {message}"]
    | .ok r =>
      match structural d r with
      | _ :: _ => .error ((structural d r).map (s!"{a.name}: {·}"))
      | [] =>
        let pending := d.append r
        let hypothetical := pending.append (commitAll r)
        let condition := localCheck d hypothetical
        let kept := localCheck d pending
        let checked := { condition with findings := condition.findings ++ kept.findings }
        if checked.findings.isEmpty then .accepted pending r checked
        else .rejected hypothetical r checked

def settleProblem (d : Dataset O) (event : IRI) : Option String :=
  match d.find? event with
  | none => some s!"unknown event {event.val}"
  | some n =>
    if !d.events.any (·.id == n) then some s!"unknown event {event.val}"
    else if d.statuses.contains (n, .committed) then some s!"event {event.val} is already committed"
    else if d.statuses.contains (n, .aborted) then some s!"event {event.val} is already aborted"
    else none

def settle (d : Dataset O) (event : IRI) (status : Status) : Outcome O :=
  match settleProblem d event with
  | some message => .error [message]
  | none =>
    let r : Records O := { statuses := [(event, status)] }
    let after := d.append r
    let checked := localCheck d after
    if checked.findings.isEmpty then .accepted after r checked else .rejected after r checked

def _root_.Leanonia.Dataset.apply (d : Dataset O) : Step O → Outcome O
  | .submit a args => submit d a args
  | .commit event => settle d event .committed
  | .abort event => settle d event .aborted

theorem apply_accepted (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (h : d.apply step = .accepted d' r lc) :
    d' = d.append r ∧ (localCheck d d').findings = [] := by
  cases step with
  | submit a args =>
    simp only [Dataset.apply, submit] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i hempty
            simp only [Outcome.accepted.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hempty
            exact ⟨rfl, hempty.2⟩
          · cases h
  | commit event | abort event =>
    simp only [Dataset.apply] at h
    unfold settle at h
    split at h
    · cases h
    · simp only at h
      split at h
      · rename_i hempty
        simp only [Outcome.accepted.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨rfl, List.isEmpty_iff.mp hempty⟩
      · cases h

theorem apply_preserves (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : Satisfies d) (h : d.apply step = .accepted d' r lc) :
    Satisfies d' :=
  localCheck_sound d d' hs (apply_accepted d step d' r lc h).2

theorem apply_extends (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (h : d.apply step = .accepted d' r lc) :
    d' = d.append r ∧ d.Extends d' := by
  obtain ⟨rfl, -⟩ := apply_accepted d step d' r lc h
  exact ⟨rfl, d.append_extends r⟩

end M5

namespace Statements

theorem ac09_preservation :
    ∀ (O : Ontology) (d : Dataset O) (step : M5.Step O) (d' : Dataset O) (r : Records O)
      (lc : M5.LocalCheck O),
      M5.Satisfies d → d.apply step = .accepted d' r lc → M5.Satisfies d' :=
  fun _ d step d' r lc hs h => M5.apply_preserves d step d' r lc hs h

theorem ac09_local_check :
    ∀ (O : Ontology) (d d' : Dataset O),
      M5.Satisfies d → (M5.localCheck d d').findings = [] → M5.Satisfies d' :=
  fun _ d d' hs hf => M5.localCheck_sound d d' hs hf

example (O : Ontology) (d : Dataset O) (ev : NodeId) (h1 : (ev, Status.committed) ∈ d.statuses)
    (h2 : (ev, Status.aborted) ∈ d.statuses) : ¬ M5.Satisfies d :=
  fun h => h.events.statuses ev h1 h2

example (O : Ontology) (d : Dataset O) (v : NodeId) (h : 2 ≤ (d.committedFills v).length) :
    ¬ M5.Satisfies d :=
  fun hs => absurd (hs.events.fills v) (by omega)

example (O : Ontology) (d : Dataset O) (v : NodeId) (x : Value NodeId) (h1 : d.fillOf? v = some x)
    (h2 : d.admits v x = false) : ¬ M5.Satisfies d :=
  fun hs => by simp [hs.events.accepted v x h1] at h2

example (O : Ontology) (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) (v : NodeId) (x : Value NodeId) (hl : d.live e = true)
    (hv : Slot.void v ∈ (d.graphs.get c).cells e p)
    (hx : Slot.filled x ∈ (d.graphs.get c).cells e p) : ¬ M5.Satisfies d :=
  fun hs => hs.voids c e p v x hl hv hx

theorem ac06_prefix :
    ∀ (O : Ontology) (d : Dataset O) (step : M5.Step O) (d' : Dataset O) (r : Records O)
      (lc : M5.LocalCheck O),
      d.apply step = .accepted d' r lc → d' = d.append r ∧ d.Extends d' :=
  fun _ d step d' r lc h => M5.apply_extends d step d' r lc h

end Statements

namespace M5
variable {O : Ontology}

def fillReasons (d : Dataset O) (short : IRI → String) (v : NodeId) (x : Value NodeId) :
    List String :=
  let notCurrent := (x.refs.filter (!d.live ·)).map fun n =>
    s!"{short (d.iri n)} is not in the current state"
  let inContexts := O.contexts.flatMap fun c =>
    let g := d.graphs.get c
    let S := O.schemaOf c
    let accepted := (g.accepts.filter (·.1 == v)).filterMap fun (_, k) =>
      let ok := match x with
        | .node n => g.isA d.live n k
        | .lit _ => false
      if ok then none else some s!"accepts {S.className k} only"
    let holders := g.facts.filterMap fun f => match f.slot with
      | .void w =>
        if w == v && !g.fits d.live (S.range f.prop) x then
          some s!"{short (d.iri f.subject)} {S.propertyName f.prop} needs {Range.show S (S.range f.prop)}"
        else none
      | _ => none
    accepted ++ holders
  (notCurrent ++ inContexts).eraseDups

def rows (d : Dataset O) (findings : List (Finding O)) : List Row :=
  let short := Util.abbreviate O.prefixes
  let showValue (x : Value NodeId) := Value.show short (x.map d.iri)
  let (eventRank, eventContext) := contextLabel O none
  let eventRow (entity : NodeId) (ruleRank : Nat) (rule detail : String) : Row :=
    { contextRank := eventRank, context := eventContext, entity := d.iri entity, ruleRank, rule,
      detail }
  findings.map fun
    | .rule c r e detail =>
      let S := O.schemaOf c
      let evidence := detail.text S short d.iri r
      let (contextRank, context) := contextLabel O (some c)
      { contextRank, context, entity := d.iri e
        ruleRank := (S.allRules.findIdx? (·.name == r.name)).getD 0, rule := r.name
        detail := if r.message.isEmpty then evidence else s!"{r.message} ({evidence})" }
    | .voidWithValue c e p voids values =>
      let S := O.schemaOf c
      let (contextRank, context) := contextLabel O (some c)
      { contextRank, context, entity := d.iri e, ruleRank := S.allRules.length
        rule := s!"void({S.propertyName p})"
        detail := ", ".intercalate (voids.map fun v => s!"void {short (d.iri v)}") ++
          s!" together with {", ".intercalate (values.map showValue)}" }
    | .event (.conflicting ev) => eventRow ev 0 "status-conflict" "committed and aborted"
    | .event (.overfilled v) =>
      let fills := d.committedFills v
      eventRow v 1 "fill-conflict"
        (s!"{Util.plural fills.length "committed event fills" "committed events fill"} it: " ++
          ", ".intercalate (fills.map fun (ev, x) => s!"{short (d.iri ev)} ({showValue x})"))
    | .event (.refused v ev x) =>
      eventRow v 2 "fill-type"
        s!"{short (d.iri ev)} fills it with {showValue x}: {"; ".intercalate (fillReasons d short v x)}"

def report (d : Dataset O) (result : Result O) : Report :=
  { prefixes := O.prefixes
    contexts := O.contexts.map O.contextName
    entities := result.entities
    violations := rows d result.violations
    pending := result.pending.map fun p =>
      let S := O.schemaOf p.context
      let (contextRank, context) := contextLabel O (some p.context)
      { contextRank, context, entity := d.iri p.entity, void := d.iri p.void
        property := S.propertyIri p.slot, propertyName := S.propertyName p.slot } }

structure ChangeRow where
  contextRank : Nat
  context : String
  entity : IRI
  slotRank : Nat
  slot : String
  property : IRI
  before : List (Slot IRI (Value IRI))
  after : List (Slot IRI (Value IRI))

def showSlot (showIri : IRI → String) : Slot IRI (Value IRI) → String
  | .filled x => Value.show showIri x
  | .unknown _ => "unknown"
  | .absent => "absent"
  | .void v => s!"void {showIri v}"

def groupCells (rows : List (NodeId × Cell)) : Std.HashMap NodeId (List Cell) :=
  rows.foldl (fun m (e, c) => m.insert e (m.getD e [] ++ [c])) {}

def changes (d d' : Dataset O) : List ChangeRow :=
  let before := d.view
  let after := d'.view
  O.contexts.flatMap fun c =>
    let S := O.schemaOf c
    let g := before.get c
    let g' := after.get c
    let ch := g.changes g' false
    let (contextRank, context) := contextLabel O (some c)
    let typeNames (gr : Graph S) (e : NodeId) : List (Slot IRI (Value IRI)) :=
      ((gr.types.filter (·.1 == e)).map fun (_, k) => Slot.filled (Value.node (S.classIri k))).eraseDups
    let typed := Util.dedup (ch.classes.flatMap fun k => g.classRows k ++ g'.classRows k)
    let typeRows := typed.filterMap fun e =>
      let b := typeNames g e
      let a := typeNames g' e
      if b == a then none
      else some { contextRank, context, entity := d'.iri e, slotRank := 0, slot := "type"
                  property := Rdf.rdf "type", before := b, after := a }
    let propRows := ch.properties.flatMap fun p =>
      let rows := g.propRows p
      let rows' := g'.propRows p
      let m := groupCells rows
      let m' := groupCells rows'
      let subjects := Util.dedup (rows.map (·.1) ++ rows'.map (·.1))
      let rank := (S.properties.idxOf p) + 1
      subjects.filterMap fun e =>
        let b := (m.getD e []).eraseDups
        let a := (m'.getD e []).eraseDups
        if b == a then none
        else some { contextRank, context, entity := d'.iri e, slotRank := rank
                    slot := S.propertyName p, property := S.propertyIri p
                    before := b.map (·.map d.iri (·.map d.iri))
                    after := a.map (·.map d'.iri (·.map d'.iri)) }
    typeRows ++ propRows

def ChangeRow.order (a b : ChangeRow) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.entity.val b.entity.val).then
    (compare a.slotRank b.slotRank)

structure EventRow where
  event : IRI
  status : String
  fills : List (IRI × Value IRI)
  begins : List IRI
  ends : List IRI

structure StepReport where
  title : String
  name : String
  arguments : List (String × String)
  accepted : Bool
  rules : List (String × String)
  events : List EventRow
  changes : List ChangeRow
  reasons : List Row

def EventRow.ofRecord (status : String) (ev : Event IRI) : EventRow :=
  { event := ev.id, status, fills := ev.fills, begins := ev.begins, ends := ev.ends }

def eventRecord (d : Dataset O) (event : IRI) : Event IRI :=
  match d.find? event with
  | some n => match d.events.find? (·.id == n) with
    | some ev => ev.map d.iri
    | none => { id := event }
  | none => { id := event }

def stepReport (d : Dataset O) (title name : String) (arguments : List (String × String))
    (accepted : Bool) (after : Dataset O) (r : Records O) (lc : LocalCheck O) : StepReport :=
  let events := match r.statuses with
    | [] => r.events.map (EventRow.ofRecord (if accepted then "pending" else "rejected"))
    | settled => settled.map fun (ev, s) =>
      EventRow.ofRecord (if !accepted then "pending"
        else if s == .committed then "committed" else "aborted") (eventRecord d ev)
  { title, name, arguments, accepted, events
    rules := lc.rules.map fun (c, rule) => (O.contextName c, rule)
    changes := if accepted then (changes d after).mergeSort fun a b => a.order b != .gt else []
    reasons := if accepted then [] else (rows after lc.findings).mergeSort fun a b => a.order b != .gt }

structure StepSpec where
  name : String
  args : List (String × String) := []

def isArgument (token : String) : Bool :=
  match token.splitOn "=" with
  | name :: _ :: _ => !name.isEmpty && name.all fun ch => ch.isAlphanum || ch == '_' || ch == '-'
  | _ => false

def splitArgument (token : String) : String × String :=
  match token.splitOn "=" with
  | name :: rest => (name, "=".intercalate rest)
  | [] => (token, "")

def parseStep : List String → Except String (StepSpec × List String)
  | ["commit"] | ["abort"] => throw "commit and abort need an event IRI"
  | "commit" :: event :: rest => pure ({ name := "commit", args := [("event", event)] }, rest)
  | "abort" :: event :: rest => pure ({ name := "abort", args := [("event", event)] }, rest)
  | name :: rest =>
    if name.startsWith "--" || isArgument name then
      throw s!"run needs an action name, commit or abort before {name}"
    else pure ({ name, args := (rest.takeWhile isArgument).map splitArgument },
      rest.dropWhile isArgument)
  | [] => throw "run needs an action name, commit or abort"

def splitThen (tokens : List String) : List (List String) :=
  (tokens.foldl (fun (groups, current) t =>
      if t == "--then" then (groups ++ [current], []) else (groups, current ++ [t]))
    (([] : List (List String)), ([] : List String))) |> fun (groups, last) => groups ++ [last]

def parseRun (tokens : List String) : Except String (List StepSpec × CheckArgs) := do
  let groups := splitThen tokens
  let mut steps : Array StepSpec := #[]
  let mut rest : List String := []
  for g in groups do
    unless rest.isEmpty do
      throw s!"unexpected {rest.head!}; files and options come after the last step"
    let (step, more) ← parseStep g
    steps := steps.push step
    rest := more
  if let some t := rest.find? isArgument then
    throw s!"argument {t} comes after the files; give arguments right after the action name"
  let a ← CheckArgs.parse rest
  if a.strictVocabulary then throw "--strict-vocabulary belongs to check"
  return (steps.toList, a)

def expandIri (prefixes : List (String × String)) (text : String) : Option IRI :=
  match text.splitOn ":" with
  | pre :: rest@(_ :: _) =>
    match prefixes.lookup pre with
    | some ns => some ⟨ns ++ ":".intercalate rest⟩
    | none => if Rdf.hasScheme text then some ⟨text⟩ else none
  | _ => none

def parseValue (prefixes : List (String × String)) {C : Type} (name : String) (range : Range C)
    (text : String) : Except String (Value IRI) :=
  let bad (kind : String) : Except String (Value IRI) :=
    throw s!"argument {name}: \"{text}\" is not {kind}"
  match range with
  | .entity _ | .anyEntity => match expandIri prefixes text with
    | some i => pure (.node i)
    | none => bad "an IRI (use a declared prefix or an absolute IRI)"
  | .string | .text => pure (.lit (.string text))
  | .boolean => match Import.parseBoolean text with
    | some b => pure (.lit (.boolean b))
    | none => bad "a boolean"
  | .integer => match Import.parseInteger text with
    | some i => pure (.lit (.integer i))
    | none => bad "an integer"
  | .decimal => match Import.parseDecimal text with
    | some x => pure (.lit (.decimal x))
    | none => bad "a decimal"
  | .date => match Import.parseDate text with
    | some x => pure (.lit (.date x))
    | none => bad "a date (YYYY-MM-DD)"
  | .quantity units => match text.splitOn " " with
    | [number, unit] =>
      match Import.parseDecimal number, units.find? (·.localName == unit) with
      | some x, some u => pure (.lit (.quantity { value := x, unit := u }))
      | _, _ => bad s!"a quantity in {", ".intercalate (units.map IRI.localName)}"
    | _ => bad "a quantity (\"<number> <unit>\")"

def toStep (app : App O) (spec : StepSpec) :
    Except (List String) (Step O × List (String × String)) := do
  if spec.name == "commit" || spec.name == "abort" then
    let text := (spec.args.lookup "event").getD ""
    let some event := expandIri O.prefixes text
      | throw [s!"{spec.name}: \"{text}\" is not an IRI (use a declared prefix or an absolute IRI)"]
    return (if spec.name == "commit" then .commit event else .abort event, [("event", event.val)])
  let some action := app.actions.find? (·.name == spec.name)
    | throw [s!"unknown action {spec.name}; {O.name} has {", ".intercalate (app.actions.map (·.name))}"]
  let parsed := spec.args.map fun (k, v) => match action.params.lookup k with
    | some range => (parseValue O.prefixes k range v).map ((k, ·))
    | none => pure (k, Value.lit (.string v))
  match parsed.filterMap (fun | .error message => some message | .ok _ => none) with
  | [] =>
    let args := parsed.filterMap fun | .ok arg => some arg | .error _ => none
    return (.submit action args, args.map fun (k, v) => (k, Value.show (·.val) v))
  | problems => throw problems

structure RunState (O : Ontology) where
  data : Dataset O
  reports : Array StepReport := #[]
  stopped : Bool := false

def runStep (app : App O) (st : RunState O) (spec : StepSpec) :
    Except (List String) (RunState O) := do
  if st.stopped then return st
  let title := " ".intercalate (spec.name :: spec.args.map fun (k, v) =>
    if spec.name == "commit" || spec.name == "abort" then v else s!"{k}={v}")
  let (step, shown) ← toStep app spec
  match st.data.apply step with
  | .error reasons => throw reasons
  | .accepted after r lc =>
    let rep := stepReport st.data title spec.name shown true after r lc
    return { data := after, reports := st.reports.push rep }
  | .rejected tried r lc =>
    let rep := stepReport st.data title spec.name shown false tried r lc
    return { st with reports := st.reports.push rep, stopped := true }

def runTable (prefixes : List (String × String)) (reports : List StepReport) : String :=
  let short := Util.abbreviate prefixes
  let dash (items : List String) := if items.isEmpty then "-" else ", ".intercalate items
  let block (title : String) (header : List String) (rows : List (List String)) : List String :=
    s!"{title}: {Util.thousands rows.length}" ::
      if rows.isEmpty then [] else Util.columns (header :: rows)
  let lines := (reports.zipIdx.map fun (rep, i) =>
    let rules := match rep.rules with
      | [] => "checked: 0 rules"
      | rules =>
        let contexts := (rules.map (·.1)).eraseDups
        let perContext := contexts.map fun c =>
          s!"{c}: " ++ ", ".intercalate ((rules.filter (·.1 == c)).map (·.2))
        s!"checked: {Util.plural rules.length "rule" "rules"} ({"; ".intercalate perContext})"
    [s!"step {i + 1}: {rep.title}",
     s!"result: {if rep.accepted then "accepted" else "rejected"}", rules] ++
    block "events" ["event", "status", "fills", "begins", "ends"]
      (rep.events.map fun ev =>
        [short ev.event, ev.status,
         dash (ev.fills.map fun (v, x) => s!"{short v} := {Value.show short x}"),
         dash (ev.begins.map short), dash (ev.ends.map short)]) ++
    (if rep.accepted then
      block "changes" ["context", "entity", "slot", "before", "after"]
        (rep.changes.map fun ch =>
          [ch.context, short ch.entity, ch.slot, dash (ch.before.map (showSlot short)),
           dash (ch.after.map (showSlot short))])
    else
      block "reasons" ["context", "entity", "rule", "detail"]
        (rep.reasons.map fun r => [r.context, short r.entity, r.rule, r.detail]))).flatten
  let final := match reports.find? (!·.accepted) with
    | some _ => s!"run: rejected at step {(reports.findIdx (!·.accepted)) + 1} of {reports.length}"
    | none => s!"run: accepted, {Util.plural reports.length "step" "steps"}"
  "\n".intercalate (lines ++ [final]) ++ "\n"

def runJson (reports : List StepReport) : String :=
  let str := Util.jsonString
  let strings (items : List String) : String := "[" ++ ", ".intercalate (items.map str) ++ "]"
  let obj (fields : List (String × String)) := Util.jsonObject fields
  let list (items : List String) := "[" ++ ", ".intercalate items ++ "]"
  let step (rep : StepReport) : String :=
    "{\n    " ++ ",\n    ".intercalate [
      s!"\"step\": {str rep.name}",
      "\"arguments\": " ++
        list (rep.arguments.map fun (k, v) => obj [("name", str k), ("value", str v)]),
      s!"\"result\": {str (if rep.accepted then "accepted" else "rejected")}",
      "\"rules\": " ++ list (rep.rules.map fun (c, r) => obj [("context", str c), ("rule", str r)]),
      "\"events\": " ++ list (rep.events.map fun ev => obj [("event", str ev.event.val),
        ("status", str ev.status),
        ("fills", list (ev.fills.map fun (v, x) =>
          obj [("void", str v.val), ("value", str (Value.show (·.val) x))])),
        ("begins", strings (ev.begins.map (·.val))), ("ends", strings (ev.ends.map (·.val)))]),
      "\"changes\": " ++ list (rep.changes.map fun ch => obj [("context", str ch.context),
        ("entity", str ch.entity.val), ("property", str ch.property.val),
        ("before", strings (ch.before.map (showSlot (·.val)))),
        ("after", strings (ch.after.map (showSlot (·.val))))]),
      "\"reasons\": " ++ list (rep.reasons.map fun r => obj [("context", str r.context),
        ("entity", str r.entity.val), ("rule", str r.rule), ("detail", str r.detail)])] ++
    "\n  }"
  let result := if reports.all (·.accepted) then "accepted" else "rejected"
  "{\n  \"steps\": [\n  " ++ ",\n  ".intercalate (reports.map step) ++ "\n  ],\n" ++
    s!"  \"result\": {str result}\n" ++ "}\n"

def usage : String :=
  "usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] " ++
    "[--strict-vocabulary] | <exe> quads (<file> [--context <graph IRI>])... | " ++
    "<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], " ++
    "where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>"

def loadData (app : App O) (sources : List Import.Source) :
    IO (Except (List String) (Dataset O)) := do
  if sources.isEmpty then return .ok app.data.build
  match ← Import.read sources with
  | .error errors => return .error (errors.map (·.show))
  | .ok input => return .ok (Import.records O input).records.build

def runCommand (app : App O) (tokens : List String) : IO UInt32 := do
  match parseRun tokens with
  | .error message =>
    IO.eprintln message
    IO.eprintln usage
    return 2
  | .ok (steps, a) =>
    let unknown := unknownContexts O a.sources
    unless unknown.isEmpty do
      for message in unknown do IO.eprintln message
      return 2
    match ← loadData app a.sources with
    | .error errors =>
      for e in errors do IO.eprintln e
      return 2
    | .ok d =>
      match steps.foldlM (runStep app) { data := d } with
      | .error reasons =>
        for reason in reasons do IO.eprintln reason
        return 2
      | .ok st =>
        let reports := st.reports.toList
        IO.print (if a.json then runJson reports else runTable O.prefixes reports)
        return if reports.all (·.accepted) then 0 else 1

def checkCommand (app : App O) (a : CheckArgs) : IO UInt32 := do
  if a.sources.isEmpty then
    let d := app.data.build
    let rep := report d (check d)
    IO.print (if a.json then rep.json else rep.table)
    return rep.exitCode
  match ← Import.read a.sources with
  | .error errors =>
    for e in errors do IO.eprintln e.show
    return 2
  | .ok input =>
    let imported := Import.records O input
    let d := imported.records.build
    let rep := (report d (check d)).addImport imported a.strictVocabulary
    IO.print (if a.json then rep.json else rep.table)
    return rep.exitCode

def cli (O : Ontology) (app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems ++
    (app.actions.filter fun a => a.name == "commit" || a.name == "abort").map
      fun a => s!"action {a.name}: commit and abort are step words of run"
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  match args with
  | "run" :: tokens => runCommand app tokens
  | "check" :: rest =>
    match CheckArgs.parse rest with
    | .error message =>
      IO.eprintln message
      IO.eprintln usage
      return 2
    | .ok a =>
      let unknown := unknownContexts O a.sources
      unless unknown.isEmpty do
        for message in unknown do IO.eprintln message
        return 2
      if a.sources.isEmpty && a.strictVocabulary then
        IO.eprintln "--strict-vocabulary needs files: the Lean data has no unknown vocabulary"
        IO.eprintln usage
        return 2
      checkCommand app a
  | ["vocab"] | "quads" :: _ => Leanonia.cli O app args
  | _ =>
    IO.eprintln usage
    return 2

end M5

end Leanonia

namespace LibraryP
open Leanonia

abbrev ontology : Ontology := .single "library" Library.schema
  [("lib", "http://example.org/library#"), ("ex", "http://example.org/library/data#")]

def toLibrary (d : Dataset ontology) : Dataset Library.ontology :=
  { names := d.names, graphs := { base := d.graphs.base, aspects := fun a => nomatch a }
    events := d.events, statuses := d.statuses }

def ofLibrary (r : Records Library.ontology) : Records ontology :=
  { base := r.base, events := r.events, statuses := r.statuses }

def carry (a : Action Library.ontology) : Action ontology :=
  { name := a.name, params := a.params
    run := fun d args => (a.run (toLibrary d) args).map ofLibrary }

def records : Records ontology := ofLibrary Library.records
def beforeHandOver : Records ontology := ofLibrary Library.beforeHandOver
def app : App ontology := { data := records, actions := Library.app.actions.map carry }
def checkout : Action ontology := carry Library.checkout
def handOver : Action ontology := carry Library.handOver
def returnLoan : Action ontology := carry Library.returnLoan

end LibraryP

namespace Leanonia.M5.Usage
open Leanonia Leanonia.M5 LibraryP

def ex (s : String) : IRI := Library.ex s

def describe {O : Ontology} (d : Dataset O) (o : Outcome O) : String :=
  let short := Util.abbreviate O.prefixes
  match o with
  | .accepted after r lc =>
    let changed := (changes d after).mergeSort fun a b => a.order b != .gt
    s!"accepted: {r.events.length} events and {r.statuses.length} statuses appended; " ++
      s!"{lc.rules.length} of {(O.contexts.map fun c => (O.schemaOf c).allRules.length).sum} " ++
      "rules selected; changes:" ++ String.join (changed.map fun c =>
        s!"\n  {short c.entity} {c.slot} {c.before.map (showSlot short)} -> {c.after.map (showSlot short)}")
  | .rejected tried _ lc =>
    "rejected:" ++ String.join ((rows tried lc.findings).map fun r =>
      s!"\n  {r.context}  {short r.entity}  {r.rule}  {r.detail}")
  | .error reasons => "error:" ++ String.join (reasons.map ("\n  " ++ ·))

def afterOutcome {O : Ontology} (d : Dataset O) : Outcome O → Dataset O
  | .accepted after _ _ => after
  | _ => d

def library : Dataset LibraryP.ontology := LibraryP.records.build

def checkoutArgs : Args := [
  ("event", .node (ex "ev_checkout_3")), ("loan", .node (ex "loan_3")),
  ("member", .node (ex "alice")), ("item", .node (ex "book_2")),
  ("due", .lit (.date ⟨2026, 5, 1⟩))]

#eval IO.println (describe library (library.apply (.submit LibraryP.checkout checkoutArgs)))

def submitted : Dataset LibraryP.ontology :=
  afterOutcome library (library.apply (.submit LibraryP.checkout checkoutArgs))

#eval IO.println (describe submitted (submitted.apply (.commit (ex "ev_checkout_3"))))

#eval IO.println (describe submitted (submitted.apply (.abort (ex "ev_checkout_3"))))

def aborted : Dataset LibraryP.ontology :=
  afterOutcome submitted (submitted.apply (.abort (ex "ev_checkout_3")))

#eval IO.println (describe aborted (aborted.apply (.commit (ex "ev_checkout_3"))))

def twoLoans : Records LibraryP.ontology :=
  { LibraryP.records with
    base := LibraryP.records.base ++ ([
      node (ex "book_3") [.item] [has .title "Persuasion"],
      node (ex "book_4") [.item] [has .title "Middlemarch"],
      node (ex "loan_3") [.loan]
        [has .item (ex "book_3"), has .borrower (ex "alice"), has .dueDate ⟨2026, 5, 10⟩],
      node (ex "loan_4") [.loan]
        [has .item (ex "book_4"), has .borrower (ex "alice"), has .dueDate ⟨2026, 5, 20⟩]] :
      List (Entry Library.schema))
    events := LibraryP.records.events ++ [
      { id := ex "ev_checkout_3", begins := [ex "loan_3"] },
      { id := ex "ev_checkout_4", begins := [ex "loan_4"] }]
    statuses := LibraryP.records.statuses ++
      [(ex "ev_checkout_3", .committed), (ex "ev_checkout_4", .committed)] }

#eval IO.println (describe twoLoans.build (twoLoans.build.apply (.submit LibraryP.checkout [
  ("event", .node (ex "ev_checkout_5")), ("loan", .node (ex "loan_5")),
  ("member", .node (ex "alice")), ("item", .node (ex "book_2")),
  ("due", .lit (.date ⟨2026, 6, 1⟩))])))

def beforeHandOver : Dataset LibraryP.ontology := LibraryP.beforeHandOver.build

def handedOver : Dataset LibraryP.ontology :=
  afterOutcome beforeHandOver (beforeHandOver.apply (.submit LibraryP.handOver Library.handOverArgs))

#eval IO.println (describe handedOver (handedOver.apply (.commit (ex "ev_handover_2"))))

def returnArgs : Args := [("event", .node (ex "ev_return_2")), ("loan", .node (ex "loan_2"))]

def returned : Dataset LibraryP.ontology :=
  afterOutcome library (library.apply (.submit LibraryP.returnLoan returnArgs))

def returnCommitted : Dataset LibraryP.ontology :=
  afterOutcome returned (returned.apply (.commit (ex "ev_return_2")))

#eval IO.println (describe library (library.apply (.submit LibraryP.returnLoan returnArgs)))

#eval IO.println (describe returned (returned.apply (.commit (ex "ev_return_2"))))

def storedFacts (d : Dataset LibraryP.ontology) (n : NodeId) : Nat :=
  (d.graphs.base.facts.filter (·.subject == n)).length

#guard match library.find? (ex "loan_2") with
  | some n =>
    library.view.base.typesOf n == [.loan] && returnCommitted.view.base.typesOf n == [] &&
      returnCommitted.view.base.cells n .borrower == [] &&
      returnCommitted.graphs.base.typesOf n == [.loan] &&
      storedFacts returnCommitted n == storedFacts library n &&
      returnCommitted.events.length == library.events.length + 1 &&
      returnCommitted.statuses.length == library.statuses.length + 1
  | none => false

#eval IO.println (describe library (library.apply (.submit LibraryP.checkout [
  ("event", .node (ex "ev_checkout_3")), ("loan", .node (ex "loan_3")),
  ("member", .node (ex "book_1")), ("item", .node (ex "book_2"))])))

#eval IO.println (describe library (library.apply (.submit LibraryP.checkout
  (checkoutArgs.map fun (k, v) =>
    if k == "event" then (k, .node (ex "ev_reserve_1"))
    else if k == "loan" then (k, .node (ex "loan_2")) else (k, v)))))

def viewOf (d : Dataset LibraryP.ontology) : List (NodeId × Cell) :=
  ([.item, .borrower, .dueDate] : List Library.Property).flatMap fun p => d.view.base.propRows p

#guard (check library).violations.isEmpty &&
  match submitted.apply (.commit (ex "ev_checkout_3")) with
  | .accepted after _ lc =>
    (localCheck submitted after).findings.isEmpty && lc.rules.length == 11 &&
      viewOf submitted != viewOf after
  | _ => false

def small (base : List (Entry Library.schema)) (events : List (Event IRI))
    (statuses : List (IRI × Status)) : Dataset LibraryP.ontology :=
  ({ base, events, statuses } : Records LibraryP.ontology).build

def people : List (Entry Library.schema) := [
  node (ex "ann") [.member] [has .name "Ann"], node (ex "ben") [.member] [has .name "Ben"],
  node (ex "book_7") [.item] [has .title "Ulysses"],
  node (ex "book_11") [.item] [has .title "Beloved"],
  node (ex "book_12") [.item] [has .title "Ivanhoe"]]

def mixedEntries : List (Entry Library.schema) := [
  node (ex "loan_7") [.loan]
    [has .item (ex "book_7"), has .borrower (ex "ann"), void .borrower (ex "next_7"),
     has .dueDate ⟨2026, 9, 1⟩],
  node (ex "loan_11") [.loan]
    [has .item (ex "book_11"), has .borrower (ex "ann"), void .borrower (ex "next_11"),
     has .dueDate ⟨2026, 9, 1⟩],
  node (ex "loan_12") [.loan]
    [has .item (ex "book_12"), has .borrower (ex "ann"), void .borrower (ex "next_12"),
     has .dueDate ⟨2026, 9, 1⟩]]

def mixed : Dataset LibraryP.ontology := small (people ++ mixedEntries)
  [{ id := ex "ev_f", fills := [(ex "next_11", .node (ex "ben"))] },
   { id := ex "ev_g", ends := [ex "loan_12"] }]
  [(ex "ev_f", .committed), (ex "ev_g", .committed)]

#eval IO.print (report mixed (check mixed)).table

def overfilledEntries : List (Entry Library.schema) := [node (ex "loan_8") [.loan]
  [has .item (ex "book_7"), void .borrower (ex "next_8"), has .dueDate ⟨2026, 9, 1⟩]]

def overfilled : Dataset LibraryP.ontology := small (people ++ overfilledEntries)
  [{ id := ex "ev_a", fills := [(ex "next_8", .node (ex "ann"))] },
   { id := ex "ev_b", fills := [(ex "next_8", .node (ex "ben"))] }]
  [(ex "ev_a", .committed), (ex "ev_b", .committed)]

#eval IO.print (report overfilled (check overfilled)).table

def refusedEntries : List (Entry Library.schema) := [
  node (ex "carl") [.member] [has .name "Carl"],
  accepts (ex "next_9") [.member],
  node (ex "loan_9") [.loan]
    [has .item (ex "book_7"), void .borrower (ex "next_9"), void .dueDate (ex "due_9")],
  node (ex "loan_10") [.loan]
    [has .item (ex "book_11"), void .borrower (ex "next_10"), has .dueDate ⟨2026, 9, 1⟩]]

def refused : Dataset LibraryP.ontology := small (people ++ refusedEntries)
  [{ id := ex "ev_c", fills := [(ex "next_9", .node (ex "book_7"))] },
   { id := ex "ev_d", fills := [(ex "due_9", .lit (.string "next week"))] },
   { id := ex "ev_h", ends := [ex "carl"] },
   { id := ex "ev_k", fills := [(ex "next_10", .node (ex "carl"))] }]
  [(ex "ev_c", .committed), (ex "ev_d", .committed), (ex "ev_h", .committed),
   (ex "ev_k", .committed)]

#eval IO.print (report refused (check refused)).table

def conflictingEntries : List (Entry Library.schema) := [node (ex "loan_10") [.loan]
  [has .item (ex "book_7"), has .borrower (ex "ben"), has .dueDate ⟨2026, 9, 1⟩]]

def conflicting : Dataset LibraryP.ontology := small (people ++ conflictingEntries)
  [{ id := ex "ev_e", begins := [ex "loan_10"] }]
  [(ex "ev_e", .committed), (ex "ev_e", .aborted)]

#eval IO.print (report conflicting (check conflicting)).json

def committed : Dataset LibraryP.ontology :=
  afterOutcome submitted (submitted.apply (.commit (ex "ev_checkout_3")))

def sameView {O : Ontology} (d : Dataset O) : Bool :=
  let slow := d.view
  let fast := d.viewFast
  O.contexts.all fun c =>
    (O.schemaOf c).properties.all (fun p => (slow.get c).propRows p == (fast.get c).propRows p) &&
      (O.schemaOf c).classes.all fun k => (slow.get c).classRows k == (fast.get c).classRows k

#guard [library, submitted, committed, aborted, beforeHandOver, handedOver, returned,
  returnCommitted, twoLoans.build, mixed, overfilled, refused, conflicting].all fun d =>
    sameView d && d.eventFindings == d.eventFindingsFast

def samples (file : String) : String := "docs/design/m5-samples/" ++ file

def library' (args : List String) : IO UInt32 := M5.cli LibraryP.ontology LibraryP.app args

#eval library' ["run", "checkout", "event=ex:ev_checkout_3", "loan=ex:loan_3", "member=ex:alice",
  "item=ex:book_2", "due=2026-05-01", "--then", "commit", "ex:ev_checkout_3"]

#eval library' ["run", "checkout", "event=ex:ev_checkout_3", "loan=ex:loan_3", "member=ex:alice",
  "item=ex:book_2", "due=2026-05-01", "--then", "abort", "ex:ev_checkout_3"]

#eval library' ["run", "checkout", "event=ex:ev_checkout_5", "loan=ex:loan_5", "member=ex:alice",
  "item=ex:book_2", "due=2026-06-01", samples "ac06/data.ttl"]

#eval library' ["run", "handOver", "event=ex:ev_handover_2", "loan=ex:loan_2",
  "reservation=ex:reservation_1", "member=ex:bob", "due=2026-04-01",
  "--then", "commit", "ex:ev_handover_2", samples "ac06/data.ttl"]

#eval library' ["run", "checkout", "event=ex:ev_checkout_5", "loan=ex:loan_5", "member=ex:alice",
  "item=ex:book_2", "due=2026-06-01", samples "ac06/data.ttl", "--json"]

#eval library' ["run", "return", "event=ex:ev_return_2", "loan=ex:loan_2",
  "--then", "commit", "ex:ev_return_2"]

#eval library' ["run", "handOver", "event=ex:ev_a", "loan=ex:loan_a",
  "reservation=ex:reservation_1", "member=ex:bob", "due=2026-04-01",
  "--then", "handOver", "event=ex:ev_b", "loan=ex:loan_b", "reservation=ex:reservation_1",
  "member=ex:carol", "due=2026-04-02",
  "--then", "commit", "ex:ev_a", "--then", "commit", "ex:ev_b",
  samples "ac06/data.ttl"]

#eval library' ["run", "checkout", "event=ex:ev_checkout_3", "loan=ex:loan_3",
  "member=ex:book_1", "item=ex:book_2"]

#eval library' ["run", "checkout", "event=ex:ev_reserve_1", "loan=ex:loan_2", "member=ex:alice",
  "item=ex:book_2", "due=2026-05-01"]

#eval library' ["run", "checkout", "event=ex:ev_checkout_3", "loan=ex:loan_3", "member=alice",
  "item=ex:book_2", "due=May"]

#eval library' ["run", "lend", "member=ex:alice"]

#eval library' ["run", "commit", "ex:ev_reserve_2"]

#eval library' ["run", "checkout", "event=ex:ev_checkout_3", "loan=ex:loan_3", "member=ex:alice",
  "item=ex:book_2", "due=2026-05-01", "--commit"]

#eval library' ["run"]

#eval M5.cli Plant.ontology Plant.app ["check", samples "edge/02/data.ttl"]

#eval M5.cli Plant.ontology Plant.app ["check", samples "edge/03/data.ttl"]

#eval M5.cli Plant.ontology Plant.app ["check", samples "edge/04/data.ttl"]

end Leanonia.M5.Usage

#print axioms Leanonia.Statements.ac09_check_sound
#print axioms Leanonia.Statements.ac09_check_complete
#print axioms Leanonia.Statements.ac09_check_settled
#print axioms Leanonia.Statements.rules_part_unchanged
#print axioms Leanonia.Statements.ac09_preservation
#print axioms Leanonia.Statements.ac09_local_check
#print axioms Leanonia.Statements.ac06_prefix
#print axioms Leanonia.M5.localCheck_sound
#print axioms Leanonia.M5.contextCheck_rules
#print axioms Leanonia.M5.newVoidFindings_sound
#print axioms Leanonia.M5.apply_accepted
#print axioms Leanonia.M5.apply_preserves
#print axioms Leanonia.M5.apply_extends
#print axioms Leanonia.M5.check_sound
#print axioms Leanonia.M5.check_complete
#print axioms Leanonia.M5.check_settled
#print axioms Leanonia.M5.mem_check_void
#print axioms Leanonia.Check.Index.mem_mixedSlots
#print axioms Leanonia.Dataset.eventFindings_eq_nil_iff
#print axioms Leanonia.Graph.Satisfies_frame
#print axioms Leanonia.Graph.agree_of_not_touches
