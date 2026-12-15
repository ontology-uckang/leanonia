import Leanonia
import Plant
import Library
import Caffeine

namespace M9
open Leanonia

namespace Query

inductive Term where
  | var (name : String)
  | node (iri : IRI)
  | lit (l : Literal)
  deriving DecidableEq, Repr

inductive Atom (S : Schema) where
  | path (subject : Term) (path : Path S.Property) (object : Term)
  | isA (subject : Term) (cls : S.Class)

def Atom.fact {S : Schema} (subject : Term) (p : S.Property) (object : Term) : Atom S :=
  .path subject (.prop p) object

def Term.vars : Term → List String
  | .var x => [x]
  | _ => []

def Term.iris : Term → List IRI
  | .node i => [i]
  | _ => []

def Atom.vars {S : Schema} : Atom S → List String
  | .path s _ o => s.vars ++ o.vars
  | .isA t _ => t.vars

def Atom.iris {S : Schema} : Atom S → List IRI
  | .path s _ o => s.iris ++ o.iris
  | .isA t _ => t.iris

end Query

structure Query (O : Ontology) where
  name : String
  context : Context O.Aspect
  select : List String
  pattern : List (Query.Atom (O.schemaOf context))
  selected : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars := by decide

namespace Query

abbrev Assignment := String → Option (Value NodeId)

def Term.value? (find : IRI → Option NodeId) (σ : Assignment) : Term → Option (Value NodeId)
  | .var x => σ x
  | .node i => (find i).map .node
  | .lit l => some (.lit l)

end Query

def _root_.Leanonia.Graph.Sat {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (σ : Query.Assignment) : Query.Atom S → Prop
  | .path s p o => ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧
      g.Reach p v (.filled w)
  | .isA t c => ∃ n, t.value? find σ = some (.node n) ∧ g.hasType n c = true

def _root_.Leanonia.Graph.Answers {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String) (row : List (Value NodeId)) : Prop :=
  ∃ σ : Query.Assignment, (∀ a ∈ pattern, g.Sat find σ a) ∧ select.mapM σ = some row

def Query.Answers {O : Ontology} (q : Query O) (d : Dataset O) (row : List (Value IRI)) :
    Prop :=
  ∃ r, (d.view.get q.context).Answers d.find? q.pattern q.select r ∧
    row = r.map (Value.map d.iri)

namespace Query

abbrev Solution := List (String × Value NodeId)

def Solution.assignment (β : Solution) : Assignment := fun x => β.lookup x

def Term.bind (find : IRI → Option NodeId) (β : Solution) (t : Term) (v : Value NodeId) :
    Option Solution :=
  match t.value? find β.assignment with
  | some u => if u = v then some β else none
  | none => match t with
    | .var x => some ((x, v) :: β)
    | _ => none

def starts {S : Schema} (idx : Check.Index S) : List (Value NodeId) :=
  Util.dedup (idx.subjects.map .node ++ idx.holders.keys)

def ends {S : Schema} (idx : Check.Index S) (p : Path S.Property) (v : Value NodeId) :
    List (Value NodeId × Value NodeId) :=
  (idx.follow p v).filterMap fun c => c.filled?.map (v, ·)

def pairs {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution)
    (s : Term) (p : Path S.Property) (o : Term) : List (Value NodeId × Value NodeId) :=
  match s.value? find β.assignment, o.value? find β.assignment with
  | some v, _ => ends idx p v
  | none, some w => (ends idx p.reverse w).map fun (w, v) => (v, w)
  | none, none => (starts idx).flatMap (ends idx p)

def members {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution)
    (t : Term) (c : S.Class) : List (Value NodeId) :=
  let candidates := match t.value? find β.assignment with
    | some v => [v]
    | none => idx.subjects.map .node
  candidates.filter fun
    | .node n => idx.hasType n c
    | .lit _ => false

def step {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution) :
    Atom S → List Solution
  | .path s p o => (pairs idx find β s p o).filterMap fun (v, w) =>
      (s.bind find β v).bind (o.bind find · w)
  | .isA t c => (members idx find β t c).filterMap (t.bind find β)

def solve {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) :
    List (Atom S) → Solution → List Solution
  | [], β => [β]
  | a :: rest, β => (step idx find β a).flatMap (solve idx find rest)

end Query

def _root_.Leanonia.Graph.rows {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String) : List (List (Value NodeId)) :=
  (Query.solve (Check.Index.build g) find pattern []).filterMap fun β =>
    select.mapM β.assignment

def Query.finder {O : Ontology} (q : Query O) (d : Dataset O) : IRI → Option NodeId :=
  let table := (q.pattern.flatMap Query.Atom.iris).map fun i => (i, d.find? i)
  fun i => (table.lookup i).getD (d.find? i)

def Query.run {O : Ontology} (q : Query O) (d : Dataset O) : List (List (Value IRI)) :=
  Util.dedup (((d.view.get q.context).rows (q.finder d) q.pattern q.select).map
    (·.map (Value.map d.iri)))

def _root_.Leanonia.Util.csvQuote (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

def _root_.Leanonia.Util.csvField (s : String) : String :=
  if s.any (fun ch => ch == ',' || ch == '"' || ch == '\n' || ch == '\r') then Util.csvQuote s
  else s

def _root_.Leanonia.Literal.csv : Literal → String
  | .string s => Util.csvQuote s
  | .langString s l => Util.csvQuote s ++ "@" ++ l
  | .boolean b => toString b
  | .integer i => toString i
  | .decimal d => toString d
  | .date d => toString d
  | .quantity q => s!"{q.value} {q.unit.val}"
  | .raw lexical datatype => Util.csvQuote lexical ++ "^^" ++ datatype.val
  | l@(.rawQuantity _ _) => Util.csvQuote l.show

def _root_.Leanonia.Value.csv : Value IRI → String
  | .node i => Util.csvField i.val
  | .lit l => l.csv

def Query.line (row : List (Value IRI)) : String := ",".intercalate (row.map Value.csv)

def Query.lines {O : Ontology} (q : Query O) (d : Dataset O) : List String :=
  (Util.dedup ((q.run d).map Query.line)).mergeSort fun a b => compare a b != .gt

def Query.csv {O : Ontology} (q : Query O) (d : Dataset O) : String :=
  "\n".intercalate (",".intercalate (q.select.map Util.csvField) :: q.lines d) ++ "\n"

end M9

namespace M9
open Leanonia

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
    obtain ⟨v, w, hs, ho, hr⟩ := ha
    exact ⟨v, w, Query.Term.value?_mono h hs, Query.Term.value?_mono h ho, hr⟩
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
  | prop _ => cases hp
  | inv _ => cases hp
  | seq _ _ => cases hp
  | plusOne h =>
    cases hp
    subst hc
    exact .plusMore h (.plusOne h2)
  | plusMore h h' _ ih =>
    cases hp
    exact .plusMore h (ih rfl hc)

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
  | plusOne _ ih => exact .plusOne (ih hc)
  | plusMore _ _ ih1 ih2 => exact Graph.Reach.plus_snoc (ih2 hc) (ih1 rfl)

theorem Path.reverse_reverse {P : Type} (p : Path P) : p.reverse.reverse = p := by
  induction p with
  | prop _ => rfl
  | inv _ => rfl
  | seq a b iha ihb => simp [Path.reverse, iha, ihb]
  | plus a ih => simp [Path.reverse, ih]

theorem Graph.reach_reverse_iff {S : Schema} {g : Graph S} {p : Path S.Property}
    {v w : Value NodeId} : g.Reach p.reverse w (.filled v) ↔ g.Reach p v (.filled w) := by
  constructor
  · intro h
    have := Graph.Reach.reverse h
    rwa [Path.reverse_reverse] at this
  · exact Graph.Reach.reverse

theorem Query.mem_starts {S : Schema} {g : Graph S} {p : Path S.Property} {v : Value NodeId}
    {c : Cell} (h : g.Reach p v c) : v ∈ Query.starts (Check.Index.build g) := by
  rw [Query.starts, Util.mem_dedup]
  induction h with
  | prop hc =>
    exact List.mem_append_left _ (List.mem_map_of_mem (Check.Index.mem_subjects_of_cell hc))
  | inv hc =>
    exact List.mem_append_right _
      (Std.HashMap.mem_keys.mpr (Check.Index.mem_holders_of_cell hc))
  | seq _ _ ih _ => exact ih
  | plusOne _ ih => exact ih
  | plusMore _ _ ih _ => exact ih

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
  · obtain ⟨rfl, hr⟩ := (Query.mem_ends g p _ v w).mp h
    exact hr
  · simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨w', v', hm, h1, h2⟩ := h
    subst h1 h2
    obtain ⟨rfl, hr⟩ := (Query.mem_ends g p.reverse _ w' v').mp hm
    exact Graph.reach_reverse_iff.mp hr
  · obtain ⟨u, -, hm⟩ := List.mem_flatMap.mp h
    have ⟨hv, hr⟩ := (Query.mem_ends g p u v w).mp hm
    subst hv
    exact hr

theorem Query.pairs_complete {S : Schema} {g : Graph S} {find : IRI → Option NodeId}
    {β : Query.Solution} {σ : Query.Assignment} {s o : Query.Term} {p : Path S.Property}
    {v w : Value NodeId} (hβ : Query.Extends β.assignment σ) (hs : s.value? find σ = some v)
    (ho : o.value? find σ = some w) (hr : g.Reach p v (.filled w)) :
    (v, w) ∈ Query.pairs (Check.Index.build g) find β s p o := by
  unfold Query.pairs
  split
  · rename_i v' hv'
    have := Query.Term.value?_mono hβ hv'
    rw [hs] at this
    cases this
    exact (Query.mem_ends g p v v w).mpr ⟨rfl, hr⟩
  · rename_i w' _ hw'
    have := Query.Term.value?_mono hβ hw'
    rw [ho] at this
    cases this
    exact List.mem_map.mpr
      ⟨(w, v), (Query.mem_ends g p.reverse w w v).mpr ⟨rfl, Graph.reach_reverse_iff.mpr hr⟩,
        rfl⟩
  · exact List.mem_flatMap.mpr ⟨v, Query.mem_starts hr, (Query.mem_ends g p v v w).mpr ⟨rfl, hr⟩⟩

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
    exact ⟨e1.trans e2, v, w, Query.Term.value?_mono e2 hs, ho, Query.pairs_sound hvw⟩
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
    obtain ⟨v, w, hs, ho, hr⟩ := ha
    obtain ⟨β1, h1, e1⟩ := Query.Term.bind_complete hβ hs
    obtain ⟨β2, h2, e2⟩ := Query.Term.bind_complete e1 ho
    refine ⟨β2, List.mem_filterMap.mpr ⟨(v, w), Query.pairs_complete hβ hs ho hr,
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

end M9

namespace M9
open Leanonia

def Query.Term.show : Query.Term → String
  | .var x => "?" ++ x
  | .node i => "<" ++ i.val ++ ">"
  | .lit l => l.show

def Query.Atom.show (S : Schema) : Query.Atom S → String
  | .path s p o => s!"{s.show} {Path.show S p} {o.show}"
  | .isA t c => s!"{t.show} a {S.className c}"

def Query.Atom.isPath {S : Schema} : Query.Atom S → Bool
  | .path _ (.prop _) _ => false
  | .path _ _ _ => true
  | .isA _ _ => false

def Query.show {O : Ontology} (q : Query O) : String :=
  " . ".intercalate (q.pattern.map (Query.Atom.show (O.schemaOf q.context)))

def Query.kind {O : Ontology} (q : Query O) : String :=
  if q.pattern.any Query.Atom.isPath then "path" else "pattern"

structure App (O : Ontology) where
  data : Records O := {}
  actions : List (Action O) := []
  queries : List (Query O) := []

def queryProblems {O : Ontology} (queries : List (Query O)) : List String :=
  let names := queries.map (·.name)
  (Util.duplicates names).map (s!"duplicate query name {·}") ++
  (names.filter fun n => !Util.isFragmentSafe n || n.all Char.isDigit).map
    (s!"query name is empty, not IRI-safe or a number: {·}")

def queryList {O : Ontology} (queries : List (Query O)) : String :=
  let entries := queries.zipIdx.map fun (q, i) =>
    s!"  {i + 1}  {q.name}  {O.contextName q.context}  {q.kind}  {", ".intercalate q.select}\n" ++
    s!"     {q.show}\n"
  s!"queries: {queries.length}\n" ++ String.join entries

def findQuery {O : Ontology} (queries : List (Query O)) (key : String) : Option (Query O) :=
  match key.toNat? with
  | some k => if k = 0 then none else queries[k - 1]?
  | none => queries.find? (·.name == key)

def queryCommand {O : Ontology} (app : App O) (key : String) (sources : List Import.Source) :
    IO UInt32 := do
  let some q := findQuery app.queries key
    | IO.eprintln (s!"unknown query {key}; {O.name} has " ++ ", ".intercalate
        (app.queries.zipIdx.map fun (q, i) => s!"{i + 1} {q.name}"))
      return 2
  let unknown := unknownContexts O sources
  unless unknown.isEmpty do
    for message in unknown do IO.eprintln message
    return 2
  match ← loadData { data := app.data : Leanonia.App O } sources with
  | .error errors =>
    for e in errors do IO.eprintln e
    return 2
  | .ok d =>
    IO.print (q.csv d)
    return 0

def usage : String :=
  "usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] " ++
    "[--strict-vocabulary] | <exe> classify [<file> [--context <graph IRI>]]... [--json] | " ++
    "<exe> query [<query name or number> [<file> [--context <graph IRI>]]...] | " ++
    "<exe> quads (<file> [--context <graph IRI>])... | " ++
    "<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], " ++
    "where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>"

def cli (O : Ontology) (app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems ++
    (app.actions.filter fun a => a.name == "commit" || a.name == "abort").map
      (fun a => s!"action {a.name}: commit and abort are step words of run") ++
    queryProblems app.queries
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  let usageError (message : String) : IO UInt32 := do
    unless message.isEmpty do IO.eprintln message
    IO.eprintln M9.usage
    return 2
  let base : Leanonia.App O := { data := app.data, actions := app.actions }
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | "run" :: tokens => runCommand base tokens
  | ["query"] =>
    IO.print (queryList app.queries)
    return 0
  | "query" :: key :: rest =>
    match CheckArgs.parse rest with
    | .error message => usageError message
    | .ok { strictVocabulary := true, .. } => usageError "--strict-vocabulary belongs to check"
    | .ok { json := true, .. } => usageError ""
    | .ok a => queryCommand app key a.sources
  | command :: rest =>
    match CheckArgs.parse rest with
    | .error message => usageError message
    | .ok a =>
      let unknown := unknownContexts O a.sources
      unless unknown.isEmpty do
        for message in unknown do IO.eprintln message
        return 2
      match command, a with
      | "check", { sources := [], json, strictVocabulary := false } => runCheck base json
      | "check", { sources := [], .. } =>
        usageError "--strict-vocabulary needs files: the Lean data has no unknown vocabulary"
      | "check", _ => checkFiles O a
      | "classify", { strictVocabulary := false, .. } => classifyCommand base a
      | "classify", _ => usageError "--strict-vocabulary belongs to check"
      | "quads", { sources := sources@(_ :: _), json := false, strictVocabulary := false } =>
        printQuads sources
      | _, _ => usageError ""
  | [] => usageError ""

end M9

namespace Library
open Leanonia M9

def currentLoans : M9.Query ontology where
  name := "current-loans"
  context := .base
  select := ["loan", "name", "title", "due"]
  pattern := [
    .isA (.var "loan") .loan,
    .fact (.var "loan") .borrower (.var "member"),
    .fact (.var "member") .name (.var "name"),
    .fact (.var "loan") .item (.var "item"),
    .fact (.var "item") .title (.var "title"),
    .fact (.var "loan") .dueDate (.var "due") ]

def reservations : M9.Query ontology where
  name := "reservations"
  context := .base
  select := ["reservation", "title", "reservedBy", "recipient"]
  pattern := [
    .isA (.var "reservation") .reservation,
    .fact (.var "reservation") .item (.var "item"),
    .fact (.var "item") .title (.var "title"),
    .fact (.var "reservation") .reservedBy (.var "member"),
    .fact (.var "member") .name (.var "reservedBy"),
    .fact (.var "reservation") .recipient (.var "next"),
    .fact (.var "next") .name (.var "recipient") ]

def borrowedTitles : M9.Query ontology where
  name := "borrowed-titles"
  context := .base
  select := ["member", "name", "title"]
  pattern := [
    .fact (.var "member") .name (.var "name"),
    .path (.var "member") (.seq (.inv .borrower) (.seq (.prop .item) (.prop .title)))
      (.var "title") ]

def queryApp : M9.App ontology :=
  { data := records, actions := app.actions,
    queries := [currentLoans, reservations, borrowedTitles] }

end Library

namespace Caffeine
open Leanonia M9

def datumValues : M9.Query ontology where
  name := "datum-values"
  context := .base
  select := ["datum", "label", "value"]
  pattern := [
    .isA (.var "datum") .datum,
    .fact (.var "datum") .measurementValue (.var "value"),
    .fact (.var "datum") .label (.var "label") ]

def regularLineage : M9.Query ontology where
  name := "regular-lineage"
  context := .base
  select := ["input", "label"]
  pattern := [
    .path (.node (ex "d_massfrac_regular")) (.plus (.seq (.inv .hasOutput) (.prop .hasInput)))
      (.var "input"),
    .fact (.var "input") .label (.var "label") ]

def queryApp : M9.App ontology :=
  { data := records, queries := [datumValues, regularLineage] }

end Caffeine

namespace PlantM9
open Leanonia M9
open Plant (plant degC mmPerSec ex)

namespace Base

inductive Class where
  | equipment | anomaly | anomalousEquipment | watchedEquipment | escalatedAnomaly
  deriving DecidableEq, Repr

inductive Property where
  | label | onEquipment | temperature | vibration | partOf
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/plant/shapes/default#"
  Class := Class
  Property := Property
  classes := [.equipment, .anomaly, .anomalousEquipment, .watchedEquipment, .escalatedAnomaly]
  properties := [.label, .onEquipment, .temperature, .vibration, .partOf]
  classIri
    | .equipment => plant "Equipment"
    | .anomaly => plant "Anomaly"
    | .anomalousEquipment => plant "AnomalousEquipment"
    | .watchedEquipment => plant "WatchedEquipment"
    | .escalatedAnomaly => plant "EscalatedAnomaly"
  propertyIri
    | .label => plant "label"
    | .onEquipment => plant "onEquipment"
    | .temperature => plant "temperature"
    | .vibration => plant "vibration"
    | .partOf => plant "partOf"
  parents
    | .anomalousEquipment | .watchedEquipment => [.equipment]
    | .escalatedAnomaly => [.anomaly]
    | _ => []
  range
    | .label => .string
    | .onEquipment | .partOf => .entity .equipment
    | .temperature => .quantity [degC]
    | .vibration => .quantity [mmPerSec]
  slots
    | .equipment => [.label]
    | .anomaly => [.onEquipment, .temperature, .vibration]
    | _ => []
  rules := [
    { name := "vibration-nonnegative", target := .classes [.anomaly], path := .prop .vibration,
      test := .each (.atLeast (.decimal 0)) } ]
  defs := [
    { cls := .anomalousEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .anomaly)) },
    { cls := .watchedEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .escalatedAnomaly)) },
    { cls := .escalatedAnomaly,
      expr := .and (.cls .anomaly) (.some (.prop .onEquipment) (.cls .watchedEquipment)) } ]

end Base

abbrev ontology : Ontology where
  name := "plant"
  base := Base.schema
  Aspect := Plant.Aspect
  aspects := [.maintenance, .quality, .safety]
  schema
    | .maintenance => Plant.Maintenance.schema
    | .quality => Plant.Quality.schema
    | .safety => Plant.Safety.schema
  graphIri
    | .maintenance => ⟨"http://example.org/plant/graph/maintenance"⟩
    | .quality => ⟨"http://example.org/plant/graph/quality"⟩
    | .safety => ⟨"http://example.org/plant/graph/safety"⟩
  bindings := [
    { left := .maintenance, leftClass := .failure, right := .quality, rightClass := .defectCause },
    { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard,
      when := .some (.prop .temperature) (.atLeast (.quantity ⟨80.0, degC⟩)) } ]
  prefixes := [("plant", "http://example.org/plant#"), ("ex", "http://example.org/plant/data#")]

def records : Records ontology where
  base := [
    node (ex "press_1") [.equipment] [has .label "Press 1", has .partOf (ex "line_3")],
    node (ex "line_3") [.equipment] [has .label "Line 3", has .partOf (ex "site_1")],
    node (ex "site_1") [.equipment] [has .label "Site 1"],
    node (ex "anomaly_85") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨85.0, degC⟩, unknown .vibration],
    node (ex "anomaly_80") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨80.0, degC⟩, absent .vibration],
    node (ex "anomaly_79") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨79.9, degC⟩,
       has .vibration ⟨4.2, mmPerSec⟩] ]
  aspects
    | .maintenance => [node (ex "anomaly_85") [.failure] [has .failureMode "overheating"]]
    | .quality => [
        node (ex "anomaly_85") [.defectCause] [has .defectType "warping", has .affectedUnits 12] ]
    | .safety => [
        node (ex "anomaly_85") [.hazard] [has .severity "high"],
        node (ex "anomaly_80") [.hazard] [has .severity "medium"],
        node (ex "anomaly_79") [.hazard] [has .severity "low"] ]

def temperatures : M9.Query ontology where
  name := "temperatures"
  context := .base
  select := ["anomaly", "equipment", "temperature"]
  pattern := [
    .isA (.var "anomaly") .anomaly,
    .fact (.var "anomaly") .onEquipment (.var "e"),
    .fact (.var "e") .label (.var "equipment"),
    .fact (.var "anomaly") .temperature (.var "temperature") ]

def vibrations : M9.Query ontology where
  name := "vibrations"
  context := .base
  select := ["anomaly", "temperature", "vibration"]
  pattern := [
    .isA (.var "anomaly") .anomaly,
    .fact (.var "anomaly") .temperature (.var "temperature"),
    .fact (.var "anomaly") .vibration (.var "vibration") ]

def hazards : M9.Query ontology where
  name := "hazards"
  context := .aspect .safety
  select := ["anomaly", "severity"]
  pattern := [
    .isA (.var "anomaly") .hazard,
    .fact (.var "anomaly") .severity (.var "severity") ]

def equipmentUnits : M9.Query ontology where
  name := "equipment-units"
  context := .base
  select := ["equipment", "unit", "label"]
  pattern := [
    .isA (.var "equipment") .equipment,
    .path (.var "equipment") (.plus (.prop .partOf)) (.var "unit"),
    .fact (.var "unit") .label (.var "label") ]

def app : M9.App ontology :=
  { data := records, queries := [temperatures, vibrations, hazards, equipmentUnits] }

def dataset : Dataset ontology := records.build

end PlantM9

namespace M9.Usage
open Leanonia M9

def samples : String := "docs/design/m9-samples/"

structure Output where
  stdout : String
  stderr : String
  code : UInt32
  deriving BEq, Repr

def capture (act : IO UInt32) : IO Output := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let code ← IO.withStdout (.ofBuffer out) <| IO.withStderr (.ofBuffer err) act
  let text (b : IO.FS.Stream.Buffer) := String.fromUTF8! b.data
  return { stdout := text (← out.get), stderr := text (← err.get), code }

def expect (act : IO UInt32) (expected : Output) : IO Unit := do
  let actual ← capture act
  unless actual == expected do
    throw <| .userError s!"expected {repr expected}, got {repr actual}"

def ok (stdout : String) : Output := { stdout, stderr := "", code := 0 }

def refused (stderr : String) : Output := { stdout := "", stderr, code := 2 }

def library (args : List String) : IO UInt32 := M9.cli Library.ontology Library.queryApp args

def plant (args : List String) : IO UInt32 := M9.cli PlantM9.ontology PlantM9.app args

def caffeine (args : List String) : IO UInt32 := M9.cli Caffeine.ontology Caffeine.queryApp args

def textLines (text : String) : List String := (text.splitOn "\n").filter (!·.isEmpty)

def sorted (lines : List String) : List String := lines.mergeSort fun a b => compare a b != .gt

def expectTable (act : IO UInt32) (file : String) : IO Unit := do
  let out ← capture act
  let expected ← IO.FS.readFile (samples ++ "expected/" ++ file)
  let printed := textLines out.stdout
  let wanted := textLines expected
  unless out.code == 0 && out.stderr.isEmpty && printed.head? == wanted.head? &&
      sorted printed.tail == sorted wanted.tail do
    throw <| .userError s!"{file}: expected the rows of\n{expected}got {repr out}"

#eval expectTable (library ["query", "1"]) "ac12_library_1.csv"
#eval expectTable (library ["query", "2"]) "ac12_library_2.csv"
#eval expectTable (library ["query", "3"]) "ac12_library_3.csv"
#eval expectTable (plant ["query", "1"]) "ac12_plant_1.csv"
#eval expectTable (plant ["query", "2"]) "ac12_plant_2.csv"
#eval expectTable (plant ["query", "3"]) "ac12_plant_3.csv"
#eval expectTable (plant ["query", "4"]) "ac12_plant_4.csv"
#eval expectTable (caffeine ["query", "1"]) "ac12_caffeine_1.csv"
#eval expectTable (caffeine ["query", "2"]) "ac12_caffeine_2.csv"

#eval expectTable (plant ["query", "4", samples ++ "plant/line3.trig"]) "ac12_plant_4.csv"
#eval expectTable (plant ["query", "equipment-units", samples ++ "plant/equipment.csv"])
  "ac12_plant_4.csv"
#eval expectTable (plant ["query", "1", samples ++ "plant/line3.jsonld"]) "ac12_plant_1.csv"

#eval expect (caffeine ["query", "datum-values", "examples/caffeine/caffeine-invalid.ttl"]) <| ok <|
  "datum,label,value\n" ++
  "https://example.org/caffeine-kg-test/d_conc_x," ++
    "\"카페인 농도 (수치가 문자열, 단위 누락)\"@ko,\"2.3\"\n" ++
  "https://example.org/caffeine-kg-test/d_massfrac_x,\"카페인 함량 (디카페인 기준 초과)\"@ko," ++
    "2.1 https://example.org/caffeine-ontology#milligram_per_gram\n" ++
  "https://example.org/caffeine-kg-test/d_massfrac_y,\"카페인 함량 (단위와 대상 오류)\"@ko," ++
    "2 http://purl.obolibrary.org/obo/UO_0000187\n"

#eval expect (library ["query"]) <| ok <|
  "queries: 3\n" ++
  "  1  current-loans  default  pattern  loan, name, title, due\n" ++
  "     ?loan a Loan . ?loan borrower ?member . ?member name ?name . ?loan item ?item . " ++
    "?item title ?title . ?loan dueDate ?due\n" ++
  "  2  reservations  default  pattern  reservation, title, reservedBy, recipient\n" ++
  "     ?reservation a Reservation . ?reservation item ?item . ?item title ?title . " ++
    "?reservation reservedBy ?member . ?member name ?reservedBy . " ++
    "?reservation recipient ?next . ?next name ?recipient\n" ++
  "  3  borrowed-titles  default  path  member, name, title\n" ++
  "     ?member name ?name . ?member ^borrower/item/title ?title\n"

#eval expect (plant ["query"]) <| ok <|
  "queries: 4\n" ++
  "  1  temperatures  default  pattern  anomaly, equipment, temperature\n" ++
  "     ?anomaly a Anomaly . ?anomaly onEquipment ?e . ?e label ?equipment . " ++
    "?anomaly temperature ?temperature\n" ++
  "  2  vibrations  default  pattern  anomaly, temperature, vibration\n" ++
  "     ?anomaly a Anomaly . ?anomaly temperature ?temperature . ?anomaly vibration ?vibration\n" ++
  "  3  hazards  safety  pattern  anomaly, severity\n" ++
  "     ?anomaly a Hazard . ?anomaly severity ?severity\n" ++
  "  4  equipment-units  default  path  equipment, unit, label\n" ++
  "     ?equipment a Equipment . ?equipment (partOf)+ ?unit . ?unit label ?label\n"

#eval expect (caffeine ["query"]) <| ok <|
  "queries: 2\n" ++
  "  1  datum-values  default  pattern  datum, label, value\n" ++
  "     ?datum a IAO_0000032 . ?datum IAO_0000004 ?value . ?datum label ?label\n" ++
  "  2  regular-lineage  default  path  input, label\n" ++
  "     <https://example.org/caffeine-kg/d_massfrac_regular> (^OBI_0000299/OBI_0000293)+ " ++
    "?input . ?input label ?label\n"

#eval expect (library ["query", "borrowed-titles"]) <| ok <|
  "member,name,title\nhttp://example.org/library/data#bob,\"Bob\",\"Dune\"\n"

#eval expect (library ["query", "4"]) <| refused <|
  "unknown query 4; library has 1 current-loans, 2 reservations, 3 borrowed-titles\n"

#eval expect (library ["query", "0"]) <| refused <|
  "unknown query 0; library has 1 current-loans, 2 reservations, 3 borrowed-titles\n"

#eval expect (library ["query", "1", "--json"]) <| refused <| M9.usage ++ "\n"

#eval expect (library ["query", "1", "--strict-vocabulary"]) <| refused <|
  "--strict-vocabulary belongs to check\n" ++ M9.usage ++ "\n"

#eval expect (library ["query", "1", "--context", "http://example.org/g"]) <| refused <|
  "--context names the graph of the file before it, and no file comes before it\n" ++
    M9.usage ++ "\n"

#eval expect (plant ["query", "hazards", "data.trig", "--context", "http://example.org/nowhere"])
  <| refused <|
    "--context http://example.org/nowhere names no context of plant; use one of: " ++
    "http://example.org/plant/graph/maintenance, http://example.org/plant/graph/quality, " ++
    "http://example.org/plant/graph/safety\n"

#eval do
  let out ← capture (plant ["query", "1", samples ++ "nowhere.ttl"])
  unless out.code == 2 && out.stdout.isEmpty && !out.stderr.isEmpty do
    throw <| IO.userError s!"a missing file: {repr out}"

#eval expect (M9.cli Library.ontology
    { Library.queryApp with queries := [Library.currentLoans, Library.currentLoans] } ["vocab"])
  <| refused "duplicate query name current-loans\n"

#eval expect (M9.cli Library.ontology
    { Library.queryApp with queries := [{ Library.currentLoans with name := "7" }] } ["check"])
  <| refused "query name is empty, not IRI-safe or a number: 7\n"

#guard PlantM9.ontology.problems == []

#guard PlantM9.ontology.vocabulary.length == 17

#guard PlantM9.Base.schema.allRules.map Rule.name == [
  "slot(label)", "consistent(label)", "range(label)",
  "slot(onEquipment)", "consistent(onEquipment)", "range(onEquipment)",
  "slot(temperature)", "consistent(temperature)", "range(temperature)", "unit(temperature)",
  "slot(vibration)", "consistent(vibration)", "range(vibration)", "unit(vibration)",
  "consistent(partOf)", "range(partOf)",
  "vibration-nonnegative"]

#guard (ClassifyReport.of PlantM9.dataset (classify PlantM9.dataset)).table ==
  "classified: 6 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 1\n" ++
  "  context  class               entity      basis\n" ++
  "  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)\n"

#guard (ClassifyReport.of PlantM9.dataset (classify PlantM9.dataset)).json ==
  "{\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 6,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_1\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]}\n" ++
  "  ]\n" ++
  "}\n"

def plantReport : Report := Report.of PlantM9.dataset (check PlantM9.dataset)

#guard plantReport.table ==
  "checked: 6 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause " ++
    "in quality (when temperature >= 80.0 DEG_C)\n" ++
  "pending: 0\n"

#guard plantReport.json ==
  "{\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 6,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"-\", \"entity\": \"http://example.org/plant/data#anomaly_80\", \"rule\": " ++
    "\"binding(DefectCause ~ Hazard)\", \"detail\": \"Hazard in safety but no DefectCause in " ++
    "quality (when temperature >= 80.0 DEG_C)\"}\n" ++
  "  ],\n" ++
  "  \"pending\": []\n" ++
  "}\n"

def stmtLine {S : Schema} (subject : IRI) : Stmt S → String
  | .slot p s => s!"{subject} {S.propertyIri p} {repr (s.map id (S.range p).encode)}"
  | .raw p s => s!"{subject} {S.propertyIri p} {repr s}"

def entryLines {S : Schema} : Entry S → List String
  | .node subject types stmts =>
    types.map (s!"{subject} a {S.classIri ·}") ++ stmts.map (stmtLine subject)
  | .accepts v classes => classes.map (s!"{v} accepts {S.classIri ·}")

def recordLines {O : Ontology} (r : Records O) : List String :=
  let contexts := O.contexts.flatMap fun c =>
    let entries : List (Entry (O.schemaOf c)) := match c with
      | .base => r.base
      | .aspect a => r.aspects a
    entries.flatMap fun e => (entryLines e).map (O.contextName c ++ " " ++ ·)
  let events := r.events.map fun ev =>
    s!"event {ev.id} fills {repr ev.fills} begins {ev.begins} ends {ev.ends}"
  ((contexts ++ events ++
    r.statuses.map (fun (p : IRI × Status) => s!"status {p.1} {repr p.2}")).eraseDups).mergeSort

def issueLine {O : Ontology} : Import.Issue O → String
  | .unknown position iri => s!"unknown {position.name} {iri}"
  | .foreign position iri owner =>
    s!"foreign {position.name} {iri} declared in {O.contextName owner}"
  | .unknownGraph graph quads => s!"unknown graph {graph}, {quads} quads"
  | .malformed message => s!"malformed: {message}"

def importsExample {O : Ontology} (sources : List Import.Source) (expected : Records O)
    (issues : List String) : IO Unit := do
  let files := ", ".intercalate (sources.map (·.path))
  let input ← match ← Import.read sources with
    | .ok input => pure input
    | .error errors => throw <| .userError ("\n".intercalate (errors.map (·.show)))
  let imported := Import.records O input
  let got := recordLines imported.records
  let want := recordLines expected
  let differences := (want.filter (!got.contains ·)).map ("only in Lean:   " ++ ·) ++
    (got.filter (!want.contains ·)).map ("only imported: " ++ ·)
  unless differences.isEmpty do
    throw <| .userError
      ("\n".intercalate (s!"the records of {files} differ from the Lean records:" :: differences))
  let found := (imported.diagnostics.toList.map (issueLine ·.issue)).eraseDups
  unless found.isPerm issues do
    throw <| .userError s!"{files}: diagnostics {found}, expected {issues}"

#eval importsExample [{ path := samples ++ "plant/line3.trig" }] PlantM9.records []
#eval importsExample [{ path := samples ++ "plant/line3.jsonld" }] PlantM9.records []
#eval importsExample [
    { path := samples ++ "plant/equipment.csv" }, { path := "examples/plant/anomalies.csv" },
    { path := "examples/plant/failures.csv"
      context := some ⟨"http://example.org/plant/graph/maintenance"⟩ },
    { path := "examples/plant/defects.csv"
      context := some ⟨"http://example.org/plant/graph/quality"⟩ },
    { path := "examples/plant/hazards.csv"
      context := some ⟨"http://example.org/plant/graph/safety"⟩ }]
  PlantM9.records []

namespace Toy

def ex (s : String) : IRI := ⟨"http://example.org/toy#" ++ s⟩

inductive Class where
  | node
  deriving DecidableEq, Repr

inductive Property where
  | next | name | size
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/toy/shapes#"
  Class := Class
  Property := Property
  classes := [.node]
  properties := [.next, .name, .size]
  classIri | .node => ex "Node"
  propertyIri
    | .next => ex "next"
    | .name => ex "name"
    | .size => ex "size"
  range
    | .next => .entity .node
    | .name => .string
    | .size => .quantity [ex "kg"]

abbrev ontology : Ontology := .single "toy" schema

def records : Records ontology where
  base := [
    node (ex "a") [.node] [has .next (ex "b"), has .name "A", has .size ⟨2.5, ex "kg"⟩],
    node (ex "b") [.node] [has .next (ex "c"), has .name "B", unknown .size],
    node (ex "c") [.node] [has .next (ex "a"), has .name "C", absent .size],
    node (ex "d") [.node] [has .next (ex "d"), has .name "D", void .size (ex "v1")],
    node (ex "e") [.node]
      [has .name "E, \"the\" last", .raw .size (.filled (.lit (.string "heavy")))],
    node (ex "f") [.node] [.raw .size (.filled (.lit (.integer 85)))],
    node (ex "g") [.node] [.raw .size (.filled (.lit (.decimal 85)))] ]

def dataset : Dataset ontology := records.build

def query (select : List String) (pattern : List (Query.Atom schema))
    (h : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars := by decide) : M9.Query ontology :=
  { name := "q", context := .base, select, pattern, selected := h }

def rows (q : M9.Query ontology) : List (List String) :=
  (q.run dataset).map (·.map fun
    | .node i => i.localName
    | .lit l => l.csv)

#guard (rows (query ["x", "s"] [.fact (.var "x") .size (.var "s")])).isPerm
  [["a", "2.5 http://example.org/toy#kg"], ["e", "\"heavy\""], ["f", "85"], ["g", "85"]]

#guard (query ["x", "n"] [.fact (.var "x") .name (.var "n"), .fact (.var "x") .size (.var "s")]
    ).csv dataset ==
  "x,n\n" ++
  "http://example.org/toy#a,\"A\"\n" ++
  "http://example.org/toy#e,\"E, \"\"the\"\" last\"\n"

#guard ((query ["s"] [.fact (.var "x") .size (.var "s")]).run dataset).length == 4

#guard (query ["s"] [.fact (.var "x") .size (.var "s")]).csv dataset ==
  "s\n\"heavy\"\n2.5 http://example.org/toy#kg\n85\n"

#guard (rows (query ["y"] [.path (.node (ex "a")) (.plus (.prop .next)) (.var "y")])).isPerm
  [["a"], ["b"], ["c"]]

#guard (rows (query ["x"] [.path (.var "x") (.plus (.prop .next)) (.node (ex "a"))])).isPerm
  [["a"], ["b"], ["c"]]

#guard (rows (query ["x", "y"] [.path (.var "x") (.plus (.prop .next)) (.var "y")])).isPerm
  [["a", "a"], ["a", "b"], ["a", "c"], ["b", "a"], ["b", "b"], ["b", "c"],
   ["c", "a"], ["c", "b"], ["c", "c"], ["d", "d"]]

#guard rows (query ["y"] [.path (.node (ex "d")) (.plus (.prop .next)) (.var "y")]) == [["d"]]

#guard rows (query ["x"] [.fact (.var "x") .next (.var "x")]) == [["d"]]

#guard rows (query ["x"] [.fact (.var "x") .name (.lit (.string "A"))]) == [["a"]]

#guard rows (query ["x"] [.fact (.var "x") .name (.lit (.string "Zed"))]) == []

#guard (query ["x"] [.fact (.var "x") .name (.lit (.string "Zed"))]).csv dataset == "x\n"

#guard rows (query ["y"] [.fact (.node (ex "zz")) .next (.var "y")]) == []

#guard rows (query ["x", "s"] [
    .fact (.var "x") .next (.var "y"),
    .fact (.var "y") .name (.lit (.string "A")),
    .fact (.var "x") .size (.var "s")]) == []

end Toy

end M9.Usage

#print axioms M9.Graph.mem_rows
#print axioms M9.Query.mem_run
#print axioms M9.Query.nodup_run
#print axioms M9.Query.finder_eq
#print axioms M9.Query.mem_lines
#print axioms M9.Query.nodup_lines
