import Leanonia
import Plant
import Caffeine

set_option autoImplicit false

namespace Leanonia

namespace Graph
variable {S : Schema}

def Entity (g : Graph S) (n : NodeId) : Prop :=
  (∃ k, (n, k) ∈ g.types) ∨ ∃ p c, c ∈ g.cells n p

def Matches (g : Graph S) (M : NodeId → S.Class → Prop) :
    ClassExpr S.Class S.Property → Value NodeId → Prop
  | .cls c, .node n => M n c
  | .cls _, .lit _ => False
  | .and a b, v => g.Matches M a v ∧ g.Matches M b v
  | .some path e, v => ∃ x, g.Reach path v (.filled x) ∧ g.Matches M e x

def Derives (g : Graph S) (M : NodeId → S.Class → Prop) (n : NodeId) (k : S.Class) : Prop :=
  g.hasType n k = true ∨
    (g.Entity n ∧ ∃ d ∈ S.defs, S.isSubclass d.cls k = true ∧ g.Matches M d.expr (.node n))

def Closed (g : Graph S) (M : NodeId → S.Class → Prop) : Prop :=
  ∀ n k, g.Derives M n k → M n k

def Classified (g : Graph S) (n : NodeId) (k : S.Class) : Prop :=
  ∀ M, g.Closed M → M n k

end Graph

def Path.reverse {P : Type} : Path P → Path P
  | .prop p => .inv p
  | .inv p => .prop p
  | .seq a b => .seq b.reverse a.reverse
  | .plus a => .plus a.reverse

def ClassExpr.paths {C P : Type} : ClassExpr C P → List (Path P)
  | .cls _ => []
  | .and a b => a.paths ++ b.paths
  | .some path e => path :: e.paths.map (.seq path ·)

structure Classification (S : Schema) where
  index : Check.Index S
  entities : Std.HashSet NodeId
  inferred : Std.HashMap NodeId (List S.Class) := {}

namespace Classification
variable {S : Schema} (r : Classification S)

def inferredAs (n : NodeId) (c : S.Class) : Bool := (r.inferred.getD n []).contains c

def has (n : NodeId) (c : S.Class) : Bool := r.index.hasType n c || r.inferredAs n c

def holds : ClassExpr S.Class S.Property → Value NodeId → Bool
  | .cls c, .node n => r.has n c
  | .cls _, .lit _ => false
  | .and a b, v => holds a v && holds b v
  | .some path e, v => (r.index.follow path v).any fun
    | .filled x => holds e x
    | _ => false

def fresh (n : NodeId) : List S.Class :=
  (S.defs.flatMap fun d =>
    let missing := (S.supers d.cls).filter (!r.has n ·)
    if !missing.isEmpty && r.holds d.expr (.node n) then missing else []).eraseDups

def gains (frontier : List NodeId) : List (NodeId × List S.Class) :=
  frontier.filterMap fun n =>
    let cs := r.fresh n
    if cs.isEmpty then none else some (n, cs)

def readers (n : NodeId) : List NodeId :=
  n :: S.defs.flatMap fun d => d.expr.paths.flatMap fun path =>
    (r.index.follow path.reverse (.node n)).filterMap fun
      | .filled (.node m) => if r.entities.contains m then some m else none
      | _ => none

def extend (adds : List (NodeId × List S.Class)) : Classification S :=
  { r with inferred := adds.foldl (fun m (n, cs) => m.insert n (m.getD n [] ++ cs)) r.inferred }

def saturate : Nat → Bool → List NodeId → Classification S → Classification S
  | 0, _, _, r => r
  | fuel + 1, full, frontier, r =>
    let adds := r.gains frontier
    if adds.isEmpty then
      if full then r else saturate fuel true r.index.subjects r
    else saturate fuel false (Util.dedup (adds.flatMap (r.readers ·.1))) (r.extend adds)

def instances (k : S.Class) : List NodeId := r.index.subjects.filter (r.has · k)

def justifying (n : NodeId) (k : S.Class) : List Nat :=
  (S.defs.zipIdx.filter fun (d, _) => S.isSubclass d.cls k && r.holds d.expr (.node n)).map (·.2)

end Classification

def Graph.classify {S : Schema} (g : Graph S) : Classification S :=
  let index := Check.Index.build g
  Classification.saturate (2 * (index.subjects.length * S.classes.length) + 1) true
    index.subjects { index, entities := Std.HashSet.ofList index.subjects }

def Schema.defined (S : Schema) : List S.Class :=
  S.classes.filter fun k => S.defs.any (·.cls == k)

def Schema.definitionLabel (S : Schema) (i : Nat) : String :=
  match S.defs[i]? with
  | some d =>
    let name := S.className d.cls
    if (S.defs.filter (·.cls == d.cls)).length ≤ 1 then s!"definition({name})"
    else s!"definition({name}, {((S.defs.take i).filter (·.cls == d.cls)).length + 1})"
  | none => ""

structure Membership (O : Ontology) where
  context : Context O.Aspect
  entity : NodeId
  cls : (O.schemaOf context).Class
  recorded : Bool
  definitions : List Nat

structure Classify.Result (O : Ontology) where
  memberships : List (Membership O)
  entities : Nat

def classify {O : Ontology} (d : Dataset O) : Classify.Result O :=
  let view := d.view
  let parts := O.contexts.map fun c =>
    let r := (view.get c).classify
    ((O.schemaOf c).defined.flatMap fun k => (r.instances k).map fun n =>
        ({ context := c, entity := n, cls := k, recorded := r.index.hasType n k
           definitions := r.justifying n k } : Membership O),
      r.index.subjects)
  { memberships := parts.flatMap (·.1)
    entities := (Std.HashSet.ofList (parts.flatMap (·.2))).size }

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

namespace Util

def contextList (names : List String) : String :=
  Util.plural names.length "context" "contexts" ++
    (if names.isEmpty then "" else s!" ({", ".intercalate names})")

end Util

def ReadLine.of {O : Ontology} (imported : Import.Imported O) : ReadLine :=
  { quads := imported.quads, contexts := imported.contexts.map O.contextName
    unknownGraphs := (imported.diagnostics.filter fun dg => match dg.issue with
      | .unknownGraph .. => true
      | _ => false).size }

def ReadLine.text (l : ReadLine) : String :=
  let graphs := if l.unknownGraphs == 0 then ""
    else ", " ++ Util.plural l.unknownGraphs "unknown graph" "unknown graphs"
  s!"read: {Util.plural l.quads "quad" "quads"}, {Util.contextList l.contexts}{graphs}"

def ReadLine.json (l : ReadLine) : String :=
  Util.jsonObject [("quads", toString l.quads),
    ("contexts", "[" ++ ", ".intercalate (l.contexts.map Util.jsonString) ++ "]"),
    ("unknownGraphs", toString l.unknownGraphs)]

structure MemberRow where
  contextRank : Nat
  context : String
  classRank : Nat
  cls : IRI
  className : String
  entity : IRI
  recorded : Bool
  definitions : List String

def MemberRow.order (a b : MemberRow) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.classRank b.classRank).then
    (compare a.entity.val b.entity.val)

def MemberRow.basis (m : MemberRow) : String :=
  if m.recorded then "recorded" else ", ".intercalate m.definitions

structure ClassifyReport where
  prefixes : List (String × String)
  contexts : List String
  entities : Nat
  members : List MemberRow
  read : Option ReadLine := none

def ClassifyReport.of {O : Ontology} (d : Dataset O) (result : Classify.Result O) :
    ClassifyReport :=
  { prefixes := O.prefixes
    contexts := O.contexts.map O.contextName
    entities := result.entities
    members := (result.memberships.map fun m =>
      let S := O.schemaOf m.context
      let (contextRank, context) := contextLabel O (some m.context)
      ({ contextRank, context, classRank := S.classes.idxOf m.cls, cls := S.classIri m.cls
         className := S.className m.cls, entity := d.iri m.entity, recorded := m.recorded
         definitions := m.definitions.map S.definitionLabel } : MemberRow)).mergeSort
      fun a b => a.order b != .gt }

def ClassifyReport.table (r : ClassifyReport) : String :=
  let short := Util.abbreviate r.prefixes
  let rows := r.members.map fun m => [m.context, m.className, short m.entity, m.basis]
  let lines := (r.read.map ReadLine.text).toList ++
    [s!"classified: {Util.plural r.entities "entity" "entities"} in {Util.contextList r.contexts}",
     s!"memberships: {Util.thousands rows.length}"] ++
    if rows.isEmpty then [] else Util.columns (["context", "class", "entity", "basis"] :: rows)
  "\n".intercalate lines ++ "\n"

def ClassifyReport.json (r : ClassifyReport) : String :=
  let str := Util.jsonString
  let strings (items : List String) : String := "[" ++ ", ".intercalate (items.map str) ++ "]"
  "{\n" ++ ",\n".intercalate ((r.read.map fun l => "  \"read\": " ++ l.json).toList ++ [
    s!"  \"contexts\": {strings r.contexts}",
    s!"  \"entities\": {r.entities}",
    "  \"memberships\": " ++ Util.jsonArray (r.members.map fun m => Util.jsonObject
      [("context", str m.context), ("entity", str m.entity.val), ("class", str m.cls.val),
       ("recorded", toString m.recorded), ("definitions", strings m.definitions)])]) ++ "\n}\n"

def classifyCommand {O : Ontology} (app : App O) (a : CheckArgs) : IO UInt32 := do
  let print (d : Dataset O) (read : Option ReadLine) : IO UInt32 := do
    let report := { ClassifyReport.of d (classify d) with read }
    IO.print (if a.json then report.json else report.table)
    return 0
  if a.sources.isEmpty then return ← print app.data.build none
  match ← Import.read a.sources with
  | .error errors =>
    for e in errors do IO.eprintln e.show
    return 2
  | .ok input =>
    let imported := Import.records O input
    print imported.records.build (some (ReadLine.of imported))

end Leanonia

namespace M7
open Leanonia

def Report.table (r : Report) : String :=
  let r := r.sorted
  let short := Util.abbreviate r.prefixes
  let block (title : String) (header : List String) (rows : List (List String)) : List String :=
    s!"{title}: {Util.thousands rows.length}" ::
      if rows.isEmpty then [] else Util.columns (header :: rows)
  let unknown := match r.unknown with
    | none => []
    | some rows =>
      block "unknown vocabulary" ["context", "iri", "used as", "uses", "first entity"]
        (rows.map fun u =>
          [u.context, short u.iri, u.usedAs, Util.thousands u.uses, short u.entity])
  let lines := (r.read.map ReadLine.text).toList ++
    [s!"checked: {Util.plural r.entities "entity" "entities"} in {Util.contextList r.contexts}"] ++
    block "violations" ["context", "entity", "rule", "detail"]
      (r.violations.map fun v => [v.context, short v.entity, v.rule, v.detail]) ++
    block "pending" ["context", "entity", "void", "detail"]
      (r.pending.map fun p =>
        [p.context, short p.entity, short p.void,
         s!"waiting for an event to fill {p.propertyName}"]) ++
    unknown
  "\n".intercalate lines ++ "\n"

def Report.json (r : Report) : String :=
  let r := r.sorted
  let str := Util.jsonString
  let strings (items : List String) : String := "[" ++ ", ".intercalate (items.map str) ++ "]"
  let (read, unknown) : List String × List String := match r.read with
    | none => ([], [])
    | some l =>
      (["  \"read\": " ++ l.json],
       ["  \"unknown\": " ++ Util.jsonArray ((r.unknown.getD []).map fun u => Util.jsonObject
          [("context", str u.context), ("iri", str u.iri.val), ("usedAs", str u.usedAs),
           ("uses", toString u.uses), ("entity", str u.entity.val)])])
  "{\n" ++ ",\n".intercalate (read ++ [
    s!"  \"contexts\": {strings r.contexts}",
    s!"  \"entities\": {r.entities}",
    "  \"violations\": " ++ Util.jsonArray (r.violations.map fun v => Util.jsonObject
      [("context", str v.context), ("entity", str v.entity.val), ("rule", str v.rule),
       ("detail", str v.detail)]),
    "  \"pending\": " ++ Util.jsonArray (r.pending.map fun p => Util.jsonObject
      [("context", str p.context), ("entity", str p.entity.val), ("void", str p.void.val),
       ("property", str p.property.val)])] ++ unknown) ++ "\n}\n"

def usage : String :=
  "usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] " ++
    "[--strict-vocabulary] | <exe> classify [<file> [--context <graph IRI>]]... [--json] | " ++
    "<exe> quads (<file> [--context <graph IRI>])... | " ++
    "<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], " ++
    "where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>"

def cli (O : Ontology) (app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems ++
    (app.actions.filter fun a => a.name == "commit" || a.name == "abort").map
      fun a => s!"action {a.name}: commit and abort are step words of run"
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  let usageError (message : String) : IO UInt32 := do
    unless message.isEmpty do IO.eprintln message
    IO.eprintln M7.usage
    return 2
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | "run" :: tokens => runCommand app tokens
  | command :: rest =>
    match CheckArgs.parse rest with
    | .error message => usageError message
    | .ok a =>
      let unknown := unknownContexts O a.sources
      unless unknown.isEmpty do
        for message in unknown do IO.eprintln message
        return 2
      match command, a with
      | "check", { sources := [], json, strictVocabulary := false } => runCheck app json
      | "check", { sources := [], .. } =>
        usageError "--strict-vocabulary needs files: the Lean data has no unknown vocabulary"
      | "check", _ => checkFiles O a
      | "classify", { strictVocabulary := false, .. } => classifyCommand app a
      | "classify", _ => usageError "--strict-vocabulary belongs to check"
      | "quads", { sources := sources@(_ :: _), json := false, strictVocabulary := false } =>
        printQuads sources
      | _, _ => usageError ""
  | [] => usageError ""

end M7

namespace Plant7
open Leanonia
open Plant (plant degC mmPerSec ex)

namespace Base

inductive Class where
  | equipment | anomaly | anomalousEquipment | watchedEquipment | escalatedAnomaly
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/plant/shapes/default#"
  Class := Class
  Property := Plant.Base.Property
  classes := [.equipment, .anomaly, .anomalousEquipment, .watchedEquipment, .escalatedAnomaly]
  properties := [.label, .onEquipment, .temperature, .vibration]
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
  parents
    | .anomalousEquipment | .watchedEquipment => [.equipment]
    | .escalatedAnomaly => [.anomaly]
    | _ => []
  range
    | .label => .string
    | .onEquipment => .entity .equipment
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
    node (ex "press_1") [.equipment] [has .label "Press 1"],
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

def app : App ontology := { data := records }

def dataset : Dataset ontology := records.build

#guard ontology.problems == []

#guard ontology.vocabulary.length == 16

#guard Base.schema.allRules.map Rule.name == Plant.Base.schema.allRules.map Rule.name

#guard (Report.of dataset (check dataset)).table ==
  (Report.of Plant.dataset (check Plant.dataset)).table

#guard (Report.of dataset (check dataset)).json ==
  (Report.of Plant.dataset (check Plant.dataset)).json

end Plant7

namespace Line
open Leanonia

inductive Class where
  | station | hot | exposed
  deriving DecidableEq, Repr

inductive Property where
  | next
  deriving DecidableEq, Repr

def line (s : String) : IRI := ⟨"http://example.org/line#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/line/data#" ++ s⟩

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/line/shapes#"
  Class := Class
  Property := Property
  classes := [.station, .hot, .exposed]
  properties := [.next]
  classIri
    | .station => line "Station"
    | .hot => line "Hot"
    | .exposed => line "Exposed"
  propertyIri | .next => line "next"
  range | .next => .anyEntity
  defs := [
    { cls := .exposed, expr := .and (.cls .station) (.some (.plus (.prop .next)) (.cls .hot)) } ]

abbrev ontology : Ontology :=
  .single "line" schema
    [("line", "http://example.org/line#"), ("ex", "http://example.org/line/data#")]

def records : Records ontology where
  base := [
    node (ex "s0") [.station] [has .next (ex "s1")],
    node (ex "s1") [.station] [has .next (ex "s2")],
    node (ex "s2") [.station, .hot],
    node (ex "s3") [.station] [unknown .next],
    node (ex "s4") [.station] [void .next (ex "v4")],
    node (ex "s5") [.station] [absent .next],
    node (ex "s6") [.station] [has .next (ex "x7")],
    node (ex "x7") [] [has .next (ex "s2")],
    node (ex "s8") [.station] [has .next (ex "s8")],
    node (ex "s9") [.station] [has .next (ex "s10")],
    node (ex "s10") [.station, .hot] ]
  events := [{ id := ex "ev_close_10", ends := [ex "s10"] }]
  statuses := [(ex "ev_close_10", .committed)]

def dataset : Dataset ontology := records.build

end Line

namespace Inspection
open Leanonia

inductive Class where
  | part | defect | faulty
  deriving DecidableEq, Repr

inductive Property where
  | hasDefect | madeFrom | inspector
  deriving DecidableEq, Repr

def ins (s : String) : IRI := ⟨"http://example.org/inspection#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/inspection/data#" ++ s⟩

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/inspection/shapes#"
  Class := Class
  Property := Property
  classes := [.part, .defect, .faulty]
  properties := [.hasDefect, .madeFrom, .inspector]
  classIri
    | .part => ins "Part"
    | .defect => ins "Defect"
    | .faulty => ins "Faulty"
  propertyIri
    | .hasDefect => ins "hasDefect"
    | .madeFrom => ins "madeFrom"
    | .inspector => ins "inspector"
  parents
    | .faulty => [.part]
    | _ => []
  range
    | .hasDefect => .entity .defect
    | .madeFrom => .entity .part
    | .inspector => .string
  rules := [
    { name := "faulty-inspected", target := .classes [.faulty], path := .prop .inspector,
      test := .minCount 1 } ]
  defs := [
    { cls := .faulty, expr := .and (.cls .part) (.some (.prop .hasDefect) (.cls .defect)) },
    { cls := .faulty, expr := .and (.cls .part) (.some (.prop .madeFrom) (.cls .faulty)) } ]

abbrev ontology : Ontology :=
  .single "inspection" schema [("ex", "http://example.org/inspection/data#")]

def records : Records ontology where
  base := [
    node (ex "part_1") [.faulty],
    node (ex "part_2") [.part] [has .hasDefect (ex "crack_2")],
    node (ex "part_3") [.part] [has .madeFrom (ex "part_2")],
    node (ex "part_4") [.part] [has .hasDefect (ex "crack_4"), has .madeFrom (ex "part_3")],
    node (ex "part_5") [.part] [has .madeFrom (ex "part_5")],
    node (ex "crack_2") [.defect],
    node (ex "crack_4") [.defect] ]

def dataset : Dataset ontology := records.build

#guard ontology.problems == []

#guard (Report.of dataset (check dataset)).violations.map (fun v => (v.rule, v.entity)) ==
  [("faulty-inspected", ex "part_1")]

#guard (ClassifyReport.of dataset (classify dataset)).members.map (fun m => (m.entity, m.basis)) ==
  [(ex "part_1", "recorded"), (ex "part_2", "definition(Faulty, 1)"),
   (ex "part_3", "definition(Faulty, 2)"),
   (ex "part_4", "definition(Faulty, 1), definition(Faulty, 2)")]

end Inspection

namespace Statements
open Leanonia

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

end Statements

namespace Usage
open Leanonia

def ids {S : Schema} (g : Graph S) (k : S.Class) : List Nat :=
  ((g.classify.instances k).map (·.idx)).mergeSort

#guard ids Statements.ClassifyLevel.graph .blue == [0, 2, 5]
#guard ids Statements.ClassifyLevel.graph .red == [1, 5]
#guard ids Statements.ClassifyLevel.graph .item == [0, 1, 2, 3, 4, 5, 6]

def rows {O : Ontology} (d : Dataset O) : List (String × String × String) :=
  (ClassifyReport.of d (classify d)).members.map fun m =>
    (m.className, (Util.abbreviate O.prefixes) m.entity, m.basis)

#guard rows Line.dataset ==
  [("Exposed", "ex:s0", "definition(Exposed)"), ("Exposed", "ex:s1", "definition(Exposed)"),
   ("Exposed", "ex:s6", "definition(Exposed)")]

#guard rows Caffeine.dataset ==
  [("CaffeineAssay", "https://example.org/caffeine-kg/assay_decaf", "definition(CaffeineAssay)"),
   ("CaffeineAssay", "https://example.org/caffeine-kg/assay_regular", "definition(CaffeineAssay)")]

#guard (ClassifyReport.of Plant7.dataset (classify Plant7.dataset)).table ==
  "classified: 4 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 1\n" ++
  "  context  class               entity      basis\n" ++
  "  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)\n"

#guard (ClassifyReport.of Plant7.dataset (classify Plant7.dataset)).json ==
  "{\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 4,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_1\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]}\n" ++
  "  ]\n" ++
  "}\n"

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

def plant (args : List String) : IO UInt32 := M7.cli Plant7.ontology Plant7.app args

def samples : String := "docs/design/m7-samples/"

def ok (stdout : String) : Output := { stdout, stderr := "", code := 0 }

#eval expect (plant ["classify"]) <| ok <|
  "classified: 4 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 1\n" ++
  "  context  class               entity      basis\n" ++
  "  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)\n"

#eval expect (plant ["classify", samples ++ "classify/acyclic/data.ttl"]) <| ok <|
  "read: 46 quads, 1 context (default)\n" ++
  "classified: 9 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 2\n" ++
  "  context  class               entity      basis\n" ++
  "  default  AnomalousEquipment  ex:press_a  definition(AnomalousEquipment)\n" ++
  "  default  AnomalousEquipment  ex:press_c  recorded\n"

#eval expect (plant ["classify", samples ++ "classify/acyclic/data.ttl", "--json"]) <| ok <|
  "{\n" ++
  "  \"read\": {\"quads\": 46, \"contexts\": [\"default\"], \"unknownGraphs\": 0},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 9,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_a\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_c\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": true, " ++
    "\"definitions\": []}\n" ++
  "  ]\n" ++
  "}\n"

#eval expect (plant ["classify", samples ++ "classify/mutual/data.ttl"]) <| ok <|
  "read: 28 quads, 1 context (default)\n" ++
  "classified: 5 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 5\n" ++
  "  context  class               entity         basis\n" ++
  "  default  AnomalousEquipment  ex:press_m     definition(AnomalousEquipment)\n" ++
  "  default  AnomalousEquipment  ex:press_n     definition(AnomalousEquipment)\n" ++
  "  default  WatchedEquipment    ex:press_m     definition(WatchedEquipment)\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_m1  recorded\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_m2  definition(EscalatedAnomaly)\n"

#eval expect (plant ["classify", samples ++ "classify/mutual/data.ttl", "--json"]) <| ok <|
  "{\n" ++
  "  \"read\": {\"quads\": 28, \"contexts\": [\"default\"], \"unknownGraphs\": 0},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 5,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_m\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_n\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_m\", " ++
    "\"class\": \"http://example.org/plant#WatchedEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(WatchedEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_m1\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": true, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_m2\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": false, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]}\n" ++
  "  ]\n" ++
  "}\n"

#eval expect (plant ["classify", samples ++ "classify/multiple/data.ttl"]) <| ok <|
  "read: 21 quads, 1 context (default)\n" ++
  "classified: 5 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 6\n" ++
  "  context  class               entity         basis\n" ++
  "  default  AnomalousEquipment  ex:press_x     definition(AnomalousEquipment)\n" ++
  "  default  AnomalousEquipment  ex:press_y     definition(AnomalousEquipment)\n" ++
  "  default  WatchedEquipment    ex:press_x     definition(WatchedEquipment)\n" ++
  "  default  WatchedEquipment    ex:press_y     recorded\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_x1  recorded\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_y1  definition(EscalatedAnomaly)\n"

#eval expect (plant ["classify", samples ++ "classify/multiple/data.ttl", "--json"]) <| ok <|
  "{\n" ++
  "  \"read\": {\"quads\": 21, \"contexts\": [\"default\"], \"unknownGraphs\": 0},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 5,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_x\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_y\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_x\", " ++
    "\"class\": \"http://example.org/plant#WatchedEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(WatchedEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_y\", " ++
    "\"class\": \"http://example.org/plant#WatchedEquipment\", \"recorded\": true, " ++
    "\"definitions\": [\"definition(WatchedEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_x1\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": true, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_y1\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": false, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]}\n" ++
  "  ]\n" ++
  "}\n"

#eval expect (plant ["classify", samples ++ "edge/07/data.ttl"]) <| ok <|
  "read: 77 quads, 1 context (default)\n" ++
  "classified: 10 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 9\n" ++
  "  context  class               entity         basis\n" ++
  "  default  AnomalousEquipment  ex:press_71    definition(AnomalousEquipment)\n" ++
  "  default  AnomalousEquipment  ex:press_72    definition(AnomalousEquipment)\n" ++
  "  default  AnomalousEquipment  ex:press_74    definition(AnomalousEquipment)\n" ++
  "  default  WatchedEquipment    ex:press_71    definition(WatchedEquipment)\n" ++
  "  default  WatchedEquipment    ex:press_72    definition(WatchedEquipment)\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_71  recorded\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_72  definition(EscalatedAnomaly)\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_73  definition(EscalatedAnomaly)\n" ++
  "  default  EscalatedAnomaly    ex:anomaly_76  definition(EscalatedAnomaly)\n"

#eval expect (plant ["classify", samples ++ "edge/07/data.ttl", "--json"]) <| ok <|
  "{\n" ++
  "  \"read\": {\"quads\": 77, \"contexts\": [\"default\"], \"unknownGraphs\": 0},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 10,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_71\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_72\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_74\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_71\", " ++
    "\"class\": \"http://example.org/plant#WatchedEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(WatchedEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_72\", " ++
    "\"class\": \"http://example.org/plant#WatchedEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(WatchedEquipment)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_71\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": true, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_72\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": false, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_73\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": false, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]},\n" ++
  "    {\"context\": \"default\", \"entity\": " ++
    "\"http://example.org/plant/data#anomaly_76\", \"class\": " ++
    "\"http://example.org/plant#EscalatedAnomaly\", \"recorded\": false, \"definitions\": " ++
    "[\"definition(EscalatedAnomaly)\"]}\n" ++
  "  ]\n" ++
  "}\n"

#eval expect (plant ["check", samples ++ "edge/07/data.ttl"]) <| ok <|
  "read: 77 quads, 1 context (default)\n" ++
  "checked: 10 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 0\n" ++
  "pending: 1\n" ++
  "  context  entity         void        detail\n" ++
  "  default  ex:anomaly_75  ex:line_75  waiting for an event to fill onEquipment\n" ++
  "unknown vocabulary: 0\n"

#eval expect (plant ["classify", "--strict-vocabulary"])
  { stdout := "", stderr := "--strict-vocabulary belongs to check\n" ++ M7.usage ++ "\n"
    code := 2 }

#eval expect
    (plant ["classify", samples ++ "edge/07/data.ttl", "--context", "http://example.org/nope"])
  { stdout := "", code := 2
    stderr := "--context http://example.org/nope names no context of plant; use one of: " ++
      "http://example.org/plant/graph/maintenance, http://example.org/plant/graph/quality, " ++
      "http://example.org/plant/graph/safety\n" }

#eval show IO Unit from do
  let o ← capture (plant ["classify", "missing.ttl"])
  unless o.code == 2 && o.stdout == "" && o.stderr.startsWith "missing.ttl: cannot read the file" do
    throw <| .userError s!"unexpected {repr o}"

def checkReport (file : String) (strict : Bool) : IO (Report × ReadLine) := do
  match ← Import.read [{ path := samples ++ file }] with
  | .error errors => throw <| .userError ("; ".intercalate (errors.map (·.show)))
  | .ok input =>
    let imported := Import.records Plant7.ontology input
    let d := imported.records.build
    return ((Report.of d (check d)).addImport imported strict, ReadLine.of imported)

def sameCheckOutput (r : Report) : Bool :=
  M7.Report.table r == r.table && M7.Report.json r == r.json

#eval show IO Unit from do
  for (file, strict) in [("edge/07/data.ttl", false), ("edge/07/data.ttl", true),
      ("classify/acyclic/data.ttl", false)] do
    let (r, l) ← checkReport file strict
    unless sameCheckOutput r && r.read.map ReadLine.text == some l.text &&
        r.read.map ReadLine.json == some l.json do
      throw <| .userError s!"{file}: the shared read line changes the check report"

def plantReport : Report := Report.of Plant7.dataset (check Plant7.dataset)

#guard sameCheckOutput plantReport

#guard sameCheckOutput { plantReport with
  read := some { quads := 3, contexts := ["default", "safety"], unknownGraphs := 2 }
  unknown := some [{ contextRank := 0, context := "default", iri := ⟨"http://example.org/x"⟩
                     usedAs := "class", uses := 2, entity := Plant.ex "press_1" }] }

#guard ReadLine.text { quads := 3, contexts := ["default", "safety"], unknownGraphs := 2 } ==
  "read: 3 quads, 2 contexts (default, safety), 2 unknown graphs"

end Usage

#print axioms Statements.ac09_classify
#print axioms Statements.ac09_classified_fixpoint
#print axioms Statements.ac09_classified_least
#print axioms Leanonia.Graph.matches_some_some
#print axioms Leanonia.Graph.classified_fixpoint
#print axioms Leanonia.Graph.entity_of_classified
#print axioms Leanonia.Classification.saturate_spec
#print axioms Leanonia.Graph.classify_has_iff
#print axioms Leanonia.Graph.mem_instances
#print axioms Leanonia.mem_classify
