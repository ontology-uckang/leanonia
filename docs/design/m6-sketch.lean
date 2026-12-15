import Leanonia
import Plant

set_option autoImplicit false

namespace Leanonia

abbrev Bind (O : Ontology) := Binding O.base O.Aspect O.schema

theorem Schema.mem_supers_self (S : Schema) (c : S.Class) : c ∈ S.supers c := by
  unfold Schema.supers
  generalize S.classes.length = n
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => simp only [Nat.repeat]; exact List.mem_append_left _ ih

theorem Schema.isSubclass_self (S : Schema) (c : S.Class) : S.isSubclass c c = true := by
  simp [Schema.isSubclass, S.mem_supers_self c]

namespace Graphs
variable {O : Ontology}

def Active (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  (∃ c, gs.base.hasType e c = true) ∧ gs.base.When iri b.when e

def Binds (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  gs.Active iri b e →
    (gs.aspects b.left).hasType e b.leftClass = (gs.aspects b.right).hasType e b.rightClass

end Graphs

def Dataset.Active {O : Ontology} (d : Dataset O) (b : Bind O) (e : NodeId) : Prop :=
  d.view.Active d.iri b e

def Dataset.BindingsHold {O : Ontology} (d : Dataset O) : Prop :=
  ∀ b ∈ O.bindings, ∀ e, d.view.Binds d.iri b e

def Graph.members {S : Schema} (g : Graph S) (c : S.Class) : Std.HashSet NodeId :=
  Std.HashSet.ofList (g.types.filterMap fun (n, k) => if S.isSubclass k c then some n else none)

def Check.bindingFailures {O : Ontology} (base : Check.Index O.base) (gs : Graphs O)
    (iri : NodeId → IRI) (b : Bind O) : List (NodeId × Bool) :=
  let left := (gs.aspects b.left).members b.leftClass
  let right := (gs.aspects b.right).members b.rightClass
  (Util.dedup (gs.base.types.map (·.1))).filterMap fun e =>
    let inLeft := left.contains e
    if inLeft != right.contains e && base.when iri b.when e then some (e, inLeft) else none

theorem Graph.members_contains {S : Schema} (g : Graph S) (c : S.Class) (n : NodeId) :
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

theorem Graph.typed_iff {S : Schema} (g : Graph S) (e : NodeId) :
    e ∈ g.types.map (·.1) ↔ ∃ c, g.hasType e c = true := by
  simp only [List.mem_map, Graph.hasType_iff]
  constructor
  · rintro ⟨⟨n, k⟩, hmem, rfl⟩
    exact ⟨k, k, hmem, S.isSubclass_self k⟩
  · rintro ⟨_, k, hmem, -⟩
    exact ⟨(e, k), hmem, rfl⟩

theorem Check.mem_bindingFailures {O : Ontology} (gs : Graphs O) (iri : NodeId → IRI)
    (b : Bind O) (e : NodeId) (l : Bool) :
    (e, l) ∈ Check.bindingFailures (Check.Index.build gs.base) gs iri b ↔
      ¬ gs.Binds iri b e ∧ l = (gs.aspects b.left).hasType e b.leftClass := by
  simp only [Check.bindingFailures, List.mem_filterMap, Util.mem_dedup, Graph.members_contains,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Graphs.Binds, Graphs.Active, Graph.typed_iff]
  constructor
  · rintro ⟨e', hty, h⟩
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun hb => hc.1 (hb ⟨hty, (Check.Index.when_build _ _ _ _).mp hc.2⟩), rfl⟩
    · cases h
  · rintro ⟨hn, rfl⟩
    have hty : ∃ c, gs.base.hasType e c = true :=
      Classical.byContradiction fun h => hn fun ha => absurd ha.1 h
    have hw : gs.base.When iri b.when e :=
      Classical.byContradiction fun h => hn fun ha => absurd ha.2 h
    have hd : (gs.aspects b.left).hasType e b.leftClass ≠
        (gs.aspects b.right).hasType e b.rightClass :=
      fun heq => hn fun _ => heq
    refine ⟨e, hty, ?_⟩
    rw [ite_eq_left ⟨hd, (Check.Index.when_build _ _ _ _).mpr hw⟩]

theorem Check.not_mem_bindingFailures {O : Ontology} (gs : Graphs O) (iri : NodeId → IRI)
    (b : Bind O) (e : NodeId) :
    e ∉ (Check.bindingFailures (Check.Index.build gs.base) gs iri b).map (·.1) ↔
      gs.Binds iri b e := by
  simp only [List.mem_map, not_exists, not_and]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (e, _) ((Check.mem_bindingFailures gs iri b e _).mpr ⟨hn, rfl⟩) rfl
  · rintro hb ⟨e', l⟩ hm rfl
    exact ((Check.mem_bindingFailures gs iri b e' l).mp hm).1 hb

end Leanonia

namespace M6
open Leanonia

variable {O : Ontology}

structure Satisfies (d : Dataset O) : Prop where
  rules : d.RulesHold
  voids : d.VoidsAlone
  events : d.EventsHold
  bindings : d.BindingsHold

inductive Finding (O : Ontology) where
  | old (f : Leanonia.Finding O)
  | binding (b : Bind O) (entity : NodeId) (inLeft : Bool)

structure Result (O : Ontology) where
  violations : List (Finding O)
  pending : List (Pending O)
  entities : Nat

def bindingFindings (gs : Graphs O) (iri : NodeId → IRI) : List (Finding O) :=
  let base := Check.Index.build gs.base
  O.bindings.flatMap fun b =>
    (Check.bindingFailures base gs iri b).map fun (e, l) => .binding b e l

def check (d : Dataset O) : Result O :=
  let view := d.view
  let parts := O.contexts.map fun c =>
    let g := view.get c
    let idx := Check.Index.build g
    (Check.context d.iri c idx, idx.subjects)
  let found : List (Leanonia.Finding O) := parts.flatMap (·.1.1) ++
    O.contexts.flatMap (voidFindings d) ++ d.eventFindings.map .event
  { violations := found.map .old ++ bindingFindings view d.iri
    pending := parts.flatMap (·.1.2)
    entities := (Std.HashSet.ofList (parts.flatMap (·.2))).size }

theorem check_violations (d : Dataset O) :
    (check d).violations = (Leanonia.check d).violations.map .old ++ bindingFindings d.view d.iri :=
  rfl

theorem check_pending (d : Dataset O) : (check d).pending = (Leanonia.check d).pending := rfl

theorem bindingFindings_eq_nil_iff (gs : Graphs O) (iri : NodeId → IRI) :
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

theorem mem_check_binding (d : Dataset O) (b : Bind O) (e : NodeId) (l : Bool) :
    Finding.binding b e l ∈ (check d).violations ↔
      b ∈ O.bindings ∧ ¬ d.view.Binds d.iri b e ∧
        l = (d.view.aspects b.left).hasType e b.leftClass := by
  simp only [check_violations, bindingFindings, List.mem_append, List.mem_map, List.mem_flatMap,
    reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨b', hb', ⟨e', l'⟩, hm, h⟩
    cases h
    exact ⟨hb', (Check.mem_bindingFailures _ _ _ _ _).mp hm⟩
  · rintro ⟨hb, hm⟩
    exact ⟨b, hb, (e, l), (Check.mem_bindingFailures _ _ _ _ _).mpr hm, rfl⟩

theorem check_sound (d : Dataset O) : (check d).violations = [] → Satisfies d := by
  intro hv
  rw [check_violations, List.append_eq_nil_iff, List.map_eq_nil_iff] at hv
  have hold := Leanonia.check_sound d hv.1
  exact ⟨hold.rules, hold.voids, hold.events, (bindingFindings_eq_nil_iff _ _).mp hv.2⟩

theorem check_complete (d : Dataset O) : Satisfies d → (check d).violations = [] := by
  intro hs
  rw [check_violations, List.append_eq_nil_iff, List.map_eq_nil_iff]
  exact ⟨Leanonia.check_complete d ⟨hs.rules, hs.voids, hs.events⟩,
    (bindingFindings_eq_nil_iff _ _).mpr hs.bindings⟩

theorem check_settled (d : Dataset O) :
    (check d).violations = [] → (check d).pending = [] →
      Satisfies d ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p := by
  intro hv hp
  refine ⟨check_sound d hv, ?_⟩
  rw [check_violations, List.append_eq_nil_iff, List.map_eq_nil_iff] at hv
  rw [check_pending] at hp
  exact (Leanonia.check_settled d hv.1 hp).2

end M6

namespace Leanonia

def Binding.baseReads {O : Ontology} (b : Bind O) : Reads O.base :=
  { properties := b.when.propList, classes := O.base.classes, iris := b.when.readsIris }

def Reads.ofClass {S : Schema} (c : S.Class) : Reads S :=
  { properties := [], classes := [c], iris := false }

def Binding.touched {O : Ontology} (b : Bind O) (base : Changes O.base) (before after : Graphs O)
    (names : Bool) : Bool :=
  b.baseReads.touches base ||
    (Reads.ofClass b.leftClass).touches
      ((before.aspects b.left).changes (after.aspects b.left) names) ||
    (Reads.ofClass b.rightClass).touches
      ((before.aspects b.right).changes (after.aspects b.right) names)

end Leanonia

namespace M6
open Leanonia

variable {O : Ontology}

structure LocalCheck (O : Ontology) where
  rules : List (Context O.Aspect × String)
  bindings : List String
  findings : List (Finding O)

def bindingCheck (before after : Graphs O) (iri iri' : NodeId → IRI) (names : Bool) :
    List String × List (Finding O) :=
  let changed := before.base.changes after.base names
  let selected := O.bindings.filter (·.touched changed before after names)
  if selected.isEmpty then ([], []) else
    let idx := Check.Index.build before.base
    let idx' := Check.Index.build after.base
    (selected.map Binding.name, selected.flatMap fun b =>
      let old := Std.HashSet.ofList ((Check.bindingFailures idx before iri b).map (·.1))
      (Check.bindingFailures idx' after iri' b).filterMap fun (e, l) =>
        if old.contains e then none else some (.binding b e l))

def localCheck (d d' : Dataset O) : LocalCheck O :=
  let before := d.view
  let after := d'.view
  let names := d.names != d'.names
  let parts := O.contexts.map fun c =>
    (c, contextCheck c (before.get c) (after.get c) d.iri d'.iri names)
  let old := d.eventFindings
  let found : List (Leanonia.Finding O) := parts.flatMap (·.2.2) ++
    O.contexts.flatMap (newVoidFindings d d') ++
    (d'.eventFindings.filter fun f => !old.contains f).map Leanonia.Finding.event
  let bound := bindingCheck before after d.iri d'.iri names
  { rules := parts.flatMap fun part => part.2.1.map (part.1, ·)
    bindings := bound.1
    findings := found.map .old ++ bound.2 }

theorem localCheck_findings (d d' : Dataset O) :
    (localCheck d d').findings = (Leanonia.localCheck d d').findings.map .old ++
      (bindingCheck d.view d'.view d.iri d'.iri (d.names != d'.names)).2 :=
  rfl

inductive Outcome (O : Ontology) where
  | accepted (after : Dataset O) (added : Records O) (checked : LocalCheck O)
  | rejected (tried : Dataset O) (added : Records O) (checked : LocalCheck O)
  | error (reasons : List String)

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

def settle (d : Dataset O) (event : IRI) (status : Status) : Outcome O :=
  match settleProblem d event with
  | some message => .error [message]
  | none =>
    let r : Records O := { statuses := [(event, status)] }
    let after := d.append r
    let checked := localCheck d after
    if checked.findings.isEmpty then .accepted after r checked else .rejected after r checked

def apply (d : Dataset O) : Step O → Outcome O
  | .submit a args => submit d a args
  | .commit event => settle d event .committed
  | .abort event => settle d event .aborted

theorem apply_accepted (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (h : apply d step = .accepted d' r lc) :
    d' = d.append r ∧ (localCheck d d').findings = [] := by
  cases step with
  | submit a args =>
    simp only [apply, submit] at h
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
    simp only [apply] at h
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

theorem apply_extends (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (h : apply d step = .accepted d' r lc) :
    d' = d.append r ∧ d.Extends d' := by
  obtain ⟨rfl, -⟩ := apply_accepted d step d' r lc h
  exact ⟨rfl, d.append_extends r⟩

end M6

namespace Leanonia

theorem Graphs.Binds_frame {O : Ontology} {gs gs' : Graphs O} {iri iri' : NodeId → IRI}
    {b : Bind O}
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

theorem Binding.agree_of_not_touched {O : Ontology} (gs gs' : Graphs O) (iri iri' : NodeId → IRI)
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

end Leanonia

namespace M6
open Leanonia

variable {O : Ontology}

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

theorem localCheck_preserves_rules_voids_events (d d' : Dataset O)
    (hs : d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold) (hf : (localCheck d d').findings = []) :
    d'.RulesHold ∧ d'.VoidsAlone ∧ d'.EventsHold := by
  rw [localCheck_findings, List.append_eq_nil_iff, List.map_eq_nil_iff] at hf
  have h := Leanonia.localCheck_sound d d' ⟨hs.1, hs.2.1, hs.2.2⟩ hf.1
  exact ⟨h.rules, h.voids, h.events⟩

theorem localCheck_sound (d d' : Dataset O) (hs : Satisfies d)
    (hf : (localCheck d d').findings = []) : Satisfies d' := by
  have hkept := localCheck_preserves_rules_voids_events d d' ⟨hs.rules, hs.voids, hs.events⟩ hf
  rw [localCheck_findings, List.append_eq_nil_iff] at hf
  exact ⟨hkept.1, hkept.2.1, hkept.2.2,
    bindingCheck_sound _ _ _ _ _ iri_eq_of_names hs.bindings hf.2⟩

theorem apply_preserves (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : Satisfies d) (h : apply d step = .accepted d' r lc) :
    Satisfies d' :=
  localCheck_sound d d' hs (apply_accepted d step d' r lc h).2

end M6

namespace Leanonia

def Condition.show (S : Schema) (showIri : IRI → String) : Condition S.Class S.Property → String
  | .always => "always"
  | .is c => s!"type {S.className c}"
  | .some path t => s!"{Path.show S path} {ValueTest.show S showIri t}"
  | .not c => s!"not ({Condition.show S showIri c})"
  | .and a b => s!"({Condition.show S showIri a}) and ({Condition.show S showIri b})"
  | .or a b => s!"({Condition.show S showIri a}) or ({Condition.show S showIri b})"

end Leanonia

namespace M6
open Leanonia

variable {O : Ontology}

def rows (d : Dataset O) (findings : List (Finding O)) : List Row :=
  let short := Util.abbreviate O.prefixes
  let showValue (x : Value NodeId) := Value.show short (x.map d.iri)
  let (dashRank, dashContext) := contextLabel O none
  let dashRow (entity : NodeId) (ruleRank : Nat) (rule detail : String) : Row :=
    { contextRank := dashRank, context := dashContext, entity := d.iri entity, ruleRank, rule,
      detail }
  let side (a : O.Aspect) (c : (O.schema a).Class) : String :=
    s!"{(O.schema a).className c} in {O.contextName (.aspect a)}"
  findings.map fun
    | .old (.rule c r e detail) =>
      let S := O.schemaOf c
      let evidence := detail.text S short d.iri r
      let (contextRank, context) := contextLabel O (some c)
      { contextRank, context, entity := d.iri e
        ruleRank := (S.allRules.findIdx? (·.name == r.name)).getD 0, rule := r.name
        detail := if r.message.isEmpty then evidence else s!"{r.message} ({evidence})" }
    | .old (.voidWithValue c e p voids values) =>
      let S := O.schemaOf c
      let (contextRank, context) := contextLabel O (some c)
      { contextRank, context, entity := d.iri e, ruleRank := S.allRules.length
        rule := s!"void({S.propertyName p})"
        detail := ", ".intercalate (voids.map fun v => s!"void {short (d.iri v)}") ++
          s!" together with {", ".intercalate (values.map showValue)}" }
    | .old (.event (.conflicting ev)) => dashRow ev 0 "status-conflict" "committed and aborted"
    | .old (.event (.overfilled v)) =>
      let fills := d.committedFills v
      dashRow v 1 "fill-conflict"
        (s!"{Util.plural fills.length "committed event fills" "committed events fill"} it: " ++
          ", ".intercalate (fills.map fun (ev, x) => s!"{short (d.iri ev)} ({showValue x})"))
    | .old (.event (.refused v ev x)) =>
      dashRow v 2 "fill-type" (s!"{short (d.iri ev)} fills it with {showValue x}: " ++
        "; ".intercalate (fillReasons d short v x))
    | .binding b e inLeft =>
      let left := side b.left b.leftClass
      let right := side b.right b.rightClass
      let (has, lacks) := if inLeft then (left, right) else (right, left)
      let condition := match b.when with
        | .always => ""
        | c => s!" (when {Condition.show O.base short c})"
      dashRow e (3 + (O.bindings.map Binding.name).idxOf b.name) b.name
        s!"{has} but no {lacks}{condition}"

def reportOf (d : Dataset O) (result : Result O) : Report :=
  { Report.of d { violations := [], pending := result.pending, entities := result.entities } with
    violations := rows d result.violations }

def addImport (r : Report) (imported : Import.Imported O) (strict : Bool) : Report := Id.run do
  let short := Util.abbreviate O.prefixes
  let mut rows : Array Row := #[]
  let mut flagged : Std.HashSet (Nat × IRI × Import.Position × IRI) := {}
  let mut vocab : Array VocabRow := #[]
  let mut vocabIndex : Std.HashMap (Nat × IRI × Import.Position) Nat := {}
  let mut unknownGraphs := 0
  for dg in imported.diagnostics do
    let (contextRank, context) := contextLabel O dg.context
    let row (entity : IRI) (rule detail : String) : Row :=
      { contextRank, context, entity, ruleRank := 0, rule, detail }
    match dg.issue with
    | .malformed message => rows := rows.push (row dg.entity "import" message)
    | .unknownGraph g n =>
      unknownGraphs := unknownGraphs + 1
      if strict then
        rows := rows.push
          (row g "vocabulary" s!"unknown graph, {Util.plural n "quad" "quads"} not checked")
      else
        vocab := vocab.push
          { contextRank, context, iri := g, usedAs := "graph", uses := n, entity := dg.entity }
    | .foreign position iri owner =>
      unless flagged.contains (contextRank, dg.entity, position, iri) do
        flagged := flagged.insert (contextRank, dg.entity, position, iri)
        rows := rows.push (row dg.entity "vocabulary"
          s!"{position.name} {short iri}, declared in {O.contextName owner}")
    | .unknown position iri =>
      if strict then
        unless flagged.contains (contextRank, dg.entity, position, iri) do
          flagged := flagged.insert (contextRank, dg.entity, position, iri)
          rows := rows.push (row dg.entity "vocabulary" s!"unknown {position.name} {short iri}")
      else
        match vocabIndex.get? (contextRank, iri, position) with
        | some k => vocab := vocab.modify k fun v => { v with uses := v.uses + 1 }
        | none =>
          vocabIndex := vocabIndex.insert (contextRank, iri, position) vocab.size
          vocab := vocab.push { contextRank, context, iri, usedAs := position.name
                                uses := 1, entity := dg.entity }
  return { r with
    violations := r.violations.map (fun v => { v with ruleRank := v.ruleRank + 1 }) ++ rows.toList
    read := some { quads := imported.quads, contexts := imported.contexts.map O.contextName
                   unknownGraphs }
    unknown := if strict then none else some vocab.toList }

def stepReport (d : Dataset O) (title name : String) (arguments : List (String × String))
    (accepted : Bool) (after : Dataset O) (r : Records O) (lc : LocalCheck O) : StepReport :=
  let events := match r.statuses with
    | [] => r.events.map (EventRow.ofRecord (if accepted then "pending" else "rejected"))
    | settled => settled.map fun (ev, s) =>
      EventRow.ofRecord (if !accepted then "pending"
        else if s == .committed then "committed" else "aborted") (eventRecord d ev)
  { title, name, arguments, accepted, events
    rules := lc.rules.map (fun (c, rule) => (O.contextName c, rule)) ++ lc.bindings.map ("-", ·)
    changes := if accepted then (changes d after).mergeSort fun a b => a.order b != .gt else []
    reasons :=
      if accepted then [] else (rows after lc.findings).mergeSort fun a b => a.order b != .gt }

end M6

namespace Statements
open Leanonia

theorem ac09_check_sound :
    ∀ (O : Ontology) (d : Dataset O), (M6.check d).violations = [] → M6.Satisfies d :=
  fun _ d => M6.check_sound d

theorem ac09_check_complete :
    ∀ (O : Ontology) (d : Dataset O), M6.Satisfies d → (M6.check d).violations = [] :=
  fun _ d => M6.check_complete d

theorem ac09_check_settled :
    ∀ (O : Ontology) (d : Dataset O), (M6.check d).violations = [] → (M6.check d).pending = [] →
      M6.Satisfies d ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p :=
  fun _ d => M6.check_settled d

theorem ac09_preservation :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : M6.LocalCheck O),
      M6.Satisfies d → M6.apply d step = .accepted d' r lc → M6.Satisfies d' :=
  fun _ d step d' r lc hs h => M6.apply_preserves d step d' r lc hs h

theorem ac09_local_check :
    ∀ (O : Ontology) (d d' : Dataset O),
      M6.Satisfies d → (M6.localCheck d d').findings = [] → M6.Satisfies d' :=
  fun _ d d' hs hf => M6.localCheck_sound d d' hs hf

theorem ac06_prefix :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : M6.LocalCheck O),
      M6.apply d step = .accepted d' r lc → d' = d.append r ∧ d.Extends d' :=
  fun _ d step d' r lc h => M6.apply_extends d step d' r lc h

theorem ac07_activation :
    ∀ (O : Ontology) (d d' : Dataset O), d.view.base = d'.view.base → d.iri = d'.iri →
      ∀ (b : Binding O.base O.Aspect O.schema) (e : NodeId), d.Active b e ↔ d'.Active b e :=
  fun _ d d' hbase hiri _ _ => by simp only [Dataset.Active, Graphs.Active, hbase, hiri]

section Generic

example (O : Ontology) (d : Dataset O) (b : Binding O.base O.Aspect O.schema) (hb : b ∈ O.bindings)
    (e : NodeId) (ha : d.Active b e)
    (hl : (d.view.aspects b.left).hasType e b.leftClass = true)
    (hr : (d.view.aspects b.right).hasType e b.rightClass = false) : ¬ M6.Satisfies d :=
  fun hs => by simpa [hl, hr] using hs.bindings b hb e ha

example (O : Ontology) (d : Dataset O) (b : Binding O.base O.Aspect O.schema) (hb : b ∈ O.bindings)
    (e : NodeId) (ha : d.Active b e)
    (hl : (d.view.aspects b.left).hasType e b.leftClass = false)
    (hr : (d.view.aspects b.right).hasType e b.rightClass = true) : ¬ M6.Satisfies d :=
  fun hs => by simpa [hl, hr] using hs.bindings b hb e ha

end Generic

namespace BindingLevel

example (O : Ontology) (d : Dataset O) (h : O.bindings = []) :
    M6.Satisfies d ↔ d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold :=
  ⟨fun hs => ⟨hs.rules, hs.voids, hs.events⟩,
   fun hs => ⟨hs.1, hs.2.1, hs.2.2, fun b hb => absurd hb (by simp [h])⟩⟩

example (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : M6.LocalCheck O) (hs : d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold)
    (h : M6.apply d step = .accepted d' r lc) : d'.RulesHold ∧ d'.VoidsAlone ∧ d'.EventsHold :=
  M6.localCheck_preserves_rules_voids_events d d' hs (M6.apply_accepted d step d' r lc h).2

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

end Statements

namespace Usage
open Leanonia Plant

def activation {O : Ontology} (d : Dataset O) : String :=
  let v := d.view
  let idx := Check.Index.build v.base
  let short := Util.abbreviate O.prefixes
  let lines := (Util.dedup (v.base.types.map (·.1))).flatMap fun e => O.bindings.map fun b =>
    [short (d.iri e), b.name, toString (idx.when d.iri b.when e),
     toString ((v.aspects b.left).hasType e b.leftClass),
     toString ((v.aspects b.right).hasType e b.rightClass)]
  let header := ["entity", "binding", "active", "left", "right"]
  "\n".intercalate (Util.columns (header :: lines)) ++ "\n"

def samples : String := "docs/design/m6-samples/"

def checkOutput (files : List String) (json strict : Bool) : IO String := do
  match ← Import.read (files.map fun f => ({ path := samples ++ f } : Import.Source)) with
  | .error errors => return "\n".intercalate (errors.map (·.show)) ++ "\n"
  | .ok input =>
    let imported := Import.records ontology input
    let d := imported.records.build
    let report := M6.addImport (M6.reportOf d (M6.check d)) imported strict
    return (if json then report.json else report.table) ++ s!"exit {report.exitCode}\n"

def steps : Records ontology where
  base := [
    node (ex "press_9") [.equipment] [has .label "Press 9"],
    node (ex "anomaly_77") [.anomaly]
      [has .onEquipment (ex "press_9"), void .temperature (ex "reading_77"),
       has .vibration ⟨0.7, mmPerSec⟩],
    node (ex "anomaly_91") [.anomaly]
      [has .onEquipment (ex "press_9"), has .temperature ⟨91.0, degC⟩,
       has .vibration ⟨1.0, mmPerSec⟩],
    node (ex "anomaly_92") [.anomaly]
      [has .onEquipment (ex "press_9"), has .temperature ⟨92.0, degC⟩,
       has .vibration ⟨1.0, mmPerSec⟩],
    node (ex "anomaly_93") [.anomaly]
      [has .onEquipment (ex "press_9"), has .temperature ⟨93.0, degC⟩,
       has .vibration ⟨1.0, mmPerSec⟩] ]
  aspects
    | .maintenance => [
        node (ex "anomaly_91") [.failure] [has .failureMode "overheating"],
        node (ex "anomaly_93") [.failure] [has .failureMode "overheating"] ]
    | .quality => [
        node (ex "anomaly_91") [.defectCause] [has .defectType "warping"],
        node (ex "anomaly_93") [.defectCause] [has .defectType "warping"] ]
    | .safety => [
        node (ex "anomaly_77") [.hazard] [has .severity "high"],
        node (ex "anomaly_91") [.hazard] [has .severity "high"],
        node (ex "anomaly_92") [.hazard] [has .severity "high"],
        node (ex "anomaly_93") [.hazard] [void .severity (ex "severity_93")] ]
  events := [
    { id := ex "ev_77", fills := [(ex "reading_77", .lit (.quantity ⟨85.0, degC⟩))] },
    { id := ex "ev_91", begins := [ex "anomaly_91"] },
    { id := ex "ev_92", begins := [ex "anomaly_92"] },
    { id := ex "ev_93", fills := [(ex "severity_93", .lit (.string "medium"))] } ]

def stepData : Dataset ontology := steps.build

def stepTable (s : Step ontology) (title : String) : String :=
  let report (accepted : Bool) (after : Dataset ontology) (r : Records ontology)
      (lc : M6.LocalCheck ontology) :=
    runTable ontology.prefixes 1 [M6.stepReport stepData title "commit" [] accepted after r lc]
  match M6.apply stepData s with
  | .accepted after r lc => report true after r lc
  | .rejected tried r lc => report false tried r lc
  | .error reasons => "\n".intercalate reasons ++ "\n"

def expect (output : IO String) (expected : String) : IO Unit := do
  let got ← output
  unless got == expected do
    throw <| .userError s!"output differs:\n{got}"

#guard (M6.reportOf dataset (M6.check dataset)).table ==
  "checked: 4 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause " ++
    "in quality (when temperature >= 80.0 DEG_C)\n" ++
  "pending: 0\n"

#guard (M6.reportOf dataset (M6.check dataset)).json ==
  "{\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 4,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"-\", \"entity\": \"http://example.org/plant/data#anomaly_80\", \"rule\": " ++
    "\"binding(DefectCause ~ Hazard)\", \"detail\": \"Hazard in safety but no DefectCause in " ++
    "quality (when temperature >= 80.0 DEG_C)\"}\n" ++
  "  ],\n" ++
  "  \"pending\": []\n" ++
  "}\n"

#guard activation dataset ==
  "  entity         binding                         active  left   right\n" ++
  "  ex:press_1     binding(Failure ~ DefectCause)  true    false  false\n" ++
  "  ex:press_1     binding(DefectCause ~ Hazard)   false   false  false\n" ++
  "  ex:anomaly_85  binding(Failure ~ DefectCause)  true    true   true\n" ++
  "  ex:anomaly_85  binding(DefectCause ~ Hazard)   true    true   true\n" ++
  "  ex:anomaly_80  binding(Failure ~ DefectCause)  true    false  false\n" ++
  "  ex:anomaly_80  binding(DefectCause ~ Hazard)   true    false  true\n" ++
  "  ex:anomaly_79  binding(Failure ~ DefectCause)  true    false  false\n" ++
  "  ex:anomaly_79  binding(DefectCause ~ Hazard)   false   false  true\n"

#eval expect (checkOutput ["ac07/data.trig"] false false) <|
  "read: 106 quads, 3 contexts (default, quality, safety)\n" ++
  "checked: 12 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 6\n" ++
  "  context  entity                rule                            detail\n" ++
  "  default  ex:fahrenheit_hazard  unit(temperature)               value 185.0 DEG_F fails " ++
    "unit in (DEG_C)\n" ++
  "  -        ex:a79_both           binding(Failure ~ DefectCause)  DefectCause in quality but " ++
    "no Failure in maintenance\n" ++
  "  -        ex:a80_both           binding(Failure ~ DefectCause)  DefectCause in quality but " ++
    "no Failure in maintenance\n" ++
  "  -        ex:a80_hazard         binding(DefectCause ~ Hazard)   Hazard in safety but no " ++
    "DefectCause in quality (when temperature >= 80.0 DEG_C)\n" ++
  "  -        ex:a85_both           binding(Failure ~ DefectCause)  DefectCause in quality but " ++
    "no Failure in maintenance\n" ++
  "  -        ex:a85_hazard         binding(DefectCause ~ Hazard)   Hazard in safety but no " ++
    "DefectCause in quality (when temperature >= 80.0 DEG_C)\n" ++
  "pending: 1\n" ++
  "  context  entity          void             detail\n" ++
  "  default  ex:void_hazard  ex:reading_void  waiting for an event to fill temperature\n" ++
  "unknown vocabulary: 0\n" ++
  "exit 1\n"

#eval expect (checkOutput ["edge/05/data.trig"] false false) <|
  "read: 21 quads, 4 contexts (default, maintenance, quality, safety)\n" ++
  "checked: 2 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 4\n" ++
  "  context      entity         rule        detail\n" ++
  "  default      ex:press_51    vocabulary  predicate " ++
    "http://example.org/plant/safety#severity, declared in safety\n" ++
  "  maintenance  ex:anomaly_51  vocabulary  predicate plant:label, declared in default\n" ++
  "  quality      ex:anomaly_51  vocabulary  predicate " ++
    "http://example.org/plant/safety#severity, declared in safety\n" ++
  "  safety       ex:anomaly_51  vocabulary  type http://example.org/plant/quality#DefectCause, " ++
    "declared in quality\n" ++
  "pending: 0\n" ++
  "unknown vocabulary: 1\n" ++
  "  context  iri                                         used as    uses  first entity\n" ++
  "  quality  http://example.org/plant/quality#inspector  predicate  1     ex:anomaly_51\n" ++
  "exit 1\n"

#eval expect (checkOutput ["edge/05/data.trig"] false true) <|
  "read: 21 quads, 4 contexts (default, maintenance, quality, safety)\n" ++
  "checked: 2 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 5\n" ++
  "  context      entity         rule        detail\n" ++
  "  default      ex:press_51    vocabulary  predicate " ++
    "http://example.org/plant/safety#severity, declared in safety\n" ++
  "  maintenance  ex:anomaly_51  vocabulary  predicate plant:label, declared in default\n" ++
  "  quality      ex:anomaly_51  vocabulary  predicate " ++
    "http://example.org/plant/safety#severity, declared in safety\n" ++
  "  quality      ex:anomaly_51  vocabulary  unknown predicate " ++
    "http://example.org/plant/quality#inspector\n" ++
  "  safety       ex:anomaly_51  vocabulary  type http://example.org/plant/quality#DefectCause, " ++
    "declared in quality\n" ++
  "pending: 0\n" ++
  "exit 1\n"

#eval expect (checkOutput ["edge/06/data.trig"] false false) <|
  "read: 38 quads, 4 contexts (default, maintenance, quality, safety)\n" ++
  "checked: 4 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_63  binding(DefectCause ~ Hazard)  DefectCause in quality but no " ++
    "Hazard in safety (when temperature >= 80.0 DEG_C)\n" ++
  "pending: 0\n" ++
  "unknown vocabulary: 0\n" ++
  "exit 1\n"

#eval expect (checkOutput ["edge/06/data.trig"] true false) <|
  "{\n" ++
  "  \"read\": {\"quads\": 38, \"contexts\": [\"default\", \"maintenance\", \"quality\", " ++
    "\"safety\"], \"unknownGraphs\": 0},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 4,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"-\", \"entity\": \"http://example.org/plant/data#anomaly_63\", \"rule\": " ++
    "\"binding(DefectCause ~ Hazard)\", \"detail\": \"DefectCause in quality but no Hazard in " ++
    "safety (when temperature >= 80.0 DEG_C)\"}\n" ++
  "  ],\n" ++
  "  \"pending\": [],\n" ++
  "  \"unknown\": []\n" ++
  "}\n" ++
  "exit 1\n"

#guard (M6.reportOf stepData (M6.check stepData)).table ==
  "checked: 3 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 0\n" ++
  "pending: 2\n" ++
  "  context  entity         void            detail\n" ++
  "  default  ex:anomaly_77  ex:reading_77   waiting for an event to fill temperature\n" ++
  "  safety   ex:anomaly_93  ex:severity_93  waiting for an event to fill severity\n"

#guard match M6.apply stepData (.commit (ex "ev_77")) with
  | .rejected tried _ lc =>
    (M6.rows tried lc.findings).map (fun row => (row.context, row.entity, row.rule, row.detail)) ==
      [("-", ex "anomaly_77", "binding(DefectCause ~ Hazard)",
        "Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)")]
  | _ => false

#guard match M6.apply stepData (.commit (ex "ev_91")) with
  | .accepted _ _ lc => lc.findings.isEmpty
  | _ => false

#guard match M6.apply stepData (.commit (ex "ev_92")) with
  | .rejected tried _ lc =>
    (M6.rows tried lc.findings).map (fun row => (row.context, row.entity, row.rule, row.detail)) ==
      [("-", ex "anomaly_92", "binding(DefectCause ~ Hazard)",
        "Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)")]
  | _ => false

#guard match M6.apply stepData (.commit (ex "ev_77")) with
  | .rejected _ _ lc => lc.bindings == ["binding(DefectCause ~ Hazard)"]
  | _ => false

#guard match M6.apply stepData (.commit (ex "ev_93")) with
  | .accepted _ _ lc => lc.bindings == []
  | _ => false

#guard stepTable (.commit (ex "ev_77")) "commit ex:ev_77" ==
  "step 1: commit ex:ev_77\n" ++
  "result: rejected\n" ++
  "checked: 5 rules (default: slot(temperature), consistent(temperature), range(temperature), " ++
    "unit(temperature); -: binding(DefectCause ~ Hazard))\n" ++
  "events: 1\n" ++
  "  event     status   fills                        begins  ends\n" ++
  "  ex:ev_77  pending  ex:reading_77 := 85.0 DEG_C  -       -\n" ++
  "reasons: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_77  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause " ++
    "in quality (when temperature >= 80.0 DEG_C)\n" ++
  "run: rejected at step 1 of 1\n"

end Usage

#print axioms Statements.ac09_check_sound
#print axioms Statements.ac09_check_complete
#print axioms Statements.ac09_check_settled
#print axioms Statements.ac09_preservation
#print axioms Statements.ac09_local_check
#print axioms Statements.ac06_prefix
#print axioms Statements.ac07_activation
#print axioms Leanonia.Graphs.Binds_frame
#print axioms Leanonia.Binding.agree_of_not_touched
#print axioms Leanonia.Check.mem_bindingFailures
#print axioms M6.bindingCheck_sound
#print axioms M6.localCheck_preserves_rules_voids_events
#print axioms M6.localCheck_sound
#print axioms M6.apply_preserves
#print axioms M6.mem_check_binding
#print axioms M6.check_sound
#print axioms M6.check_complete
#print axioms M6.check_settled
