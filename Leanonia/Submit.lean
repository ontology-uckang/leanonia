import Leanonia.Check
import Leanonia.Action

namespace Leanonia

def Path.propList {P : Type} : Path P → List P
  | .prop p => [p]
  | .inv p => [p]
  | .seq a b | .alternative a b => a.propList ++ b.propList
  | .plus a | .zeroOrMore a => a.propList

mutual

def ValueTest.propList {C P : Type} : ValueTest C P → List P
  | .not t => t.propList
  | .and a b => a.propList ++ b.propList
  | .or a b => a.propList ++ b.propList
  | .property path t => path.propList ++ t.propList
  | _ => []

def Test.propList {C P : Type} : Test C P → List P
  | .each t | .minCountOf _ t | .maxCountOf _ t => t.propList
  | .equals p | .disjoint p | .lessThan p | .lessThanOrEquals p => [p]
  | .not t => t.propList
  | _ => []

end

mutual

def ValueTest.classList {C P : Type} : ValueTest C P → List C
  | .isA c => [c]
  | .fits (.entity c) => [c]
  | .not t => t.classList
  | .and a b => a.classList ++ b.classList
  | .or a b => a.classList ++ b.classList
  | .property _ t => t.classList
  | _ => []

def Test.classList {C P : Type} : Test C P → List C
  | .each t | .minCountOf _ t | .maxCountOf _ t => t.classList
  | .not t => t.classList
  | _ => []

end

mutual

def ValueTest.readsIris {C P : Type} : ValueTest C P → Bool
  | .oneOf _ | .minLength _ | .maxLength _ | .pattern _ _ _ => true
  | .not t => t.readsIris
  | .and a b => a.readsIris || b.readsIris
  | .or a b => a.readsIris || b.readsIris
  | .property _ t => t.readsIris
  | _ => false

def Test.readsIris {C P : Type} : Test C P → Bool
  | .each t | .minCountOf _ t | .maxCountOf _ t => t.readsIris
  | .not t => t.readsIris
  | _ => false

end

def Condition.propList {C P : Type} : Condition C P → List P
  | .some path t => path.propList ++ t.propList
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
  | .subjectsOf p | .objectsOf p => [p]

def Target.classList {C P : Type} : Target C P → List C
  | .classes cs => cs
  | .subjectsOf _ | .objectsOf _ => []

structure Reads (S : Schema) where
  properties : List S.Property
  classes : List S.Class
  iris : Bool

def Rule.reads {S : Schema} (r : Rule S.Class S.Property) : Reads S :=
  { properties := r.target.propList ++ r.path.propList ++ r.when.propList ++ r.test.propList
    classes := r.target.classList ++ r.test.classList ++ r.when.classList
    iris := r.test.readsIris || r.when.readsIris }

namespace Graph
variable {S : Schema}

def propRows (g : Graph S) (p : S.Property) : List (NodeId × Cell) :=
  g.facts.filterMap (fun f =>
      if f.prop == p then some (f.subject, f.slot.map id (S.range f.prop).encode) else none) ++
    g.misfits.filterMap fun m =>
      if m.prop == p then some (m.subject, Slot.filled m.value) else none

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

variable {O : Ontology}

def Binding.baseReads (b : Bind O) : Reads O.base :=
  { properties := b.when.propList, classes := O.base.classes, iris := b.when.readsIris }

def Reads.ofClass {S : Schema} (c : S.Class) : Reads S :=
  { properties := [], classes := [c], iris := false }

def Binding.touched (b : Bind O) (base : Changes O.base) (before after : Graphs O)
    (names : Bool) : Bool :=
  b.baseReads.touches base ||
    (Reads.ofClass b.leftClass).touches
      ((before.aspects b.left).changes (after.aspects b.left) names) ||
    (Reads.ofClass b.rightClass).touches
      ((before.aspects b.right).changes (after.aspects b.right) names)

structure LocalCheck (O : Ontology) where
  rules : List (Context O.Aspect × String)
  bindings : List String
  findings : List (Finding O)

def contextCheck (c : Context O.Aspect) (g g' : Graph (O.schemaOf c)) (iri iri' : NodeId → IRI)
    (names : Bool) : List String × List (Finding O) :=
  let changed := g.changes g' names
  let selected := (O.schemaOf c).allRules.filter (·.reads.touches changed)
  let idx := Check.Index.build g
  let idx' := Check.Index.build g'
  (selected.map (·.name), selected.flatMap fun r => (idx'.candidates r.target).filterMap fun e =>
    match Check.judge idx' iri' r e with
    | some detail =>
      if (Check.judge idx iri r e).isNone then some (Finding.rule c r e detail) else none
    | none => none)

def newVoidFindings (d d' : Dataset O) (c : Context O.Aspect) : List (Finding O) :=
  let old := (Check.Index.build (d.graphs.get c)).mixedSlots d.live
  let idx' := Check.Index.build (d'.graphs.get c)
  ((idx'.mixedSlots d'.live).filter (!old.contains ·)).map (voidFinding c idx')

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
  let bound := bindingCheck before after d.iri d'.iri names
  { rules := parts.flatMap fun part => part.2.1.map (part.1, ·)
    bindings := bound.1
    findings := parts.flatMap (·.2.2) ++ O.contexts.flatMap (newVoidFindings d d') ++
      (d'.eventFindings.filter fun f => !old.contains f).map Finding.event ++ bound.2 }

inductive Step (O : Ontology) where
  | submit (action : Action O) (args : Args)
  | commit (event : IRI)
  | abort (event : IRI)

inductive Outcome (O : Ontology) where
  | accepted (after : Dataset O) (added : Records O) (checked : LocalCheck O)
  | rejected (tried : Dataset O) (added : Records O) (checked : LocalCheck O)
  | error (reasons : List String)

def Datatype.kind : Datatype → String
  | .string => "a string"
  | .langString => "a language-tagged string"
  | .boolean => "a boolean"
  | .integer => "an integer"
  | .decimal => "a decimal"
  | .date => "a date"
  | .dateTime => "a date-time"
  | .dateTimeStamp => "a date-time with a time zone"

def Range.kind {S : Schema} : Range S.Class → String
  | .string | .text => "a string"
  | .langString => "a language-tagged string"
  | .boolean => "a boolean"
  | .integer => "an integer"
  | .decimal => "a decimal"
  | .date => "a date"
  | .dateTime => "a date-time"
  | .dateTimeStamp => "a date-time with a time zone"
  | .datatypes allowed => " or ".intercalate (allowed.map Datatype.kind)
  | .quantity _ => "a quantity"
  | .entity c => Util.article (S.className c)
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
            else some (s!"argument {name}: {i.val} is not " ++
              s!"{Util.article (O.base.className c)} in the current state")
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
    else if d.statuses.contains (n, .committed) then
      some s!"event {event.val} is already committed"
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

def Dataset.apply (d : Dataset O) : Step O → Outcome O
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

theorem apply_extends (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (h : d.apply step = .accepted d' r lc) :
    d' = d.append r ∧ d.Extends d' := by
  obtain ⟨rfl, -⟩ := apply_accepted d step d' r lc h
  exact ⟨rfl, d.append_extends r⟩

end Leanonia
