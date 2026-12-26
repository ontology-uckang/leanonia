import Leanonia.Check
import Leanonia.Classify
import Leanonia.Import
import Leanonia.Submit

namespace Leanonia

namespace Util

def abbreviate (prefixes : List (String × String)) (i : IRI) : String :=
  let matching := prefixes.filter fun (_, ns) => i.val.startsWith ns && i.val.length > ns.length
  match matching.foldl (fun best (p, ns) => match best with
      | some (_, bns) => if ns.length > bns.length then some (p, ns) else best
      | none => some (p, ns)) none with
  | some (p, ns) => p ++ ":" ++ (i.val.drop ns.length).toString
  | none => i.val

def contextList (names : List String) : String :=
  Util.plural names.length "context" "contexts" ++
    (if names.isEmpty then "" else s!" ({", ".intercalate names})")

end Util

def Literal.show : Literal → String
  | .string s => "\"" ++ s ++ "\""
  | .langString s l => "\"" ++ s ++ "\"@" ++ l
  | .boolean b => toString b
  | .integer i => toString i
  | .decimal d => toString d
  | .date d => toString d
  | .dateTime t => t.lexical
  | .quantity q => s!"{q.value} {q.unit.localName}"
  | .rawQuantity v u => s!"{v.show} {(u.map IRI.localName).getD "(no unit)"}"
  | .raw lexical datatype => "\"" ++ lexical ++ "\"^^" ++ datatype.localName

def Value.show (showIri : IRI → String) : Value IRI → String
  | .node i => showIri i
  | .lit l => l.show

def Datatype.show : Datatype → String
  | .string => "string"
  | .langString => "langString"
  | .boolean => "boolean"
  | .integer => "integer"
  | .decimal => "decimal"
  | .date => "date"
  | .dateTime => "dateTime"
  | .dateTimeStamp => "dateTimeStamp"

def Range.show (S : Schema) : Range S.Class → String
  | .string => "string"
  | .text => "text"
  | .langString => "langString"
  | .boolean => "boolean"
  | .integer => "integer"
  | .decimal => "decimal"
  | .date => "date"
  | .dateTime => "dateTime"
  | .dateTimeStamp => "dateTimeStamp"
  | .datatypes allowed => " or ".intercalate (allowed.map Datatype.show)
  | .quantity _ => "quantity"
  | .entity c => S.className c
  | .anyEntity => "entity"

def charShow (ch : Char) : String :=
  if ch.val ≤ 32 || ch.val == 127 then "U+" ++ Util.hex4 ch.toNat else ch.toString

def intervalShow (r : Char × Char) : String :=
  if r.1 == r.2 then charShow r.1 else charShow r.1 ++ "-" ++ charShow r.2

def Path.show (S : Schema) : Path S.Property → String := Path.showWith S.propertyName

def ValueTest.operand {C P : Type} (t : ValueTest C P) (text : String) : String :=
  match t with
  | .property _ _ => text
  | _ => s!"({text})"

mutual

def ValueTest.show (S : Schema) (showIri : IRI → String) : ValueTest S.Class S.Property → String
  | .isA c => s!"type {S.className c}"
  | .fits r => s!"range {Range.show S r}"
  | .unitIn units => s!"unit in ({", ".intercalate (units.map IRI.localName)})"
  | .atLeast k => s!">= {k.show}"
  | .atMost k => s!"<= {k.show}"
  | .greaterThan k => s!"> {k.show}"
  | .lessThan k => s!"< {k.show}"
  | .oneOf values => s!"in ({", ".intercalate (values.map (Value.show showIri))})"
  | .minLength n => s!"length >= {n}"
  | .maxLength n => s!"length <= {n}"
  | .pattern allowed min max =>
    let length := match max with
      | some m => s!"length {min} to {m}"
      | none => s!"length >= {min}"
    s!"characters in ({", ".intercalate (allowed.map intervalShow)}), {length}"
  | .not t => s!"not {t.operand (ValueTest.show S showIri t)}"
  | .and a b =>
    s!"{a.operand (ValueTest.show S showIri a)} and {b.operand (ValueTest.show S showIri b)}"
  | .or a b =>
    s!"{a.operand (ValueTest.show S showIri a)} or {b.operand (ValueTest.show S showIri b)}"
  | .property path t => s!"({Path.show S path} has {Test.show S showIri t})"

def Test.show (S : Schema) (showIri : IRI → String) : Test S.Class S.Property → String
  | .minCount n => s!"at least {Util.plural n "value" "values"}"
  | .maxCount n => s!"at most {Util.plural n "value" "values"}"
  | .each t => s!"each value {ValueTest.show S showIri t}"
  | .minCountOf n t =>
    s!"at least {Util.plural n "value" "values"} matching {ValueTest.show S showIri t}"
  | .maxCountOf n t =>
    s!"at most {Util.plural n "value" "values"} matching {ValueTest.show S showIri t}"
  | .stated => "a stated slot"
  | .consistent => "no value next to a marker"
  | .equals p => s!"the same values as {S.propertyName p}"
  | .disjoint p => s!"no value of {S.propertyName p}"
  | .lessThan p => s!"values below {S.propertyName p}"
  | .lessThanOrEquals p => s!"values not above {S.propertyName p}"
  | .not t => s!"not ({Test.show S showIri t})"

end

def Condition.show (S : Schema) (showIri : IRI → String) : Condition S.Class S.Property → String
  | .always => "always"
  | .is c => s!"type {S.className c}"
  | .some path t => s!"{Path.show S path} {ValueTest.show S showIri t}"
  | .not c => s!"not ({Condition.show S showIri c})"
  | .and a b => s!"({Condition.show S showIri a}) and ({Condition.show S showIri b})"
  | .or a b => s!"({Condition.show S showIri a}) or ({Condition.show S showIri b})"

def Cell.show (showIri : IRI → String) (iri : NodeId → IRI) : Cell → String
  | .filled x => Value.show showIri (x.map iri)
  | .unknown _ => "unknown"
  | .absent => "absent"
  | .void v => s!"void {showIri (iri v)}"

def Check.Detail.text (S : Schema) (showIri : IRI → String) (iri : NodeId → IRI)
    (r : Rule S.Class S.Property) : Check.Detail → String
  | .noValue => match r.path with
    | .prop _ => "slot missing without a marker"
    | path => s!"no value along {Path.show S path}"
  | .markedAbsent => match r.test with
    | .minCountOf n t =>
      s!"marked absent, at least {n} matching {ValueTest.show S showIri t} required"
    | .minCount n => s!"marked absent, at least {Util.plural n "value" "values"} required"
    | _ => "marked absent"
  | .tooFew found =>
    let (need, what) := match r.test with
      | .minCount n => (n, "")
      | .minCountOf n t => (n, s!" matching {ValueTest.show S showIri t}")
      | _ => (0, "")
    s!"{Util.plural found "value" "values"}{what}, at least {need} required"
  | .tooMany found =>
    let (limit, what) := match r.test with
      | .maxCount n => (n, "")
      | .maxCountOf n t => (n, s!" matching {ValueTest.show S showIri t}")
      | _ => (0, "")
    s!"{Util.plural found "value" "values"}{what}, at most {limit} allowed"
  | .failing values =>
    let shown := ", ".intercalate (values.map fun x => Value.show showIri (x.map iri))
    let test := match r.test with
      | .each t => ValueTest.show S showIri t
      | _ => "the test"
    if values.length = 1 then s!"value {shown} fails {test}" else s!"values {shown} fail {test}"
  | .mixed markers values =>
    let markers := ", ".intercalate (markers.map (Cell.show showIri iri))
    let values := ", ".intercalate (values.map fun x => Value.show showIri (x.map iri))
    s!"{markers} together with {values}"
  | .differs onlyHere onlyThere =>
    let other := ", ".intercalate (r.test.others.map S.propertyName)
    let shown (values : List (Value NodeId)) :=
      ", ".intercalate (values.map fun x => Value.show showIri (x.map iri))
    let parts := (if onlyHere.isEmpty then [] else [s!"only here {shown onlyHere}"]) ++
      (if onlyThere.isEmpty then [] else [s!"only there {shown onlyThere}"])
    s!"differs from {other}: {"; ".intercalate parts}"
  | .shared values =>
    let other := ", ".intercalate (r.test.others.map S.propertyName)
    let shown := ", ".intercalate (values.map fun x => Value.show showIri (x.map iri))
    s!"shares {shown} with {other}"
  | .unordered pairs =>
    let other := ", ".intercalate (r.test.others.map S.propertyName)
    let word := match r.test with
      | .lessThanOrEquals _ => "is above"
      | _ => "is not below"
    let shown := pairs.map fun (x, y) =>
      let word := if (pairOrder? x y).isSome then word else "has no order with"
      s!"{Value.show showIri (x.map iri)} {word} {Value.show showIri (y.map iri)}"
    s!"{", ".intercalate shown} ({other})"
  | .negated => "the negated test is satisfied"

structure Row where
  contextRank : Nat
  context : String
  entity : IRI
  ruleRank : Nat
  rule : String
  detail : String

structure PendingRow where
  contextRank : Nat
  context : String
  entity : IRI
  void : IRI
  property : IRI
  propertyName : String

structure ReadLine where
  quads : Nat
  contexts : List String
  unknownGraphs : Nat

structure VocabRow where
  contextRank : Nat
  context : String
  iri : IRI
  usedAs : String
  uses : Nat
  entity : IRI

structure Report where
  prefixes : List (String × String)
  contexts : List String
  entities : Nat
  violations : List Row
  pending : List PendingRow
  read : Option ReadLine := none
  unknown : Option (List VocabRow) := none

def Row.order (a b : Row) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.entity.val b.entity.val).then <|
    (compare a.ruleRank b.ruleRank).then (compare a.detail b.detail)

def PendingRow.order (a b : PendingRow) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.entity.val b.entity.val).then <|
    (compare a.void.val b.void.val).then (compare a.property.val b.property.val)

def VocabRow.order (a b : VocabRow) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.usedAs b.usedAs).then
    (compare a.iri.val b.iri.val)

def contextLabel (O : Ontology) : Option (Context O.Aspect) → Nat × String
  | some c => (O.contexts.idxOf c, O.contextName c)
  | none => (O.contexts.length, "-")

def fillReasons {O : Ontology} (d : Dataset O) (short : IRI → String) (v : NodeId)
    (x : Value NodeId) : List String :=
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
          some (s!"{short (d.iri f.subject)} {S.propertyName f.prop} needs " ++
            Range.show S (S.range f.prop))
        else none
      | _ => none
    accepted ++ holders
  (notCurrent ++ inContexts).eraseDups

def rows {O : Ontology} (d : Dataset O) (findings : List (Finding O)) : List Row :=
  let short := Util.abbreviate O.prefixes
  let showValue (x : Value NodeId) := Value.show short (x.map d.iri)
  let (dashRank, dashContext) := contextLabel O none
  let dashRow (entity : NodeId) (ruleRank : Nat) (rule detail : String) : Row :=
    { contextRank := dashRank, context := dashContext, entity := d.iri entity, ruleRank, rule,
      detail }
  let side (a : O.Aspect) (c : (O.schema a).Class) : String :=
    s!"{(O.schema a).className c} in {O.contextName (.aspect a)}"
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
    | .event (.conflicting ev) => dashRow ev 0 "status-conflict" "committed and aborted"
    | .event (.overfilled v) =>
      let fills := d.committedFills v
      dashRow v 1 "fill-conflict"
        (s!"{Util.plural fills.length "committed event fills" "committed events fill"} it: " ++
          ", ".intercalate (fills.map fun (ev, x) => s!"{short (d.iri ev)} ({showValue x})"))
    | .event (.refused v ev x) =>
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

def ReadLine.of {O : Ontology} (imported : Import.Imported O) : ReadLine :=
  { quads := imported.quads, contexts := imported.contexts.map O.contextName
    unknownGraphs := (imported.diagnostics.filter fun dg => match dg.issue with
      | .unknownGraph .. => true
      | _ => false).size }

def ReadLine.text (l : ReadLine) : String :=
  let graphs := if l.unknownGraphs == 0 then ""
    else ", " ++ Util.plural l.unknownGraphs "unknown graph" "unknown graphs"
  s!"read: {Util.plural l.quads "quad" "quads"}, {Util.contextList l.contexts}{graphs}"

namespace Report

def exitCode (r : Report) : UInt32 := if r.violations.isEmpty then 0 else 1

def sorted (r : Report) : Report :=
  { r with violations := r.violations.mergeSort fun a b => a.order b != .gt
           pending := r.pending.mergeSort fun a b => a.order b != .gt
           unknown := r.unknown.map (·.mergeSort fun a b => a.order b != .gt) }

def of {O : Ontology} (d : Dataset O) (result : Check.Result O) : Report :=
  { prefixes := O.prefixes
    contexts := O.contexts.map O.contextName
    entities := result.entities
    violations := rows d result.violations
    pending := result.pending.map fun p =>
      let S := O.schemaOf p.context
      let (contextRank, context) := contextLabel O (some p.context)
      { contextRank, context, entity := d.iri p.entity, void := d.iri p.void
        property := S.propertyIri p.slot, propertyName := S.propertyName p.slot } }

def addImport {O : Ontology} (r : Report) (imported : Import.Imported O) (strict : Bool) :
    Report := Id.run do
  let short := Util.abbreviate O.prefixes
  let mut rows : Array Row := #[]
  let mut flagged : Std.HashSet (Nat × IRI × Import.Position × IRI) := {}
  let mut vocab : Array VocabRow := #[]
  let mut vocabIndex : Std.HashMap (Nat × IRI × Import.Position) Nat := {}
  for dg in imported.diagnostics do
    let (contextRank, context) := contextLabel O dg.context
    let row (entity : IRI) (rule detail : String) : Row :=
      { contextRank, context, entity, ruleRank := 0, rule, detail }
    match dg.issue with
    | .malformed message => rows := rows.push (row dg.entity "import" message)
    | .unknownGraph g n =>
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
    read := some (ReadLine.of imported)
    unknown := if strict then none else some vocab.toList }

end Report

def Util.columns (rows : List (List String)) : List String :=
  let widths := rows.foldl (fun ws row =>
      (ws ++ List.replicate (row.length - ws.length) 0).zipWith max (row.map String.length ++
        List.replicate (ws.length - row.length) 0)) []
  rows.map fun row =>
    let cells := row.zip widths
    let padded := (cells.dropLast.map fun (s, w) => s.pushn ' ' (w - s.length)) ++
      (cells.getLast?.map (·.1)).toList
    "  " ++ "  ".intercalate padded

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

def Util.jsonString (s : String) : String :=
  "\"" ++ s.foldl (fun acc ch => acc ++ match ch with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | ch => if ch.toNat < 0x20 then "\\u" ++ Util.hex4 ch.toNat else ch.toString) "" ++ "\""

def Util.jsonObject (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => Util.jsonString k ++ ": " ++ v) ++ "}"

def Util.jsonArray (items : List String) : String :=
  if items.isEmpty then "[]" else "[\n    " ++ ",\n    ".intercalate items ++ "\n  ]"

def ReadLine.json (l : ReadLine) : String :=
  Util.jsonObject [("quads", toString l.quads),
    ("contexts", "[" ++ ", ".intercalate (l.contexts.map Util.jsonString) ++ "]"),
    ("unknownGraphs", toString l.unknownGraphs)]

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

def groupRows {α : Type} (rows : List (NodeId × α)) : Std.HashMap NodeId (List α) :=
  rows.foldl (fun m (e, x) => m.insert e (m.getD e [] ++ [x])) {}

def changes {O : Ontology} (d d' : Dataset O) : List ChangeRow :=
  let before := d.view
  let after := d'.view
  O.contexts.flatMap fun c =>
    let S := O.schemaOf c
    let g := before.get c
    let g' := after.get c
    let ch := g.changes g' false
    let (contextRank, context) := contextLabel O (some c)
    let types := groupRows g.types
    let types' := groupRows g'.types
    let typeNames (m : Std.HashMap NodeId (List S.Class)) (e : NodeId) :
        List (Slot IRI (Value IRI)) :=
      ((m.getD e []).map fun k => Slot.filled (Value.node (S.classIri k))).eraseDups
    let typed := Util.dedup (ch.classes.flatMap fun k => g.classRows k ++ g'.classRows k)
    let typeRows := typed.filterMap fun e =>
      let b := typeNames types e
      let a := typeNames types' e
      if b == a then none
      else some { contextRank, context, entity := d'.iri e, slotRank := 0, slot := "type"
                  property := Rdf.rdf "type", before := b, after := a }
    let propRows := ch.properties.flatMap fun p =>
      let rows := g.propRows p
      let rows' := g'.propRows p
      let m := groupRows rows
      let m' := groupRows rows'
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

def eventRecord {O : Ontology} (d : Dataset O) (event : IRI) : Event IRI :=
  match d.find? event with
  | some n => match d.events.find? (·.id == n) with
    | some ev => ev.map d.iri
    | none => { id := event }
  | none => { id := event }

def stepReport {O : Ontology} (d : Dataset O) (title name : String)
    (arguments : List (String × String)) (accepted : Bool) (after : Dataset O) (r : Records O)
    (lc : LocalCheck O) : StepReport :=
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

def runTable (prefixes : List (String × String)) (steps : Nat) (reports : List StepReport) :
    String :=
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
    | some _ => s!"run: rejected at step {(reports.findIdx (!·.accepted)) + 1} of {steps}"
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

end Leanonia
