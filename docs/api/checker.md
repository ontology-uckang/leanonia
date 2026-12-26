# Check data

`check` finds the violations and the pending voids of a dataset. `Report` turns its result into the table or the JSON that the `check` command prints. `check` is defined in `Leanonia/Check.lean`, `Report` in `Leanonia/Report.lean`, the meaning in `Leanonia/Semantics.lean` and `Leanonia/Event.lean`, and the theorems in `Leanonia/CheckSound.lean`.

The Lean examples on this page use the plant example (`examples/plant/Plant.lean`). The commands run from the repository root.

## `check`

`check (d : Dataset O) : Check.Result O` checks the current state of `d` (see [data.md](data.md#the-current-state)). `Check.Result` has three fields:

| Field | Type | Holds |
|---|---|---|
| `violations` | `List (Finding O)` | Every violation (see [Findings](#findings)) |
| `pending` | `List (Pending O)` | Every void that the current state still holds |
| `entities` | `Nat` | The number of distinct entities that have a class or a cell in the current state of some context |

`check` builds `violations` from four parts, in this order:

1. For each context in the order of `Ontology.contexts`, each entity of the context in the current state, and each rule in the order of `Schema.allRules`, a `rule` finding when the rule fails for the entity.
2. For each context, a `voidWithValue` finding for each stored slot of an entity in the current state that holds a void and a filled value.
3. An `event` finding for each problem in the event records.
4. A `binding` finding for each binding and entity for which the binding fails.

`Pending` has four fields: `context`, `entity`, `slot` (the property), and `void`. A void that two slots hold gives two entries. A pending void fails no rule (see [How each slot state counts](schema.md#how-each-slot-state-counts)).

The report sorts the rows again (see [The table report](#the-table-report)).

```lean
open Leanonia Plant in
#guard (check dataset).violations.length == 1 && (check dataset).pending.isEmpty &&
  (check dataset).entities == 6

open Leanonia Plant in
#guard (Report.of dataset (check dataset)).table ==
  "checked: 6 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  " ++
    "Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)\n" ++
  "pending: 0\n"
```

The `check` command prints the same table for the Lean data of the plant example:

```text
$ lake exe plant check
checked: 6 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
```

## Findings

`Finding` is defined in `Leanonia/Check.lean`. Each constructor prints as one violation row, under the rule name in the table.

| `Finding` constructor | Found when | Rule name in the report |
|---|---|---|
| `rule context rule entity detail` | A rule fails for an entity | The rule's `name` |
| `voidWithValue context entity property voids values` | A stored slot of an entity in the current state holds a void together with a filled value | `void(<property name>)` |
| `event finding` | An event record has a problem (`EventFinding`) | See the next table |
| `binding b entity inLeft` | A binding fails for an entity. `inLeft` is true when the entity is in the left class. | `Binding.name`, such as `binding(DefectCause ~ Hazard)` |

`EventFinding` is defined in `Leanonia/Event.lean`.

| `EventFinding` constructor | Found when | Rule name in the report |
|---|---|---|
| `conflicting event` | The event has both statuses, `committed` and `aborted` | `status-conflict` |
| `overfilled void` | Two or more committed events fill the void, or one event fills it with two values | `fill-conflict` |
| `refused void event value` | One committed event fills the void, and `Dataset.admits` refuses the value | `fill-type` |

`Check.Detail` (`Leanonia/Check.lean`) is the evidence of a `rule` finding. Its constructors are `noValue`, `markedAbsent`, `tooFew found`, `tooMany found`, `failing values`, `mixed markers values`, `differs onlyHere onlyThere`, `shared values`, `unordered pairs`, and `negated`. [The table report](#the-table-report) gives the text of each.

The importer adds two more rule names to the report, `import` and `vocabulary`. They are not findings of `check` (see [Import diagnostics in the report](#import-diagnostics-in-the-report)).

## The meaning

These definitions in `Leanonia/Semantics.lean` state what `check` decides. They are propositions, and no code runs them.

| Definition | Holds when |
|---|---|
| `Graph.Holds g iri r e` | If `r.when` holds for entity `e` in the `Settled` reading (`Graph.When g iri true`), then `r.test` holds at `.node e` for the cells that `r.path` reaches from `e` (`Test.Holds` with the frame `g.frame iri`) |
| `Graph.Satisfies g iri r` | `Graph.Holds g iri r e` holds for every target `e` of `r` (`Graph.Targets`) |
| `Dataset.RulesHold d` | For every context and every rule of its `allRules`, the context's graph in `d.view` satisfies the rule |
| `Dataset.VoidsAlone d` | No entity in the current state has a stored slot with both a void and a filled value |
| `Dataset.EventsHold d` | No event is both committed and aborted, no void has two committed fills, and `Dataset.admits` accepts every single committed fill |
| `Dataset.BindingsHold d` | Every binding holds for every entity of `d.view` (`Graphs.Binds`) |
| `Dataset.Satisfies d` | A structure with four fields, `rules`, `voids`, `events`, and `bindings`, which hold the four conditions above |

`Dataset.EventsHold` is defined in `Leanonia/Event.lean`. Its fields are `statuses`, `fills`, and `accepted`.

`Graph.Reach` gives the cells that a path reaches, and `Graph.When g iri sure` gives the meaning of a condition in one of the two readings. `Graph.frame g iri` is the `Frame` that `Graph.Holds` gives to `Test.Holds`. It reads classes with `g.hasType`, IRIs with `iri`, and paths with `Graph.Reach g`. `ValueTest.Reads F sure t x` holds when the value test `t` passes `x` with the `hasType`, `iri`, and `reach` of `F`, and `ValueTest.Holds F t x` is its `Holds` reading. `ValueTest.Reads` and `Test.Reads` are defined together, because a nested shape `property path t` reads the test `t` at `x` with the cells `F.reach path x` (see [schema.md](schema.md#nested-shapes)). `Count.AtLeast` and `Count.AtMost` count distinct cells. [schema.md](schema.md#rules) describes each form in words.

Three theorems in `Leanonia/CheckSound.lean` connect `check` to `Dataset.Satisfies`:

- `check_sound d` proves that `(check d).violations = []` implies `d.Satisfies`.
- `check_complete d` proves that `d.Satisfies` implies `(check d).violations = []`.
- `check_settled d` proves that no violations and no pending voids imply `d.Satisfies` and that no slot of the current state holds a void.

[theorems.md](theorems.md) gives the full statements.

```lean
open Leanonia in
example {O : Ontology} (d : Dataset O) (h : (check d).violations = []) : d.Satisfies :=
  check_sound d h
```

### Voids that do not postpone a violation

A rule is pending when its test holds in the `Holds` reading and fails in the `Settled` reading. In two cases, the `Holds` reading does not count a void as a possible value. So `check` reports a violation that a fill of the void could remove:

- The `Holds` reading of a pair comparison reads filled values only, so it does not compare a void on either side. When the filled values fail the comparison, the rule is violated.
- A `seq` path ends at a void in its middle, because the next step starts only from a filled value. When the path then reaches no cell, a test such as `minCount 1` fails.

These rules have one form each:

```lean
{ name := "same-a-b", target := .classes [.part], path := .prop .a, test := .equals .b },
{ name := "sub-labelled", target := .classes [.part], path := .seq (.prop .sub) (.prop .label),
  test := .minCount 1 }
```

In this data, `p1` has `a` 1 and the void `v1` as `b`, and `p2` has the void `v2` as `sub`:

```text
@prefix n:    <http://example.org/p#> .
@prefix ex:   <http://example.org/p/data#> .
@prefix hrdf: <http://example.org/hrdf-core#> .
ex:v1 a hrdf:Void . ex:v2 a hrdf:Void .
ex:p1 a n:Part ; n:a 1 ; n:b ex:v1 ; n:sub ex:x1 .
ex:x1 n:label "x" .
ex:p2 a n:Part ; n:a 1 ; n:b 1 ; n:sub ex:v2 .
```

`check` reports both entities and lists both voids as pending:

```text
violations: 2
  context  entity                        rule          detail
  default  http://example.org/p/data#p1  same-a-b      differs from b: only here 1
  default  http://example.org/p/data#p2  sub-labelled  no value along sub/label
pending: 2
  context  entity                        void                          detail
  default  http://example.org/p/data#p1  http://example.org/p/data#v1  waiting for an event to fill b
  default  http://example.org/p/data#p2  http://example.org/p/data#v2  waiting for an event to fill sub
```

A fill of `v1` with 1, or of `v2` with an entity that has a label, would make the test hold. A nested shape gives the same verdicts. A void at the end of a path counts as [schema.md](schema.md#how-each-slot-state-counts) shows.

## The table report

`Report.of d (check d)` builds a `Report`. `Report.table` prints it as a table, `Report.json` prints it as JSON, and `Report.exitCode` returns the exit code. When the command reads files, `Report.addImport` adds the rows and sections of the importer. All four are defined in `Leanonia/Report.lean`.

The table has these sections, in this order:

| Section | Present | Content |
|---|---|---|
| `read:` | With files only | The number of quads after duplicates are removed, the contexts that hold quads, and the number of unknown graphs when there are any |
| `checked:` | Always | The number of entities, and every context of the ontology |
| `violations:` | Always | The number of violation rows, and the rows with columns `context`, `entity`, `rule`, and `detail` |
| `pending:` | Always | The number of pending voids, and the rows with columns `context`, `entity`, `void`, and `detail` |
| `unknown vocabulary:` | With files and without `--strict-vocabulary` | The number of rows, and the rows with columns `context`, `iri`, `used as`, `uses`, and `first entity` |

A section prints its column headings only when it has rows. Counts of 1,000 and more use commas. Each IRI is shortened with the longest namespace in `Ontology.prefixes` that it starts with, such as `ex:anomaly_71`. An IRI without a matching namespace prints in full. The `context` column holds a context name, or `-` for rows that belong to no single context: event rows, binding rows, and unknown graphs.

The report sorts violation rows by these keys, in order:

1. The context, in the order of `Ontology.contexts`, with `-` last.
2. The entity, by its full IRI.
3. The rule, by its position in `Schema.allRules`. A `void(p)` row comes after the rules of its context. Rows with context `-` come as `status-conflict`, `fill-conflict`, `fill-type`, and then bindings in the order of `Ontology.bindings`. Rows from the importer come before the other rows of the same context and entity.
4. The detail text.

Pending rows sort by context, entity, void, and property IRI. Unknown vocabulary rows sort by context, `used as`, and IRI.

The `detail` text of a `rule` finding depends on its evidence. `value(s)` stands for `1 value` or `<n> values`. When the rule has a `message`, the row prints `<message> (<evidence>)`, such as `a member may hold at most 2 loans (3 values, at most 2 allowed)`.

| Evidence | Detail text |
|---|---|
| `noValue`, path `.prop p` | `slot missing without a marker` |
| `noValue`, another path | `no value along <path>` |
| `markedAbsent`, test `minCount n` | `marked absent, at least <n> value(s) required` |
| `markedAbsent`, test `minCountOf n t` | `marked absent, at least <n> matching <t> required` |
| `tooFew found`, test `minCount n` | `<found> value(s), at least <n> required` |
| `tooFew found`, test `minCountOf n t` | `<found> value(s) matching <t>, at least <n> required` |
| `tooMany found`, test `maxCount n` | `<found> value(s), at most <n> allowed` |
| `tooMany found`, test `maxCountOf n t` | `<found> value(s) matching <t>, at most <n> allowed` |
| `failing values`, test `each t` | `value <value> fails <t>`, or `values <value>, <value> fail <t>`. For a nested shape, each value is one at which the nested test fails. |
| `mixed markers values` | `<markers> together with <values>`, where each marker prints as `unknown` or `absent` |
| `differs onlyHere onlyThere`, test `equals p` | `differs from <p>: only here <values>; only there <values>`. A part without values is left out. |
| `shared values`, test `disjoint p` | `shares <values> with <p>` |
| `unordered pairs`, test `lessThan p` | `<x> is not below <y> (<p>)`, one part for each failing pair, joined by `, ` |
| `unordered pairs`, test `lessThanOrEquals p` | `<x> is above <y> (<p>)`, one part for each failing pair |
| `unordered pairs`, a pair without an order | `<x> has no order with <y> (<p>)` |
| `negated`, test `not t` | `the negated test is satisfied` |

In a pair comparison, `<x>` is a value that the path reaches and `<y>` is a value of `p`.

The other rows have these detail texts:

| Rule | Detail text |
|---|---|
| `void(p)` | `void ex:vibration_21 together with 2.5 MilliM-PER-SEC` |
| `status-conflict` | `committed and aborted` |
| `fill-conflict` | `2 committed events fill it: ex:ev_measure_31a (3.1 MilliM-PER-SEC), ex:ev_measure_31b (3.4 MilliM-PER-SEC)` |
| `fill-type` | `<event> fills it with <value>: <reasons>`, where the reasons are joined by `; ` |
| `binding(...)` | `<class> in <aspect> but no <class> in <aspect>`, followed by ` (when <condition>)` when the binding has a condition |

A `fill-type` row gives each reason why `Dataset.admits` refuses the value, from every context:

| Reason | Means |
|---|---|
| `<node> is not in the current state` | The value names an entity that is not in the current state |
| `accepts <class> only` | The void declares `accepts` for a class, and the value is not an entity of it |
| `<entity> <property> needs <range>` | A slot that holds the void has a range that the value does not fit |

For example, `ex:ev_assign_41 fills it with ex:anomaly_40: accepts Equipment only; ex:anomaly_41 onEquipment needs Equipment`.

The text form of values, tests, paths, and conditions is fixed:

| Form | Printed as |
|---|---|
| Strings | `"low"`, or `"Presse"@de` with a language tag |
| Numbers, booleans, and dates | `-0.4`, `true`, `2026-05-01` |
| Date-times | The lexical form in UTC with `Z`, such as `2026-03-02T18:00:00Z`, or without a time zone, such as `2026-03-01T08:00:30.25` |
| Quantities | `<number> <unit local name>`, such as `85.0 DEG_C` |
| Literals of other datatypes, and malformed literals | `"<lexical>"^^<datatype local name>` |
| Nodes | The shortened IRI |
| Value tests | `type <class>`, `range <range>`, `unit in (<units>)`, `>= <k>`, `<= <k>`, `> <k>`, `< <k>`, `in (<values>)`, `length >= <n>`, `length <= <n>`, `characters in (<intervals>), length <min> to <max>` or `characters in (<intervals>), length >= <min>`, `not (<t>)`, `(<a>) and (<b>)`, `(<a>) or (<b>)`, and `(<path> has <test>)` for a nested shape |
| Tests in a nested shape | `at least <n> value(s)`, `at most <n> value(s)`, `each value <t>`, `at least <n> value(s) matching <t>`, `at most <n> value(s) matching <t>`, `a stated slot`, `no value next to a marker`, `the same values as <p>`, `no value of <p>`, `values below <p>`, `values not above <p>`, `not (<t>)` |
| Ranges in `range <range>` | `string`, `text`, `langString`, `boolean`, `integer`, `decimal`, `date`, `dateTime`, `dateTimeStamp`, `quantity`, the class name, `entity`, and the datatypes of `datatypes` joined by ` or `, such as `integer or decimal` |
| Intervals of a `pattern` | `A-Z`, or one character such as `-`. A character up to U+0020, and U+007F, prints as its code, such as `U+0020` for a space |
| Paths | `p`, `^p`, `<a>/<b>`, `(<a>\|<b>)`, `(<a>)+`, `(<a>)*` |
| Conditions | `always`, `type <class>`, `<path> <test>`, `not (<c>)`, `(<a>) and (<b>)`, `(<a>) or (<b>)` |

This TriG file, `report.trig`, has a violation in each of the four contexts and one pending void:

```trig
@prefix plant: <http://example.org/plant#> .
@prefix ex:    <http://example.org/plant/data#> .
@prefix qudt:  <http://qudt.org/schema/qudt/> .
@prefix unit:  <http://qudt.org/vocab/unit/> .
@prefix hrdf:  <http://example.org/hrdf-core#> .
@prefix mnt:   <http://example.org/plant/maintenance#> .
@prefix qlt:   <http://example.org/plant/quality#> .
@prefix sft:   <http://example.org/plant/safety#> .

ex:press_7 a plant:Equipment ;
    plant:label "Press 7" .

ex:anomaly_71 a plant:Anomaly ;
    plant:onEquipment ex:press_7 ;
    plant:temperature [ qudt:numericValue 86.5 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ qudt:numericValue -0.4 ; qudt:unit unit:MilliM-PER-SEC ] .

ex:anomaly_72 a plant:Anomaly ;
    plant:temperature [ qudt:numericValue 61.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration ex:reading_72 .

ex:reading_72 a hrdf:Void .

GRAPH <http://example.org/plant/graph/maintenance> {
    ex:anomaly_71 a mnt:Failure ;
        mnt:failureMode 3 .
}

GRAPH <http://example.org/plant/graph/quality> {
    ex:anomaly_71 a qlt:DefectCause ;
        qlt:defectType "warping" ;
        qlt:affectedUnits -3 .
}

GRAPH <http://example.org/plant/graph/safety> {
    ex:anomaly_71 a sft:Hazard ;
        sft:severity "severe" .
}
```

```text
$ lake exe plant check report.trig
read: 23 quads, 4 contexts (default, maintenance, quality, safety)
checked: 3 entities in 4 contexts (default, maintenance, quality, safety)
violations: 5
  context      entity         rule                        detail
  default      ex:anomaly_71  vibration-nonnegative       value -0.4 MilliM-PER-SEC fails >= 0
  default      ex:anomaly_72  slot(onEquipment)           slot missing without a marker
  maintenance  ex:anomaly_71  range(failureMode)          value 3 fails range string
  quality      ex:anomaly_71  affected-units-nonnegative  value -3 fails >= 0
  safety       ex:anomaly_71  severity-scale              value "severe" fails in ("low", "medium", "high")
pending: 1
  context  entity         void           detail
  default  ex:anomaly_72  ex:reading_72  waiting for an event to fill vibration
unknown vocabulary: 0
```

This schema has rules with three pair comparisons, two text tests, a `not`, and an `alternative` path. `batch_1` passes every rule, `batch_2` fails six rules, and `batch_3` has neither an operator nor an approver:

```lean
import Leanonia

namespace Batch
open Leanonia

def bt (s : String) : IRI := ⟨"http://example.org/batch#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/batch/data#" ++ s⟩

inductive Class where
  | batch
  deriving DecidableEq, Repr

inductive Property where
  | started | finished | operator | approver | site | plannedSite | code | hold
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/batch/shapes#"
  Class := Class
  Property := Property
  classes := [.batch]
  properties := [.started, .finished, .operator, .approver, .site, .plannedSite, .code, .hold]
  classIri
    | .batch => bt "Batch"
  propertyIri
    | .started => bt "started"
    | .finished => bt "finished"
    | .operator => bt "operator"
    | .approver => bt "approver"
    | .site => bt "site"
    | .plannedSite => bt "plannedSite"
    | .code => bt "code"
    | .hold => bt "hold"
  range
    | .started | .finished => .dateTimeStamp
    | .operator | .approver | .site | .plannedSite => .anyEntity
    | .code => .string
    | .hold => .boolean
  rules := [
    { name := "finish-after-start", target := .classes [.batch], path := .prop .started,
      test := .lessThan .finished },
    { name := "approver-not-operator", target := .classes [.batch], path := .prop .operator,
      test := .disjoint .approver },
    { name := "planned-site", target := .classes [.batch], path := .prop .site,
      test := .equals .plannedSite },
    { name := "code-format", target := .classes [.batch], path := .prop .code,
      test := .each (.pattern [('A', 'Z'), ('0', '9'), ('-', '-')] 4 (some 12)) },
    { name := "code-length", target := .classes [.batch], path := .prop .code,
      test := .each (.maxLength 8) },
    { name := "no-hold", target := .classes [.batch], path := .prop .hold,
      test := .not (.minCount 1) },
    { name := "signed", target := .classes [.batch],
      path := .alternative (.prop .operator) (.prop .approver), test := .minCount 1 } ]

abbrev ontology : Ontology := .single "batch" schema
  [("bt", "http://example.org/batch#"), ("ex", "http://example.org/batch/data#")]

#guard ontology.problems == []

def records : Records ontology where
  base := [
    node (ex "batch_1") [.batch]
      [has .started (DateTime.utc 2026 3 1 8 0), has .finished (DateTime.utc 2026 3 1 17 30),
       has .operator (ex "kim"), has .approver (ex "lee"),
       has .site (ex "plant_a"), has .plannedSite (ex "plant_a"), has .code "B-0001"],
    node (ex "batch_2") [.batch]
      [has .started (DateTime.utc 2026 3 2 18 0), has .finished (DateTime.utc 2026 3 2 9 0),
       has .operator (ex "kim"), has .approver (ex "kim"),
       has .site (ex "plant_a"), has .plannedSite (ex "plant_b"), has .code "b-17-rework",
       has .hold true],
    node (ex "batch_3") [.batch] [has .code "B-0003"] ]

def dataset : Dataset ontology := records.build

#eval IO.println (Report.of dataset (check dataset)).table

end Batch
```

The `#eval` prints this table:

```text
checked: 3 entities in 1 context (default)
violations: 7
  context  entity      rule                   detail
  default  ex:batch_2  finish-after-start     2026-03-02T18:00:00Z is not below 2026-03-02T09:00:00Z (finished)
  default  ex:batch_2  approver-not-operator  shares ex:kim with approver
  default  ex:batch_2  planned-site           differs from plannedSite: only here ex:plant_a; only there ex:plant_b
  default  ex:batch_2  code-format            value "b-17-rework" fails characters in (A-Z, 0-9, -), length 4 to 12
  default  ex:batch_2  code-length            value "b-17-rework" fails length <= 8
  default  ex:batch_2  no-hold                the negated test is satisfied
  default  ex:batch_3  signed                 no value along (operator|approver)
pending: 0
```

A rule with a nested shape gives one row for each target entity that fails it. Add these rules to the `rules` of the Factory schema in [schema.md](schema.md#write-a-schema-in-five-steps). The first requires a label on the equipment of an anomaly, and the other two require a temperature whether that equipment has a label or not:

```lean
    { name := "equipment-labelled", target := .classes [.anomaly], path := .prop .onEquipment,
      test := .each (.property (.prop .label) (.minCount 1)) },
    { name := "labelled-has-temperature", target := .classes [.anomaly],
      path := .prop .temperature, test := .minCount 1,
      when := .some (.prop .onEquipment) (.property (.prop .label) (.minCount 1)) },
    { name := "unlabelled-has-temperature", target := .classes [.anomaly],
      path := .prop .temperature, test := .minCount 1,
      when := .not (.some (.prop .onEquipment) (.property (.prop .label) (.minCount 1))) }
```

In these records, `press_2` has no label, and the label of `press_3` is a void:

```lean
def ex (s : String) : IRI := ⟨"http://example.org/factory/data#" ++ s⟩

def records : Records ontology where
  base := [
    node (ex "press_1") [.equipment] [has .label "Press 1"],
    node (ex "press_2") [.equipment] [absent .label],
    node (ex "press_3") [.equipment] [void .label (ex "label_3")],
    node (ex "anomaly_1") [.anomaly] [has .onEquipment (ex "press_1"), absent .temperature],
    node (ex "anomaly_2") [.anomaly] [has .onEquipment (ex "press_2"), absent .temperature],
    node (ex "anomaly_3") [.anomaly] [has .onEquipment (ex "press_3"), absent .temperature] ]

def dataset : Dataset ontology := records.build

#eval IO.println (Report.of dataset (check dataset)).table
```

The `#eval` prints this table:

```text
checked: 6 entities in 1 context (default)
violations: 3
  context  entity        rule                        detail
  default  ex:anomaly_1  labelled-has-temperature    marked absent, at least 1 value required
  default  ex:anomaly_2  equipment-labelled          value ex:press_2 fails (label has at least 1 value)
  default  ex:anomaly_2  unlabelled-has-temperature  marked absent, at least 1 value required
pending: 1
  context  entity      void        detail
  default  ex:press_3  ex:label_3  waiting for an event to fill label
```

`anomaly_2` fails `equipment-labelled` once, and the detail names the equipment that has no label. `anomaly_3` has no row. `equipment-labelled` is pending for it, and neither condition holds for it, because each one fails for some fill of the void. The pending row names `ex:press_3`, the entity that holds the void, and not the anomaly. [schema.md](schema.md#nested-shapes) gives the verdicts of nested shapes.

## The JSON report

`check --json` prints one JSON object. Its keys come in this order:

| Key | Present | Value |
|---|---|---|
| `read` | With files only | An object with `quads`, `contexts`, and `unknownGraphs` |
| `contexts` | Always | The names of all contexts |
| `entities` | Always | The number of entities |
| `violations` | Always | An array of objects with `context`, `entity`, `rule`, and `detail` |
| `pending` | Always | An array of objects with `context`, `entity`, `void`, and `property` |
| `unknown` | With files only | An array of objects with `context`, `iri`, `usedAs`, `uses`, and `entity`. It is `[]` with `--strict-vocabulary`. |

The keys `entity`, `void`, `property`, and `iri` hold full IRIs. `property` is the IRI of the property that holds the void. In `unknown`, `entity` is the first entity that used the IRI. The `detail` text is the same as in the table, with shortened IRIs. Numbers have no commas. Rows come in the order of the table.

```text
$ lake exe plant check --json
{
  "contexts": ["default", "maintenance", "quality", "safety"],
  "entities": 6,
  "violations": [
    {"context": "-", "entity": "http://example.org/plant/data#anomaly_80", "rule": "binding(DefectCause ~ Hazard)", "detail": "Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)"}
  ],
  "pending": []
}
```

```text
$ lake exe library check LeanoniaTest/data/vocabulary.trig --json
{
  "read": {"quads": 11, "contexts": ["default"], "unknownGraphs": 2},
  "contexts": ["default"],
  "entities": 2,
  "violations": [],
  "pending": [],
  "unknown": [
    {"context": "default", "iri": "http://example.org/library#nickname", "usedAs": "predicate", "uses": 3, "entity": "http://example.org/library/data#ann"},
    {"context": "-", "iri": "http://example.org/library/graph/acquisition", "usedAs": "graph", "uses": 3, "entity": "http://example.org/library/data#order_1"},
    {"context": "-", "iri": "http://example.org/library/graph/finance", "usedAs": "graph", "uses": 1, "entity": "http://example.org/library/data#order_1"}
  ]
}
```

## Import diagnostics in the report

When `check` reads files, the importer finds problems that it cannot store in a dataset. `Report.addImport` turns them into rows. The importer does not store the statement that a diagnostic names, so a slot that the statement was meant to fill can also fail `slot(p)`.

| Diagnostic | Without `--strict-vocabulary` | With `--strict-vocabulary` |
|---|---|---|
| A class or predicate IRI that no context declares | One `unknown vocabulary` row per context, IRI, and use as type or predicate, with the number of uses and the first entity | One `vocabulary` violation per context, entity, use, and IRI: `unknown predicate <IRI>` or `unknown type <IRI>` |
| A class or predicate IRI that another context declares | One `vocabulary` violation per context, entity, use, and IRI: `predicate <IRI>, declared in <context>` or `type <IRI>, declared in <context>` | The same |
| A named graph that is not the `graphIri` of an aspect | One `unknown vocabulary` row with context `-`, `used as` `graph`, the number of quads as uses, and the first entity | One `vocabulary` violation with the graph IRI as the entity: `unknown graph, <n> quads not checked` |
| Malformed data | One `import` violation with the message | The same |

The importer does not read the quads of an unknown graph. The `import` messages are:

- `rdf:type needs a class IRI`
- `hrdf:accepts needs a class IRI`
- `hrdf:fills needs a node, not a literal`
- `an event fills one slot with one value; found <n> hrdf:fills and <n> hrdf:with`
- `hrdf:begins needs a node, not a literal`
- `hrdf:ends needs a node, not a literal`
- `hrdf:status must be hrdf:Committed or hrdf:Aborted`

An `import` row of a statement has the statement's context. An `import` row of an event has context `-`.

`--strict-vocabulary` needs at least one file, because Lean data has no unknown vocabulary. These runs read `LeanoniaTest/data/vocabulary.trig` with the library executable. The file has an unknown predicate, `lib:nickname`, and two unknown graphs:

```text
$ lake exe library check LeanoniaTest/data/vocabulary.trig
read: 11 quads, 1 context (default), 2 unknown graphs
checked: 2 entities in 1 context (default)
violations: 0
pending: 0
unknown vocabulary: 3
  context  iri                                           used as    uses  first entity
  default  lib:nickname                                  predicate  3     ex:ann
  -        http://example.org/library/graph/acquisition  graph      3     ex:order_1
  -        http://example.org/library/graph/finance      graph      1     ex:order_1
$ lake exe library check LeanoniaTest/data/vocabulary.trig --strict-vocabulary
read: 11 quads, 1 context (default), 2 unknown graphs
checked: 2 entities in 1 context (default)
violations: 4
  context  entity                                        rule        detail
  default  ex:ann                                        vocabulary  unknown predicate lib:nickname
  default  ex:bob                                        vocabulary  unknown predicate lib:nickname
  -        http://example.org/library/graph/acquisition  vocabulary  unknown graph, 3 quads not checked
  -        http://example.org/library/graph/finance      vocabulary  unknown graph, 1 quad not checked
pending: 0
```

This file, `contexts.trig`, uses vocabulary of other contexts and one unknown predicate, `qlt:inspector`:

```trig
@prefix plant: <http://example.org/plant#> .
@prefix ex:    <http://example.org/plant/data#> .
@prefix qudt:  <http://qudt.org/schema/qudt/> .
@prefix unit:  <http://qudt.org/vocab/unit/> .
@prefix mnt:   <http://example.org/plant/maintenance#> .
@prefix qlt:   <http://example.org/plant/quality#> .
@prefix sft:   <http://example.org/plant/safety#> .

ex:press_51 a plant:Equipment ;
    plant:label "Press 51" ;
    sft:severity "low" .

ex:anomaly_51 a plant:Anomaly ;
    plant:onEquipment ex:press_51 ;
    plant:temperature [ qudt:numericValue 85.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ qudt:numericValue 2.0 ; qudt:unit unit:MilliM-PER-SEC ] .

GRAPH <http://example.org/plant/graph/maintenance> {
    ex:anomaly_51 a mnt:Failure ;
        mnt:failureMode "seal leak" ;
        plant:label "seal" .
}

GRAPH <http://example.org/plant/graph/quality> {
    ex:anomaly_51 a qlt:DefectCause ;
        qlt:defectType "porosity" ;
        qlt:inspector "Choi" ;
        sft:severity "high" .
}

GRAPH <http://example.org/plant/graph/safety> {
    ex:anomaly_51 a sft:Hazard , qlt:DefectCause ;
        sft:severity "high" .
}
```

```text
$ lake exe plant check contexts.trig
read: 21 quads, 4 contexts (default, maintenance, quality, safety)
checked: 2 entities in 4 contexts (default, maintenance, quality, safety)
violations: 4
  context      entity         rule        detail
  default      ex:press_51    vocabulary  predicate http://example.org/plant/safety#severity, declared in safety
  maintenance  ex:anomaly_51  vocabulary  predicate plant:label, declared in default
  quality      ex:anomaly_51  vocabulary  predicate http://example.org/plant/safety#severity, declared in safety
  safety       ex:anomaly_51  vocabulary  type http://example.org/plant/quality#DefectCause, declared in quality
pending: 0
unknown vocabulary: 1
  context  iri                                         used as    uses  first entity
  quality  http://example.org/plant/quality#inspector  predicate  1     ex:anomaly_51
```

## Exit codes

| Code | Means |
|---|---|
| 0 | The report has no violation rows. Pending voids and unknown vocabulary rows are allowed. |
| 1 | The report has at least one violation row, including `import` and `vocabulary` rows |
| 2 | No report. The arguments are wrong, a file cannot be read, a file has an unknown extension or a syntax error, a `--context` graph is not an aspect, or the ontology has a problem. |

`Report.exitCode` returns 0 or 1. With code 2, the command prints the errors on standard error and prints nothing on standard output:

```text
$ lake exe plant check examples/plant/line3.trig LeanoniaTest/data/broken.nq
LeanoniaTest/data/broken.nq:1:73: syntax error: expected '.' at the end of the statement, found the end of the line
$ lake exe plant check data.xyz
data.xyz: unknown format (use .nt, .nq, .ttl, .trig, .jsonld, .json, .csv)
```

Warnings about input that the importer ignores can come before these errors on standard error. A warning never changes the exit code. [commands.md](commands.md#warnings) lists the warnings.

[commands.md](commands.md) lists the arguments of `check` and the errors that stop every command.
