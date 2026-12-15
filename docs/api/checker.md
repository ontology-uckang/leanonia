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

`Check.Detail` (`Leanonia/Check.lean`) is the evidence of a `rule` finding. Its constructors are `noValue`, `markedAbsent`, `tooFew found`, `tooMany found`, `failing values`, and `mixed markers values`. [The table report](#the-table-report) gives the text of each.

The importer adds two more rule names to the report, `import` and `vocabulary`. They are not findings of `check` (see [Import diagnostics in the report](#import-diagnostics-in-the-report)).

## The meaning

These definitions in `Leanonia/Semantics.lean` state what `check` decides. They are propositions, and no code runs them.

| Definition | Holds when |
|---|---|
| `Graph.Holds g iri r e` | If `r.when` holds for entity `e`, then `r.test` holds for the cells that `r.path` reaches from `e` (`Test.Holds`) |
| `Graph.Satisfies g iri r` | `Graph.Holds g iri r e` holds for every target `e` of `r` (`Graph.Targets`) |
| `Dataset.RulesHold d` | For every context and every rule of its `allRules`, the context's graph in `d.view` satisfies the rule |
| `Dataset.VoidsAlone d` | No entity in the current state has a stored slot with both a void and a filled value |
| `Dataset.EventsHold d` | No event is both committed and aborted, no void has two committed fills, and `Dataset.admits` accepts every single committed fill |
| `Dataset.BindingsHold d` | Every binding holds for every entity of `d.view` (`Graphs.Binds`) |
| `Dataset.Satisfies d` | A structure with four fields, `rules`, `voids`, `events`, and `bindings`, which hold the four conditions above |

`Dataset.EventsHold` is defined in `Leanonia/Event.lean`. Its fields are `statuses`, `fills`, and `accepted`.

`Graph.Reach` gives the cells that a path reaches, and `Graph.When` gives the meaning of a condition. `Count.AtLeast` and `Count.AtMost` count distinct cells. [schema.md](schema.md#rules) describes each form in words.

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
| `failing values`, test `each t` | `value <value> fails <t>`, or `values <value>, <value> fail <t>` |
| `mixed markers values` | `<markers> together with <values>`, where each marker prints as `unknown` or `absent` |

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
| Quantities | `<number> <unit local name>`, such as `85.0 DEG_C` |
| Literals of other datatypes, and malformed literals | `"<lexical>"^^<datatype local name>` |
| Nodes | The shortened IRI |
| Value tests | `type <class>`, `range <range>`, `unit in (<units>)`, `>= <k>`, `<= <k>`, `> <k>`, `< <k>`, `in (<values>)`, `not (<t>)`, `(<a>) and (<b>)`, `(<a>) or (<b>)` |
| Paths | `p`, `^p`, `<a>/<b>`, `(<a>)+` |
| Conditions | `always`, `type <class>`, `<path> <test>`, `not (<c>)`, `(<a>) and (<b>)`, `(<a>) or (<b>)` |

This report checks a TriG file with violations in four contexts and one pending void:

```text
$ lake exe plant check evals/cases/report/violations.trig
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
$ lake exe plant check evals/cases/edge/01/data.trig --json
{
  "read": {"quads": 15, "contexts": ["default"], "unknownGraphs": 1},
  "contexts": ["default", "maintenance", "quality", "safety"],
  "entities": 2,
  "violations": [],
  "pending": [],
  "unknown": [
    {"context": "default", "iri": "http://example.org/plant#operator", "usedAs": "predicate", "uses": 3, "entity": "http://example.org/plant/data#press_11"},
    {"context": "-", "iri": "http://example.org/plant/graph/finance", "usedAs": "graph", "uses": 2, "entity": "http://example.org/plant/data#anomaly_11"}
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

`--strict-vocabulary` needs at least one file, because Lean data has no unknown vocabulary. These runs read a file with an unknown predicate and an unknown graph:

```text
$ lake exe plant check evals/cases/edge/01/data.trig
read: 15 quads, 1 context (default), 1 unknown graph
checked: 2 entities in 4 contexts (default, maintenance, quality, safety)
violations: 0
pending: 0
unknown vocabulary: 2
  context  iri                                     used as    uses  first entity
  default  plant:operator                          predicate  3     ex:press_11
  -        http://example.org/plant/graph/finance  graph      2     ex:anomaly_11
$ lake exe plant check evals/cases/edge/01/data.trig --strict-vocabulary
read: 15 quads, 1 context (default), 1 unknown graph
checked: 2 entities in 4 contexts (default, maintenance, quality, safety)
violations: 3
  context  entity                                  rule        detail
  default  ex:anomaly_11                           vocabulary  unknown predicate plant:operator
  default  ex:press_11                             vocabulary  unknown predicate plant:operator
  -        http://example.org/plant/graph/finance  vocabulary  unknown graph, 2 quads not checked
pending: 0
```

This run reads a file that uses vocabulary of other contexts, and one unknown predicate:

```text
$ lake exe plant check evals/cases/edge/05/data.trig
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
$ lake exe plant check evals/cases/edge/09/valid.ttl evals/cases/edge/09/data.ttl
evals/cases/edge/09/data.ttl:9:1: syntax error: expected '.' at the end of the triples, found ex:anomaly_14
$ lake exe plant check data.xyz
data.xyz: unknown format (use .nt, .nq, .ttl, .trig, .jsonld, .json, .csv)
```

Warnings about input that the importer ignores can come before these errors on standard error. A warning never changes the exit code. [commands.md](commands.md#warnings) lists the warnings.

[commands.md](commands.md) lists the arguments of `check` and the errors that stop every command.
