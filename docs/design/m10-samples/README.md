# leanonia

leanonia is an ontology library with proofs, for knowledge graph engineers who are new to Lean.

You write the classes, properties, and rules of an ontology once, as ordinary Lean enumerations and definitions. From that one schema, leanonia builds a checker for RDF, JSON-LD, and CSVW data and a SHACL export. Lean proofs in the library show that the checker reports a violation exactly when the exported SHACL shape does. A misspelled class or property name in the schema fails `lake build`.

The version is 0.1.0. The API can change between 0.x versions, and [CHANGELOG.md](CHANGELOG.md) records every change.

## Installation

You need these tools:

- elan, the Lean toolchain manager. It reads `lean-toolchain` and installs the Lean version that the project names.
- Lean 4.36.0 with Lake, its build tool. elan installs both.

leanonia depends on the Lean core library only. It does not use Mathlib or Batteries. You do not need Python to use the library. Python runs only the evaluation harness (see [Evaluation](#evaluation)).

To use leanonia in your own Lake project, add it to `lakefile.toml`:

```toml
[[require]]
name = "leanonia"
git = "https://github.com/<owner>/leanonia"
rev = "v0.1.0"
```

If you have a local clone of leanonia, use a path instead of `git` and `rev`. The path is relative to your project folder:

```toml
[[require]]
name = "leanonia"
path = "../leanonia"
```

Your project's `lean-toolchain` must contain `leanprover/lean4:v4.36.0`, the same version as leanonia. Lean does not load files that another Lean version compiled.

Run `lake build` in your project. Lake fetches leanonia into `.lake/packages/leanonia` and compiles the parts that your project imports. On the development computer (24 threads), the first build of a small project with a Git dependency took 17 s. Later builds compile only the files that you change.

## Run the examples

Clone the repository and build everything:

```text
git clone https://github.com/<owner>/leanonia
cd leanonia
lake build
```

A clean `lake build` compiles the library, its tests, and three example executables. It took 21 s on the development computer.

| Executable | Folder | What it shows |
|---|---|---|
| `plant` | `examples/plant/` | Equipment anomalies in a default context and three aspects (maintenance, quality, safety), two bindings, and classification by definitions |
| `library` | `examples/library/` | Loans and reservations as relation entities, events that fill a shared void, and actions with a loan limit |
| `caffeine` | `examples/caffeine/` | Caffeine HPLC analysis data with quantities in UO units |

Each executable checks its own Lean data when you give no file, and checks files when you name them:

```text
$ lake exe plant check examples/plant/line3.trig
read: 34 quads, 4 contexts (default, maintenance, quality, safety)
checked: 4 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
unknown vocabulary: 0
```

The exit code is 1 because the report has a violation. The context `-` marks a binding, a rule that spans two aspects.

The `run` command applies actions and event steps to the data in memory and reports what changed. It does not save the result:

```text
$ lake exe library run checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01 --then commit ex:ev_checkout_3
step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01
result: accepted
...
step 2: commit ex:ev_checkout_3
result: accepted
...
changes: 4
  context  entity     slot      before  after
  default  ex:loan_3  type      -       lib:Loan
  default  ex:loan_3  item      -       ex:book_2
  default  ex:loan_3  borrower  -       ex:alice
  default  ex:loan_3  dueDate   -       2026-05-01
run: accepted, 2 steps
```

Other commands work the same way on every executable:

```text
lake exe plant classify
lake exe plant shacl out --view examples/plant/line3.trig
lake exe library query current-loans
```

## First use

This section builds a project named `lab` with one aspect, `chem`, and checks a TriG file with it. The same project, with a path dependency, is the test case `evals/cases/consumer/`, and the evaluation harness builds and runs it.

### 1. Create a Lake project

```text
lake new lab exe.toml
cd lab
```

Lake writes `lakefile.toml`, `lean-toolchain`, and `Main.lean`. Open `lean-toolchain` and make sure that it contains `leanprover/lean4:v4.36.0`.

### 2. Add leanonia

Replace `lakefile.toml` with this content. It adds leanonia and a library `Lab` for your schema:

```toml
name = "lab"
version = "0.1.0"
defaultTargets = ["lab"]

[[require]]
name = "leanonia"
git = "https://github.com/<owner>/leanonia"
rev = "v0.1.0"

[[lean_lib]]
name = "Lab"

[[lean_exe]]
name = "lab"
root = "Main"
```

### 3. Write the schema

Write the schema in `Lab.lean`. Start from a copy of `examples/plant/Plant.lean`, which has a default context and three aspects. Keep the default context and one aspect, and rename the classes and properties:

<!-- src: evals/cases/consumer/Lab.lean -->
```lean
import Leanonia

namespace Lab
open Leanonia

def lab (s : String) : IRI := ⟨"http://example.org/lab#" ++ s⟩
def chem (s : String) : IRI := ⟨"http://example.org/lab/chem#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

namespace Base

inductive Class where
  | run
  deriving DecidableEq, Repr

inductive Property where
  | label | temperature
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/lab/shapes/default#"
  Class := Class
  Property := Property
  classes := [.run]
  properties := [.label, .temperature]
  classIri
    | .run => lab "Run"
  propertyIri
    | .label => lab "label"
    | .temperature => lab "temperature"
  range
    | .label => .string
    | .temperature => .quantity [degC]
  slots
    | .run => [.label, .temperature]
  rules := [
    { name := "temperature-max", target := .classes [.run], path := .prop .temperature,
      test := .each (.atMost (.quantity ⟨150.0, degC⟩)) } ]

end Base

namespace Chem

inductive Class where
  | reaction
  deriving DecidableEq, Repr

inductive Property where
  | product
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "chem"
  shapeNamespace := "http://example.org/lab/shapes/chem#"
  Class := Class
  Property := Property
  classes := [.reaction]
  properties := [.product]
  classIri
    | .reaction => chem "Reaction"
  propertyIri
    | .product => chem "product"
  range
    | .product => .string
  slots
    | .reaction => [.product]

end Chem

inductive Aspect where
  | chem
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "lab"
  base := Base.schema
  Aspect := Aspect
  aspects := [.chem]
  schema
    | .chem => Chem.schema
  graphIri
    | .chem => ⟨"http://example.org/lab/graph/chem"⟩
  prefixes := [("lab", "http://example.org/lab#"), ("chem", "http://example.org/lab/chem#"),
    ("ex", "http://example.org/lab/data#")]

def app : App ontology := {}

end Lab
```

Each context has its own `Class` and `Property` enumerations. A field such as `classIri` or `range` is a function, written as one `match` case per constructor. `slots` lists the properties that every entity of a class must state, with a value or a marker. `rules` adds rules of your own. The `chem` aspect stores its statements in the named graph that `graphIri` gives. [docs/api/schema.md](docs/api/schema.md) describes every field and every rule form.

### 4. Build and read the errors

Run `lake build`. The build checks the schema. These are the messages that Lean 4.36.0 prints for four common mistakes in `Lab.lean`.

A misspelled constructor, `.temprature` in place of `.temperature` in `range`:

```text
error: Lab.lean:35:6: Unknown constant `Lab.Base.Property.temprature`

Note: Inferred this name from the expected resulting type of `.temprature`:
  Property
```

A missing `match` case, with the `.temperature` line removed from `propertyIri`:

```text
error: Lab.lean:30:2: Missing cases:
Property.temperature
```

A constructor that the `properties` list leaves out, `properties := [.label]`:

```text
error: Lab.lean:21:23: could not synthesize default value for field 'properties_complete' of 'Leanonia.Schema' using tactics
error: Lab.lean:21:23: Tactic `decide` proved that the proposition
  Property.temperature ∈ [Property.label]
is false
```

A rule in the `chem` aspect that uses a property of the default context, `path := .prop .temperature`:

```text
error: Lab.lean:70:76: Unknown constant `Lab.Chem.Property.temperature`
```

### 5. Write the main function

Replace `Main.lean` with one definition that hands the command line to leanonia:

<!-- src: evals/cases/consumer/Main.lean -->
```lean
import Leanonia
import Lab

def main (args : List String) : IO UInt32 := Leanonia.cli Lab.ontology Lab.app args
```

### 6. Write a data file

Save this data as `data.trig`. It has a typo in one predicate, `lab:temprature`, and one void that waits for an event:

<!-- src: evals/cases/consumer/data.trig -->
```trig
@prefix lab:  <http://example.org/lab#> .
@prefix chem: <http://example.org/lab/chem#> .
@prefix qudt: <http://qudt.org/schema/qudt/> .
@prefix unit: <http://qudt.org/vocab/unit/> .
@prefix hrdf: <http://example.org/hrdf-core#> .
@prefix ex:   <http://example.org/lab/data#> .

ex:run_1 a lab:Run ;
    lab:label "Run 1" ;
    lab:temperature [ qudt:numericValue 65.0 ; qudt:unit unit:DEG_C ] .

ex:run_2 a lab:Run ;
    lab:label "Run 2" ;
    lab:temprature [ qudt:numericValue 70.0 ; qudt:unit unit:DEG_C ] .

ex:run_3 a lab:Run ;
    lab:label "Run 3" ;
    lab:temperature [ qudt:numericValue 160.0 ; qudt:unit unit:DEG_C ] .

ex:product_1 a hrdf:Void .

GRAPH <http://example.org/lab/graph/chem> {
    ex:run_1 a chem:Reaction ;
        chem:product ex:product_1 .
}
```

### 7. Check the data

```text
$ lake build
$ lake exe lab check data.trig
read: 18 quads, 2 contexts (default, chem)
checked: 3 entities in 2 contexts (default, chem)
violations: 2
  context  entity    rule               detail
  default  ex:run_2  slot(temperature)  slot missing without a marker
  default  ex:run_3  temperature-max    value 160.0 DEG_C fails <= 150.0 DEG_C
pending: 1
  context  entity    void          detail
  chem     ex:run_1  ex:product_1  waiting for an event to fill product
unknown vocabulary: 1
  context  iri             used as    uses  first entity
  default  lab:temprature  predicate  1     ex:run_2
```

The exit code is 1. A typo in the schema stops the build. A typo in the data is reported as unknown vocabulary, and the slot that it was meant to fill is reported as missing. Add `--json` to get the same report as JSON, and `--strict-vocabulary` to count unknown vocabulary as violations. [docs/api/commands.md](docs/api/commands.md) lists every option.

## Commands and exit codes

`Leanonia.cli` gives every executable the same commands. A file argument is any file in one of the [input formats](#input-formats). When you give no file, the command uses the Lean data in `App.data`.

| Command | Output | Exit codes |
|---|---|---|
| `vocab` | Every class and property IRI, one per line: context, `class` or `property`, IRI | 0 |
| `check [<file>...] [--json] [--strict-vocabulary]` | Violations, pending voids, and unknown vocabulary, as a table or as JSON | 0 no violations, 1 violations |
| `classify [<file>...] [--json]` | Class memberships that definitions derive | 0 |
| `quads <file>...` | The imported quads as N-Quads | 0 |
| `shacl <dir> [--view [<file>...]]` | `<context>.shapes.ttl` per context and, with `--view`, `<context>.view.nt` | 0 |
| `run <step> [--then <step>]... [<file>...] [--json]` | Each step's result, the rules it checked, its events, and its changes | 0 all steps accepted, 1 a step rejected |
| `query [<name or number> [<file>...]]` | The list of queries, or the rows of one query as CSV | 0 |

Every command returns 2 when it cannot do its work: a usage error, an unreadable file, a syntax error with its file name and line, an unknown `--context` graph, or a problem in the ontology itself. A command that returns 2 prints no report. Pending voids and unknown vocabulary do not change the exit code of `check`.

A step of `run` is an action name with `name=value` arguments, `commit <event IRI>`, or `abort <event IRI>`. Write a quantity argument in quotes, such as `"2.5 MilliM-PER-SEC"`. [docs/api/commands.md](docs/api/commands.md) gives the arguments and the output of each command.

## API

Import `Leanonia` and nothing else. The modules under `Leanonia/` are internal, and their split can change between 0.x versions. These documents describe the public names:

| Document | Names |
|---|---|
| [docs/api/schema.md](docs/api/schema.md) | `Schema`, `Range`, `Rule`, `Target`, `Path`, `Test`, `ValueTest`, `Condition`, `Definition`, `ClassExpr`, `Ontology`, `Ontology.single`, `Binding`, `Context` |
| [docs/api/data.md](docs/api/data.md) | `Records`, `node`, `has`, `unknown`, `absent`, `void`, `accepts`, `Event`, `Status`, `Dataset`, `Records.build`, `Dataset.append`, `Dataset.view` |
| [docs/api/checker.md](docs/api/checker.md) | `check`, `Finding`, `Report`, the table and JSON report, `Dataset.Satisfies` |
| [docs/api/actions.md](docs/api/actions.md) | `Action`, `Args`, `Step`, `Dataset.apply`, `Outcome`, `localCheck` |
| [docs/api/classification.md](docs/api/classification.md) | `classify`, `Graph.classify`, `Graph.Classified` |
| [docs/api/shacl.md](docs/api/shacl.md) | `Shacl.shapesTurtle`, `Shacl.render`, `Shacl.problems`, `Shacl.dataProblems` |
| [docs/api/queries.md](docs/api/queries.md) | `Query`, `Query.Term`, `Query.Atom`, `Query.run`, `Query.csv` |
| [docs/api/commands.md](docs/api/commands.md) | `App`, `cli`, `usage`, every command, its arguments, and its output |
| [docs/api/theorems.md](docs/api/theorems.md) | The theorems, their statements, and how to check their axioms |

The smallest program has an ontology, an `App`, and a `main`:

```lean
def app : App ontology := { data := records, actions := [checkout], queries := [] }

def main (args : List String) : IO UInt32 := Leanonia.cli ontology app args
```

## Input formats

`check`, `classify`, `quads`, `shacl --view`, `run`, and `query` read the same formats. The file extension selects the format.

| Format | Extensions | Contexts |
|---|---|---|
| N-Triples | `.nt` | Default context only |
| N-Quads | `.nq` | The graph IRI selects the aspect |
| Turtle | `.ttl` | Default context only |
| TriG | `.trig` | The graph IRI selects the aspect |
| JSON-LD 1.1 | `.jsonld`, `.json` | A named graph (`@graph` in a node with `@id`) selects the aspect |
| CSVW | `.csv` with `<name>.csv-metadata.json` or `csv-metadata.json` | `--context <graph IRI>` after the file selects the aspect |

[docs/api/data.md](docs/api/data.md) describes the Lean form of the same data. The graph IRI of an aspect is the value of `Ontology.graphIri`. The default graph is the default context. leanonia reads every file of one command before it converts any of them, so a void that one file declares can be filled by an event in another file.

Slot states and events use the H-RDF vocabulary in the namespace `http://example.org/hrdf-core#`:

| Data | RDF |
|---|---|
| Unknown value | A node of type `hrdf:Unknown`, such as `[ a hrdf:Unknown ]` |
| No value | The IRI `hrdf:Absent` |
| Void, a value that an event fills later | An IRI of type `hrdf:Void`, with optional `hrdf:accepts <class>` |
| Event | A node of type `hrdf:Event` with `hrdf:fills <void>`, `hrdf:with <value>`, `hrdf:begins <entity>`, `hrdf:ends <entity>` |
| Event status | `hrdf:status hrdf:Committed` or `hrdf:status hrdf:Aborted`. An event without a status is pending |

A quantity is a value node with `qudt:numericValue` and `qudt:unit`, where `qudt:` is `http://qudt.org/schema/qudt/`. `qudt:numericValue` accepts `xsd:integer`, `xsd:decimal`, and `xsd:double`, and leanonia reads each as an exact decimal. leanonia never converts units. A unit that the schema does not list for the property is a violation.

| RDF literal | Lean value |
|---|---|
| `xsd:string`, or a string without a datatype | `Literal.string` |
| A string with a language tag | `Literal.langString` |
| `xsd:boolean` (`true`, `false`, `1`, `0`) | `Literal.boolean` |
| `xsd:integer` | `Literal.integer` |
| `xsd:decimal` | `Literal.decimal`, with its digits after the point kept |
| `xsd:date` without a time zone | `Literal.date` |
| Any other datatype, a malformed lexical form, `xsd:double`, or a date with a time zone | `Literal.raw`, which fails a `range` rule |

The importers differ from the standards in these ways:

- leanonia does not fetch remote JSON-LD contexts. Save the context next to the document and refer to it by a relative path.
- JSON-LD features that leanonia does not support stop the import with a `not supported` error at the place of use: `@propagate: false`, `@import`, `@included`, `@json`, type-scoped contexts, and the `@id`, `@type`, `@graph`, and property-based `@index` containers.
- A JSON-LD key that does not expand to an IRI is an error. JSON-LD 1.1 drops such a key without a warning.
- A JSON number coerced to `xsd:decimal` keeps the digits you wrote, such as `"79.9"^^xsd:decimal`. JSON-LD 1.1 writes `"7.99E1"^^xsd:decimal`, which is not a valid decimal.
- A CSV cell that does not match its declared datatype keeps that datatype, such as `"twelve"^^xsd:integer`, and fails the `range` rule. CSVW turns such a cell into a string.
- An unknown property in CSVW metadata, such as `titel`, is an error. CSVW prints a warning and ignores it.
- CSVW `required` checks the value format only. `primaryKey` and `rowTitles` are accepted and not checked.
- `--context` is accepted after CSV files only. TriG, N-Quads, and JSON-LD name their graphs inside the file.
- leanonia does not read RDF 1.2 syntax. A relative IRI without `@base` resolves against the location of the file.
- leanonia does not pass the complete W3C test suites for these formats.

## SHACL export scope

`shacl <dir>` writes one SHACL Core shapes file per context, `<context>.shapes.ttl`. Each rule of the schema becomes one named shape, and so does each rule that leanonia derives from the schema: `slot(p)`, `consistent(p)`, `range(p)`, and `unit(p)`. Slot states are written with the H-RDF vocabulary, `sh:or`, and `sh:not`.

The export leaves out these parts of a check report, because SHACL Core cannot state a condition across contexts or over event records:

- bindings between aspects
- pending voids
- event findings: `void(p)`, `fill-conflict`, `fill-type`, and `status-conflict`
- vocabulary of another aspect in an aspect graph, and unknown vocabulary
- memberships derived by definitions. Rules apply to the classes that the data records, as `sh:targetClass` does

The agreement theorem covers the rendered current state, the file `<context>.view.nt` that `shacl <dir> --view [<file>...]` writes. It does not cover your input file. To get the same violations from pySHACL as from `check`, validate the `.view.nt` file with `inference="none"` and with rdflib's literal normalization turned off (`rdflib.NORMALIZE_LITERALS = False`).

`shacl` refuses to export, with exit code 2 and the name of each rule, when SHACL Core cannot state the rule's meaning:

- an inverse step after a step that can end at a marker, such as the path `madeBy/^madeBy`
- a `oneOf` that lists language-tagged strings
- a rule name or IRI that the export reserves, or a context name that cannot be a file name

`Schema.problems` rejects a `oneOf` that lists quantities, for every command. `shacl --view` also refuses Lean data whose literal would print as a different value.

If you validate your input file in place of the rendered view, pySHACL differs from `check` in these cases:

| Case | Input file | Rendered view |
|---|---|---|
| A committed event ended an entity, such as a returned loan | pySHACL still checks the ended entity | Same as `check` |
| `sh:in` compares terms, so `"007"`, `"1"`, and `"05.34"` differ from 7, true, and 5.34 | Extra violations | Same as `check` |
| Two blank-node unknown markers in one slot | pySHACL counts two values | Same as `check` |
| `"INF"`, `"1e5"`, `" 2.5"` as amounts | rdflib normalization removes some violations | Same as `check` with normalization off |
| A void node that has facts of its own | A path passes through the void | Same as `check` |
| Time zones, exponents, and spaces in literals | rdflib normalization removes violations | Same as `check` with normalization off |
| Dates with a year outside 1 to 9999 | Extra violations | Extra violations |
| `xsd:double` values such as `100.0000000000000001` | Rounded by rdflib | Same as `check` |
| Language tags that differ in case | rdflib ignores the case | rdflib ignores the case |
| `rdfs:subClassOf` triples in the data | They widen `sh:targetClass` and `sh:class` | Same as `check` |

To avoid these differences, validate the `--view` output, turn literal normalization off, and keep `rdfs:subClassOf` out of the data graph. Avoid dates outside the years 1 to 9999 and `oneOf` lists of language-tagged strings. [docs/api/shacl.md](docs/api/shacl.md) lists the shape that each rule form becomes.

## Theorems

`evals/Statements.lean` fixes the statement of each theorem, and `lake env lean evals/Statements.lean` checks that the library proves it. Each theorem uses only the axioms `propext`, `Classical.choice`, and `Quot.sound`. No proof uses `sorry`, `admit`, or `native_decide`.

| Theorem | Statement |
|---|---|
| `Leanonia.check_sound`, `check_complete` | `check d` reports no violation exactly when `d.Satisfies` holds. `d.Satisfies` means that every schema rule holds, that no slot holds a value and a void together, that every event rule holds, and that every binding holds |
| `Leanonia.Graph.mem_instances`, `classified_fixpoint`, `classified_least` | The classifier lists an entity under a class exactly when the least fixpoint of the definitions, started from the recorded types, contains it |
| `Leanonia.apply_preserves`, `localCheck_sound` | If `d.Satisfies` holds and `d.apply step` accepts the step, `d'.Satisfies` holds for the new dataset `d'` |
| `Leanonia.Shacl.shacl_agreement` | For a schema and data that `shacl` accepts, the SHACL Core model finds a violation of an exported rule's shape at a node exactly when `check` reports that rule for that entity |

To print the axioms of a theorem, add a line such as `#print axioms Leanonia.check_sound` to a Lean file that imports `Leanonia`, and run it with `lake env lean <file>`. [docs/api/theorems.md](docs/api/theorems.md) gives the full statements.

## Limitations

Schema and build:

- Lean's error messages are in English and can be long.
- In a list literal with more than 32 elements, Lean does not pass the expected type to the elements, so dot notation such as `.hplcRun` fails with `Unknown constant`. Split the list into typed sub-lists, as `analyses`, `preparation`, and `validation` do in `examples/caffeine/Caffeine.lean`.
- A definition reads only its own context.

Checking:

- leanonia reads all data into memory before it checks. It is meant for tens of thousands of objects at a time.
- Only the current state is checked. An entity that a committed event ended, such as a returned loan, is not checked.
- A condition with `not` is active on a void or unknown slot, because conditions judge the current values with two truth values.
- A binding has no pending state. A void never postpones a binding.

Events and actions:

- `run` does not save its result. Each command starts again from the files or the Lean data.
- `run` does not report import diagnostics. Vocabulary of another aspect in the input of `run` is dropped without a row.
- The local check of a step reports only new failures. A rule that already failed before the step is not reported again, even when the step makes it worse.
- `fill-type` (a value that the void does not accept) is judged for committed fills only.
- Each `commit` or `abort` step settles one event. An action that records several events can be rejected in an intermediate state.
- A submit is accepted when a pending event already fills the same void. The second `commit` is rejected.
- A step that changes types in the default context selects every binding for its local check.
- `abort` runs the local check too. With 10,000 events and 51,010 entities, one step took 133 ms.

Classification and queries:

- `classify` and `query` print no import diagnostics and no unknown vocabulary. A typo in a data file removes rows silently, so run `check` first.
- `classify` prints memberships of classes that have a definition. It does not print the superclasses of a derived class.
- A `plus` path over a long chain takes time that grows with the square of its length. A line of 4,000 equipment took 7 s to classify and about 3.6 s for a free-start `p+` query.
- A query number is the position of the query in `App.queries`, and it changes when you add or reorder queries. Use the name in scripts.
- A typo in a variable that only joins atoms is not a build error. The variable then joins nothing and the query returns more rows. A typo in a selected variable fails `decide` at build time.
- An IRI that contains a comma or a quote is quoted in CSV, as RFC 4180 requires, so a CSV reader sees it as a string.
- A query written as a constant gets its `selected` proof from `by decide`. A program that builds queries must prove `selected` itself.

Import:

- JSON-LD property-scoped contexts are processed again at every use, so time grows with the number of uses times the size of the context.
- An unreadable file prints the operating system's message as is. On Windows the message has two lines.

## Assumed behaviour

The specification left these questions open. leanonia follows the choice below in version 0.1.0, and a later 0.x version can change it after review:

- A slot in `slots` is satisfied by a value or by any marker (unknown, absent, or void). It is not a required property. To require a value, add a rule with `test := .minCount 1`.
- The caffeine example's RDF data writes each measurement as a QUDT value node. The importer does not read OBI-style value and unit statements.
- The four import differences under [Input formats](#input-formats) (undefined JSON-LD keys, decimal coercion, malformed CSV cells, unknown CSVW properties) are deliberate, so that input mistakes reach the report.
- The SHACL agreement is checked on the rendered view (`--view`), not on input files.
- `shacl` refuses rules that SHACL Core cannot state. `check` accepts them.
- A query path can use every `Path` form (`prop`, `inv`, `seq`, `plus`). A query variable matches filled values only, never a marker.

## Evaluation

The evaluation harness checks the acceptance criteria of the project:

```text
python -I -X utf8 evals/run.py
```

It needs Python 3.12 and runs on Windows, because it uses `taskkill` and the `tools/.venv/Scripts` folder. Three checks also need rdflib and pySHACL in a virtual environment:

```text
python -m venv tools/.venv
tools/.venv/Scripts/python -m pip install -r tools/requirements.txt
```

The harness runs `lake clean` and `lake build`, the gates, and every acceptance criterion, then prints a score and writes `evals/last.json`. `--only ac-13` runs one criterion after an incremental build. `--gate forbidden` runs the check for `sorry`, `admit`, and `native_decide` alone.

## Deployment, secrets, and environment variables

There is nothing to deploy. leanonia is a Lean library that you build on your own computer. It reads only the files that you name, writes only into the directory that you give `shacl`, and uses no network service, environment variable, or secret.

## Documentation

- [docs/api/](docs/api/) describes the public API in English.
- [docs/commentary/](docs/commentary/) explains the design in Korean, with code quoted from the source.
- [docs/design/](docs/design/) holds the design record of each milestone, in Korean.

## License

leanonia is licensed under the Apache License 2.0. See [LICENSE](LICENSE).
