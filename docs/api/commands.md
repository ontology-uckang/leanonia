# The command line

`Leanonia.cli` gives an executable seven commands: `vocab`, `check`, `classify`, `quads`, `shacl`, `run`, and `query`. Every executable built with it accepts the same arguments. The examples in this document use the executables `library` and `plant` of this repository and run from the repository root.

| Name | Section | Defined in |
|---|---|---|
| `App`, `cli` | [Build an executable](#build-an-executable) | `Leanonia/Cli.lean` |
| `usage` | [The usage line](#the-usage-line) | `Leanonia/Cli.lean` |
| `Import.Format`, `Import.Source` | [File arguments](#file-arguments) | `Leanonia/Import.lean` |
| `Import.ReadError` | [Errors that stop every command](#errors-that-stop-every-command) | `Leanonia/Import.lean` |

## Build an executable

An `App O` holds what the commands need besides the ontology `O`:

| Field | Type | Default | Used by |
|---|---|---|---|
| `data` | `Records O` | `{}` | `check`, `classify`, `run`, `query`, and `shacl --view` when no file is given |
| `actions` | `List (Action O)` | `[]` | `run` |
| `queries` | `List (Query O)` | `[]` | `query` |

`cli O app args : IO UInt32` runs one command and returns its exit code. The `main` function of an executable is one line. This is `examples/library/LibraryMain.lean`:

```lean
import Leanonia
import Library

def main (args : List String) : IO UInt32 := Leanonia.cli Library.ontology Library.app args
```

`lakefile.toml` names the executable and the file that holds `main`:

```toml
[[lean_exe]]
name = "library"
srcDir = "examples/library"
root = "LibraryMain"
```

Run a command with `lake exe <executable> <command> ...`. [schema.md](schema.md) describes the ontology, [data.md](data.md) the records in `data`, [actions.md](actions.md) the actions, and [queries.md](queries.md) the queries.

## The usage line

`cli` prints this line to standard error, with exit code 2, when the arguments match no command. A usage error prints its message first, then this line. `Leanonia.usage` holds the text:

```text
usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] [--strict-vocabulary] | <exe> classify [<file> [--context <graph IRI>]]... [--json] | <exe> query [<query name or number> [<file> [--context <graph IRI>]]...] | <exe> quads (<file> [--context <graph IRI>])... | <exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...] | <exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>
```

The options of `check` and `classify` can come before, between, or after the files. An option given twice is a usage error, such as `--json is given twice`. An argument that starts with `--` and is not an option is a usage error, such as `unknown option --yaml`.

## Commands

### `vocab`

```text
<exe> vocab
```

`vocab` takes no other argument. It prints one line for each class and each property of each context: the context name, `class` or `property`, and the IRI, separated by tabs. The contexts come in the order of `Ontology.contexts`, and in each context the classes in the order of `classes` come before the properties in the order of `properties`.

```text
$ lake exe library vocab
default	class	http://example.org/library#Member
default	class	http://example.org/library#Item
default	class	http://example.org/library#Loan
default	class	http://example.org/library#Reservation
default	property	http://example.org/library#name
default	property	http://example.org/library#title
default	property	http://example.org/library#item
default	property	http://example.org/library#borrower
default	property	http://example.org/library#dueDate
default	property	http://example.org/library#reservedBy
default	property	http://example.org/library#recipient
```

The exit code is 0.

### `check`

```text
<exe> check [<file> [--context <graph IRI>]]... [--json] [--strict-vocabulary]
```

| Argument | Effect |
|---|---|
| `<file>` | Check the data in these files. Without files, check the Lean data in `App.data`. |
| `--json` | Print the report as JSON in place of the table. |
| `--strict-vocabulary` | Count unknown vocabulary and vocabulary of another aspect as violations. It needs files. Without files it is a usage error: `--strict-vocabulary needs files: the Lean data has no unknown vocabulary`. |

The table report has the sections `read`, `checked`, `violations`, `pending`, and `unknown vocabulary`. The Lean data has no import, so its report has no `read` and no `unknown vocabulary` section:

```text
$ lake exe library check
checked: 6 entities in 1 context (default)
violations: 0
pending: 0
$ lake exe plant check examples/plant/line3.trig
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
checked: 6 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
unknown vocabulary: 0
```

| Exit code | When |
|---|---|
| 0 | The report has no violation. Pending voids and unknown vocabulary do not change the exit code. |
| 1 | The report has a violation. With `--strict-vocabulary`, unknown vocabulary counts as a violation. |
| 2 | An error that stops every command, as described below. |

[checker.md](checker.md) describes every section, column, and JSON key of the report.

### `classify`

```text
<exe> classify [<file> [--context <graph IRI>]]... [--json]
```

`classify` prints the memberships that definitions derive, for the files or, without files, for the Lean data. `--json` prints them as JSON. `--strict-vocabulary` is a usage error: `--strict-vocabulary belongs to check`. With files, the report starts with a `read` line:

```text
$ lake exe plant classify examples/plant/line3.trig
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
classified: 6 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 1
  context  class               entity      basis
  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)
```

The exit code is 0, or 2 for an error that stops every command. `classify` prints no import diagnostics and no unknown vocabulary. It prints [warnings](#warnings) on standard error. [classification.md](classification.md) describes the report.

### `quads`

```text
<exe> quads (<file> [--context <graph IRI>])...
```

`quads` needs at least one file. It prints the quads that the import reads from all files, as N-Quads, one per line, with duplicate quads removed. A blank node label gets the position of its file as a prefix, such as `_:f1.b` and `_:f2.b`, so blank nodes of two files stay apart. `--json` and `--strict-vocabulary` are usage errors. These are the first 4 of 41 lines:

```text
$ lake exe library quads examples/library/library.ttl
<http://example.org/library/data#alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/library#Member> .
<http://example.org/library/data#alice> <http://example.org/library#name> "Alice" .
<http://example.org/library/data#bob> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/library#Member> .
<http://example.org/library/data#bob> <http://example.org/library#name> "Bob" .
```

The exit code is 0, or 2 for an error that stops every command. `quads` does not use the schema, so it shows what a file contains before any check.

### `shacl`

```text
<exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...]
```

`shacl` writes `<dir>/<context>.shapes.ttl` for each context and, with `--view`, `<dir>/<context>.view.nt`. It prints one `wrote` line for each file. The path separator is the one of the operating system. This output is from Windows:

```text
$ lake exe library shacl out --view examples/library/library.ttl
wrote out\default.shapes.ttl
wrote out\default.view.nt
```

The exit code is 0 when every file was written and 2 otherwise. `shacl` also returns 2 when SHACL Core cannot state a rule or when the Lean data would print as other values. [shacl.md](shacl.md) describes the files, the refused rules, and the theorem.

### `run`

```text
<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json]
```

A step is one of these:

| Step | Effect |
|---|---|
| `<action> [<name>=<value>]...` | Submit the action from `App.actions` with these arguments. |
| `commit <event IRI>` | Commit a pending event. |
| `abort <event IRI>` | Abort a pending event. |

`--then` separates steps. The files and `--json` come after the last step. Without files, `run` starts from the Lean data. `run` applies the steps to the data in memory and stops at the first rejected step. It does not save the result:

```text
$ lake exe library run checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01 --then commit ex:ev_checkout_3
step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status   fills  begins     ends
  ex:ev_checkout_3  pending  -      ex:loan_3  -
changes: 0
step 2: commit ex:ev_checkout_3
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status     fills  begins     ends
  ex:ev_checkout_3  committed  -      ex:loan_3  -
changes: 4
  context  entity     slot      before  after
  default  ex:loan_3  type      -       lib:Loan
  default  ex:loan_3  item      -       ex:book_2
  default  ex:loan_3  borrower  -       ex:alice
  default  ex:loan_3  dueDate   -       2026-05-01
run: accepted, 2 steps
```

| Exit code | When |
|---|---|
| 0 | Every step was accepted. |
| 1 | A step was rejected. The last line is `run: rejected at step <k> of <n>`. |
| 2 | A usage error, an error that stops every command, or a step that cannot run, such as `unknown action lend; library has checkout, handOver, return` or `argument due: "soon" is not a date (YYYY-MM-DD)`. No report is printed. |

These are the usage errors of `run`:

| Message | Cause |
|---|---|
| `run needs an action name, commit or abort` | No step after `run` or after `--then` |
| `run needs an action name, commit or abort before <token>` | A step starts with an option or with `<name>=<value>` |
| `commit and abort need an event IRI` | `commit` or `abort` without an IRI |
| `unexpected <token>; files and options come after the last step` | A file or an option before `--then` |
| `argument <token> comes after the files; give arguments right after the action name` | `<name>=<value>` after a file |
| `--strict-vocabulary belongs to check` | `--strict-vocabulary` |

An argument is read by the range of its parameter. A `langString` argument is written `<text>@<tag>` and split at the last `@`, such as `title=Presse@de`. A `datatypes` argument gets the first datatype of the list that reads its text. [actions.md](actions.md) describes how arguments are read for each range, the local check, and the JSON output.

### `query`

```text
<exe> query [<query name or number> [<file> [--context <graph IRI>]]...]
```

Without arguments, `query` lists the queries of `App.queries`. With a name or a number, it prints the rows of that query as CSV:

```text
$ lake exe library query current-loans
loan,name,title,due
http://example.org/library/data#loan_2,"Bob","Dune",2026-04-01
```

The exit code is 0, including for a query with no rows, and 2 for an unknown query, a usage error, or an error that stops every command. `--json` and `--strict-vocabulary` are usage errors. [queries.md](queries.md) describes the list, the CSV format, and the messages.

## File arguments

`check`, `classify`, `quads`, `shacl --view`, `run`, and `query` read files in the same way. The extension of a file, in upper or lower case, selects its format:

| Extension | Format |
|---|---|
| `.nt` | N-Triples |
| `.nq` | N-Quads |
| `.ttl` | Turtle |
| `.trig` | TriG |
| `.jsonld`, `.json` | JSON-LD 1.1 |
| `.csv` | CSVW |

For a CSV file `<name>.csv`, the importer reads the metadata from `<name>.csv-metadata.json`, or else from `csv-metadata.json` in the same folder, if that file describes the CSV file.

A CSV file has no graph names. To put its triples into the named graph of an aspect, write `--context <graph IRI>` right after the file. The graph IRI is the value of `Ontology.graphIri` for that aspect. A file without `--context` goes into the default graph, which is the default context. TriG, N-Quads, and JSON-LD files name their graphs inside the file, so `--context` after them is an error.

The importer reads every file of a command before it converts any of them, and removes duplicate quads across files. So a void that one file declares can be filled by an event in another file. If several files cannot be read or parsed, the command reports each of them. This command checks the plant data from five CSV files in four contexts:

```text
$ lake exe plant check examples/plant/equipment.csv examples/plant/anomalies.csv examples/plant/failures.csv --context http://example.org/plant/graph/maintenance examples/plant/defects.csv --context http://example.org/plant/graph/quality examples/plant/hazards.csv --context http://example.org/plant/graph/safety
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
checked: 6 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
unknown vocabulary: 0
```

[data.md](data.md) describes how the imported triples become records.

## Errors that stop every command

A command that stops returns exit code 2 and prints its messages to standard error. It prints no report. The checks run in this order:

1. The ontology, the actions, and the queries. `cli` prints every problem, one per line, before it reads the arguments.
2. The arguments. A usage error prints its message, if it has one, and the usage line.
3. The `--context` graphs. A graph IRI that names no aspect stops the command.
4. The files. The command first prints the [warnings](#warnings) of all files. Then every file that cannot be read or parsed prints one message.

`query` checks the query name between steps 2 and 3. `shacl` checks its export problems between steps 3 and 4. These are the messages of steps 1, 3, and 4:

| Error | Message |
|---|---|
| A problem in the ontology | `<context>: <problem>` for a schema problem, or the problem alone for the ontology. [schema.md](schema.md) lists the problems. |
| An action named `commit` or `abort` | `action <name>: commit and abort are step words of run` |
| A query problem | `duplicate query name <name>`, or `query name is empty, not IRI-safe or a number: <name>` |
| A graph IRI that names no aspect | `--context <IRI> names no context of <ontology>; use one of: <graph IRIs>`, or `...; <ontology> has only the default context` |
| `--context` after a file that is not CSV | `<path>: --context applies to CSV files; name the graph inside a TriG, N-Quads or JSON-LD file` |
| An unknown extension | `<path>: unknown format (use .nt, .nq, .ttl, .trig, .jsonld, .json, .csv)` |
| No CSVW metadata | `<path>: no CSVW metadata describes this file (looked for ...)`, with the two metadata paths |
| A file that cannot be read | `<path>: cannot read the file: <message of the operating system>` |
| A syntax error | `<path>:<line>:<column>: syntax error: <message>` |
| A form that the importer does not support | `<path>:<line>:<column>: not supported: <message>` |
| Another invalid input | `<path>:<line>:<column>: error: <message>` |

A syntax error gives the file, the line, and the column. These two files each have one:

```text
$ lake exe library quads LeanoniaTest/data/broken.nt LeanoniaTest/data/broken.nq
LeanoniaTest/data/broken.nt:2:47: syntax error: <o> is relative; N-Triples and N-Quads need absolute IRIs
LeanoniaTest/data/broken.nq:1:73: syntax error: expected '.' at the end of the statement, found the end of the line
```

The message of an unreadable file comes from the operating system. On Windows it has two lines:

```text
$ lake exe library check missing.ttl
missing.ttl: cannot read the file: no such file or directory (error code: 4058)
  file: missing.ttl
```

## Warnings

When `check`, `classify`, `quads`, `shacl --view`, `run`, or `query` reads one of the inputs in the table below, it prints a warning on standard error. JSON-LD 1.1 and CSVW require an importer to ignore or replace each of these inputs, except the CSVW features that leanonia does not apply. A warning has the form of an error with the label `warning`:

```text
<path>:<line>:<column>: warning: <message>
```

A warning never stops a command. It changes neither the exit code nor the standard output, so the output of `check --json` stays valid JSON.

| Input | Message |
|---|---|
| A JSON-LD key that does not expand to an IRI, such as `temprature` without `@vocab` | `ignored the key "<key>": it does not expand to an IRI (define it in the context or set @vocab)` |
| A JSON-LD key with the form of a keyword that JSON-LD does not define, such as `@comment` | `ignored the key "<key>": it has the form of a keyword, and JSON-LD has no keyword <key>` |
| A JSON-LD key that expands to a blank node or to a relative IRI | `the key "<key>" expands to <IRI>, which is not an absolute IRI: it gives no triple, and the nodes in its value are kept` |
| A JSON-LD term with the form of a keyword, such as `@label` | `ignored the term "<term>": it has the form of a keyword` |
| A JSON-LD term whose `@id` has the form of a keyword | `ignored the term "<term>": its @id "<id>" has the form of a keyword` |
| A JSON-LD term whose `@reverse` has the form of a keyword | `ignored the term "<term>": its @reverse "<value>" has the form of a keyword` |
| A JSON-LD map whose only entry is `@language`, such as `"ex:p": {"@language": "en"}` | `ignored a map whose only entry is @language: it has no @value` |
| A JSON-LD keyword that JSON-LD 1.1 ignores in a node object or in a nested object, such as `@language` next to `@id` or `@vocab` outside the context | `ignored the keyword <keyword> in a node object: JSON-LD 1.1 ignores it there` |
| A CSVW property that CSVW does not define at that place | `ignored the property "<property>" in <place>: CSVW does not define it there` |
| A CSVW property value that CSVW does not allow, which leanonia replaces with the default of the property or with an empty value, such as `"required": "yes"` | `read the property "<property>" in <place> as <value>: <reason>` |
| A CSVW property value that CSVW does not allow, for a property without a default, such as `"datatype": "decimals"`, and a CSVW feature that leanonia does not apply, such as `minimum` in a datatype | `ignored the property "<property>" in <place>: <reason>` |
| An array item or a language-map entry that CSVW does not allow, such as `0` in `"null": ["-", 0]` | `ignored an item of the property "<property>" in <place>: <reason>` |
| A CSV cell that does not match its column's datatype | `read the cell "<cell>" as a string: it is not a valid <datatype> (column "<column>")` |

The position is the start of the key, the term, the `@id` or `@reverse` value, the `@language` key, the keyword, the property, or the cell. For a CSVW property value that CSVW does not allow, the position is the start of the value. For `ignored an item of the property`, it is the start of the array item, of the language-map key that is not a language tag, or of the language-map value that is neither a string nor an array. For a CSVW feature that leanonia does not apply, it is the start of the property name. These rules also apply:

- A key whose term is defined as `null`, such as `"remark": null`, is ignored without a warning, because the context asks for that.
- A term that leanonia ignores with a warning stays undefined. A term ignored for its `@id` or `@reverse` also loses the definition that an earlier context gave it.
- `<place>` is `a table group`, `a table`, `a table schema`, `a column`, `a dialect`, or `a datatype`. A property whose name has a colon, such as `dc:title`, is a common property. It gets a warning only in a dialect, where CSVW does not allow common properties.
- In `read the property "<property>" in <place> as <value>`, `<value>` is the value that leanonia uses, written in JSON, such as `false`, `"und"`, `""`, `[]`, or `{}`. It is the default of the property, or the empty value that CSVW gives a property without a default, such as `""` for `aboutUrl`.
- `<reason>` for a CSVW property value that CSVW does not allow is `it must be <what CSVW allows>, found <found>`, such as `it must be true or false, found "yes"`, or a sentence about the value, such as `"en_US" is not a language tag` or `"decimals" is not a built-in datatype`. `<found>` shows a number as written, a string in quotes, `true` or `false` as written, and any other value by its kind: `an array`, `an object`, or `null`.
- `<reason>` for a CSVW feature that leanonia does not apply is `leanonia does not apply transformations` for `transformations`, `leanonia does not check foreign keys` for `foreignKeys`, `leanonia reads each cell in the standard form of its datatype` for `format`, and `leanonia does not check datatype constraints` for the other nine datatype constraints, such as `minimum`.
- leanonia checks the cells of the datatypes `boolean`, `integer`, `decimal`, `date`, `dateTime`, `datetime`, `dateTimeStamp`, `number`, `double`, and `float`, and of a datatype whose `base` is one of them. `<datatype>` is that name or that base. A cell of another datatype keeps its datatype without a warning.
- A line break inside a key or a cell appears as `\n`, and a carriage return as `\r`, so each warning is one line, such as `read the cell "4\r\n2" as a string: it is not a valid integer (column "n")`.

### Examples of each kind

In these examples, standard output goes to a file, so the terminal shows only the warnings. `examples/plant/dropped.jsonld` uses a misspelled key and a key in the form of a keyword:

```text
$ lake exe plant quads examples/plant/dropped.jsonld > dropped.nq
examples/plant/dropped.jsonld:15:3: warning: ignored the key "inspecter": it does not expand to an IRI (define it in the context or set @vocab)
examples/plant/dropped.jsonld:16:3: warning: ignored the key "@comment": it has the form of a keyword, and JSON-LD has no keyword @comment
```

This table, `ignored.csv`, has a metadata file, `ignored.csv-metadata.json`, with four misspelled or misplaced properties:

```text
id,failure mode,parts replaced,downtime
anomaly_51,seal leak,2,3.5
anomaly_52,bearing wear,1,6.25
```

```json
{
  "@context": "http://www.w3.org/ns/csvw",
  "url": "ignored.csv",
  "dc:title": "Repairs on line 3",
  "note": "downtime is in hours",
  "dialect": {"header": true, "delimeter": ","},
  "tableSchema": {
    "aboutUrl": "http://example.org/plant/data#{id}",
    "language": "en",
    "columns": [
      {"name": "id", "titles": "id", "suppressOutput": true},
      {"name": "failure_mode", "titles": "failure mode",
       "propertyUrl": "http://example.org/plant/maintenance#failureMode"},
      {"name": "parts_replaced", "titles": "parts replaced", "datatyp": "integer",
       "propertyUrl": "http://example.org/plant/maintenance#partsReplaced"},
      {"name": "downtime", "titles": "downtime", "datatype": "decimal",
       "propertyUrl": "http://example.org/plant/maintenance#downtimeHours"},
      {"virtual": true, "propertyUrl": "rdf:type",
       "valueUrl": "http://example.org/plant/maintenance#Failure"}
    ]
  }
}
```

```text
$ lake exe plant quads ignored.csv > ignored.nq
ignored.csv-metadata.json:5:3: warning: ignored the property "note" in a table: CSVW does not define it there
ignored.csv-metadata.json:6:31: warning: ignored the property "delimeter" in a dialect: CSVW does not define it there
ignored.csv-metadata.json:9:5: warning: ignored the property "language" in a table schema: CSVW does not define it there
ignored.csv-metadata.json:14:62: warning: ignored the property "datatyp" in a column: CSVW does not define it there
```

This table, `invalid.csv`, has a metadata file, `invalid.csv-metadata.json`, with values that CSVW does not allow and features that leanonia does not apply:

```text
id,failure mode,parts replaced,downtime
anomaly_61,  belt slip  ,2,1.5
anomaly_62,motor overheat,6,-
```

```json
{
  "@context": "http://www.w3.org/ns/csvw",
  "url": "invalid.csv",
  "transformations": [{"url": "repairs.xsl", "targetFormat": "http://www.w3.org/1999/xhtml",
                       "scriptFormat": "http://www.w3.org/1999/XSL/Transform"}],
  "textDirection": "forwards",
  "dialect": {"header": "yes", "skipRows": -1, "trim": 1},
  "tableSchema": {
    "aboutUrl": "http://example.org/plant/data#{id}",
    "lang": "en_US",
    "foreignKeys": [{"columnReference": "id",
                     "reference": {"resource": "anomalies.csv", "columnReference": "id"}}],
    "columns": [
      {"name": "id", "titles": "id", "required": "yes", "suppressOutput": true},
      {"name": "failure_mode", "titles": ["failure mode", 1],
       "propertyUrl": "http://example.org/plant/maintenance#failureMode"},
      {"name": "parts_replaced", "titles": "parts replaced",
       "datatype": {"base": "integer", "maximum": 4},
       "propertyUrl": "http://example.org/plant/maintenance#partsReplaced"},
      {"name": "downtime", "titles": "downtime", "datatype": "decimal", "null": ["-", 0],
       "suppressOutput": "no",
       "propertyUrl": "http://example.org/plant/maintenance#downtimeHours"},
      {"virtual": true, "propertyUrl": "rdf:type",
       "valueUrl": "http://example.org/plant/maintenance#Failure"}
    ]
  }
}
```

```text
$ lake exe plant quads invalid.csv > invalid.nq
invalid.csv-metadata.json:4:3: warning: ignored the property "transformations" in a table: leanonia does not apply transformations
invalid.csv-metadata.json:6:20: warning: read the property "textDirection" in a table as "inherit": it must be "ltr", "rtl", "auto", or "inherit", found "forwards"
invalid.csv-metadata.json:7:25: warning: read the property "header" in a dialect as true: it must be true or false, found "yes"
invalid.csv-metadata.json:7:44: warning: read the property "skipRows" in a dialect as 0: it must be a whole number, found -1
invalid.csv-metadata.json:7:56: warning: read the property "trim" in a dialect as true: it must be true, false, "true", "false", "start", or "end", found 1
invalid.csv-metadata.json:10:13: warning: read the property "lang" in a table schema as "und": "en_US" is not a language tag
invalid.csv-metadata.json:11:5: warning: ignored the property "foreignKeys" in a table schema: leanonia does not check foreign keys
invalid.csv-metadata.json:14:50: warning: read the property "required" in a column as false: it must be true or false, found "yes"
invalid.csv-metadata.json:15:59: warning: ignored an item of the property "titles" in a column: it must be a string, found 1
invalid.csv-metadata.json:18:40: warning: ignored the property "maximum" in a datatype: leanonia does not check datatype constraints
invalid.csv-metadata.json:20:87: warning: ignored an item of the property "null" in a column: it must be a string, found 0
invalid.csv-metadata.json:21:26: warning: read the property "suppressOutput" in a column as false: it must be true or false, found "no"
```

This file, `keys.jsonld`, defines three terms that leanonia ignores and uses two keys that give no triple:

```json
{
  "@context": {
    "ex": "http://example.org/",
    "@label": "ex:label",
    "note": "@note",
    "parentOf": {"@reverse": "@parent"},
    "rel": "_:rel"
  },
  "@id": "ex:a",
  "rel": {"@id": "ex:b", "ex:name": "B"},
  "a/b:c": "C"
}
```

The last line of the output is the standard output. The node `ex:b` in the value of `rel` keeps its triple:

```text
$ lake exe plant quads keys.jsonld
keys.jsonld:4:5: warning: ignored the term "@label": it has the form of a keyword
keys.jsonld:5:13: warning: ignored the term "note": its @id "@note" has the form of a keyword
keys.jsonld:6:30: warning: ignored the term "parentOf": its @reverse "@parent" has the form of a keyword
keys.jsonld:10:3: warning: the key "rel" expands to _:rel, which is not an absolute IRI: it gives no triple, and the nodes in its value are kept
keys.jsonld:11:3: warning: the key "a/b:c" expands to a/b:c, which is not an absolute IRI: it gives no triple, and the nodes in its value are kept
<http://example.org/b> <http://example.org/name> "B" .
```

A malformed CSV cell becomes a string. The string still fails the `range` rule of an integer property. This table, `defects.csv`, has the metadata file `defects.csv-metadata.json`:

```text
id,defect type,affected units
anomaly_31,"warping, ""minor""",twelve
anomaly_33,cracking," 7 "
anomaly_34,pitting,0
```

```json
{
  "@context": "http://www.w3.org/ns/csvw",
  "url": "defects.csv",
  "tableSchema": {
    "aboutUrl": "http://example.org/plant/data#{id}",
    "columns": [
      {"name": "id", "titles": "id", "suppressOutput": true},
      {"name": "defect_type", "titles": "defect type",
       "propertyUrl": "http://example.org/plant/quality#defectType"},
      {"name": "affected_units", "titles": "affected units", "datatype": "integer",
       "propertyUrl": "http://example.org/plant/quality#affectedUnits"},
      {"virtual": true, "propertyUrl": "rdf:type",
       "valueUrl": "http://example.org/plant/quality#DefectCause"}
    ]
  }
}
```

```text
$ lake exe plant check defects.csv --context http://example.org/plant/graph/quality
defects.csv:2:33: warning: read the cell "twelve" as a string: it is not a valid integer (column "affected_units")
read: 9 quads, 1 context (quality)
checked: 3 entities in 4 contexts (default, maintenance, quality, safety)
violations: 2
  context  entity         rule                        detail
  quality  ex:anomaly_31  range(affectedUnits)        value "twelve" fails range integer
  quality  ex:anomaly_31  affected-units-nonnegative  value "twelve" fails >= 0
pending: 0
unknown vocabulary: 0
```

### One warning per key, keyword, property, or column

A command prints one warning for each key, term, keyword, property, or column in a file, for its first use. A key that two node objects use, or a column with several malformed cells, gets one warning. The warnings for CSVW property values that CSVW does not allow and for CSVW features that leanonia does not apply come once for each property and place in a file, such as `required` in a column. A value that thirty columns repeat, or that a table schema gives to every column, gets one warning. When two columns give one property two different values that CSVW does not allow, such as `"titles": ["id", 1]` and `"titles": 5`, only the first value gets a warning. A term and a key with the same name count as one key. An alias of a keyword, such as `lang` defined as `"lang": "@language"`, counts as the keyword. When two CSV files share one metadata file, the metadata's warnings appear once:

```text
$ lake exe plant quads LeanoniaTest/data/csvw/shared/first.csv LeanoniaTest/data/csvw/shared/second.csv
LeanoniaTest/data/csvw/shared/csv-metadata.json:4:3: warning: ignored the property "title" in a table group: CSVW does not define it there
<http://example.org/a> <http://example.org/value> "1" .
<http://example.org/b> <http://example.org/value> "2" .
```

### Warnings come before read errors

A command reads every file, then prints the warnings of all files, then the read errors. It groups the warnings by file, in the order in which the files got their first warning, and sorts the warnings of each file by line and column. A warning inside a JSON-LD context file names the context file:

```text
$ lake exe plant quads LeanoniaTest/data/jsonld/warned.jsonld
LeanoniaTest/data/jsonld/context/warned.jsonld:4:5: warning: ignored the term "@note": it has the form of a keyword
LeanoniaTest/data/jsonld/warned.jsonld:5:3: warning: ignored the key "temprature": it does not expand to an IRI (define it in the context or set @vocab)
<http://example.org/a> <http://example.org/label> "A" .
```

A command that stops with exit code 2 prints its warnings too, because a typo often causes the error that follows. In this `t.csv-metadata.json`, `tableschema` should be `tableSchema`:

```json
{
  "@context": "http://www.w3.org/ns/csvw",
  "url": "t.csv",
  "tableschema": {"columns": [{"name": "id", "titles": "id"}, {"name": "name", "titles": "name"}]}
}
```

```text
$ lake exe plant check t.csv
t.csv-metadata.json:4:3: warning: ignored the property "tableschema" in a table: CSVW does not define it there
t.csv-metadata.json:1:1: error: the table has no tableSchema
```

The exit code is 2.
