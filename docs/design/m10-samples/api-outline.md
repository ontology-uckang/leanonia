# API documents: outlines

These outlines fix the file names, the headings, and the content of the English API documents in `docs/api/`. Each document is reference material, except `schema.md`, which starts with a short how-to. Each document lists the Lean names it covers in the order of its sections and says which module defines each name. Users import `Leanonia` only, so the module names are for readers of the source.

Every Lean example in these documents must compile. The task that writes them checks each example in a scratch file that imports `Leanonia` and the example library it uses.

## docs/api/schema.md: Write a schema

Sources: `Leanonia/Value.lean`, `Leanonia/Rule.lean`, `Leanonia/Schema.lean`, `Leanonia/Ontology.lean`, `examples/plant/Plant.lean`, `docs/design/m1-core-types.md` section 4, `docs/design/m2-rules-checker.md` section 3.

1. Write a schema in five steps (how-to). Declare the `Class` and `Property` enumerations, fill the fields of `Schema`, add rules, group contexts in an `Ontology`, and run `lake build`.
2. `Schema` fields. One row per field: `name`, `shapeNamespace`, `Class`, `Property`, `classes`, `properties`, `classes_complete`, `properties_complete`, `classIri`, `propertyIri`, `className`, `propertyName`, `parents`, `range`, `slots`, `rules`, `defs`. Defaults and the build error that each field can cause.
3. Value ranges. `Range` constructors (`string`, `text`, `boolean`, `integer`, `decimal`, `date`, `quantity`, `entity`, `anyEntity`), the Lean type `Range.El` for each, and the literal forms of `Decimal`, `Date`, `Quantity`, and `Text`.
4. Rules. `Rule` fields (`name`, `target`, `path`, `test`, `when`, `message`). `Target` (`classes`, `subjectsOf`). `Path` (`prop`, `inv`, `seq`, `plus`). `Test` (`minCount`, `maxCount`, `each`, `minCountOf`, `maxCountOf`, `stated`, `consistent`). `ValueTest` (`isA`, `fits`, `unitIn`, `atLeast`, `atMost`, `greaterThan`, `lessThan`, `oneOf`, `not`, `and`, `or`). `Condition` (`always`, `is`, `some`, `not`, `and`, `or`).
5. How each slot state counts. A table of the four slot states against `minCount`, `maxCount`, `each`, `stated`, and `consistent`.
6. Derived rules. `slot(p)`, `consistent(p)`, `range(p)`, `unit(p)`: when each is created and what it checks. `Schema.allRules`.
7. Definitions. `Definition` and `ClassExpr` (`cls`, `and`, `some`).
8. Ontologies. `Ontology` fields (`name`, `base`, `Aspect`, `aspects`, `aspects_complete`, `schema`, `graphIri`, `bindings`, `prefixes`), `Ontology.single`, `Context`, `Binding` fields and `Binding.name`.
9. Problems found when the executable starts. `Schema.problems` and `Ontology.problems`, one row per message.

## docs/api/data.md: Lean data and datasets

Sources: `Leanonia/Records.lean`, `Leanonia/Dataset.lean`, `Leanonia/View.lean`, `Leanonia/Event.lean`, `examples/library/Library.lean`, `docs/design/m1-core-types.md` sections 4.5 to 4.7, `docs/design/m5-events-actions.md` section 3.

1. Records. `Records` fields (`base`, `aspects`, `events`, `statuses`), `Entry`, `Stmt`, and the helpers `node`, `has`, `unknown`, `absent`, `void`, `accepts`.
2. Events. `Event` fields (`id`, `fills`, `begins`, `ends`), `Status` (`committed`, `aborted`), and what an event without a status means.
3. Datasets. `Records.build`, `Dataset.append`, `Dataset.find?`, `Dataset.iri`, and the `NodeId` numbering of IRIs.
4. The current state. `Dataset.view`, `Graph.cells`, `Graph.typesOf`, and how committed events fill voids, begin relations, and end relations.
5. What `append` keeps. `Dataset.Extends` and `Dataset.append_extends`.

## docs/api/checker.md: Check data

Sources: `Leanonia/Semantics.lean`, `Leanonia/Check.lean`, `Leanonia/Report.lean`, `docs/design/m2-rules-checker.md` sections 3, 4, and 6, `docs/design/m3-rdf-import.md` section 5, `docs/design/m6-contexts-bindings.md` section 5.

1. `check`. Its input, its result (`violations` and `pending`), and the order of rows.
2. Findings. `Finding` constructors (`rule`, `voidWithValue`, `event`, `binding`) and the rule names that each prints.
3. The meaning. `Graph.Holds`, `Graph.Satisfies`, `Dataset.RulesHold`, `Dataset.VoidsAlone`, `Dataset.BindingsHold`, `Dataset.Satisfies`.
4. The table report. The sections `read`, `checked`, `violations`, `pending`, and `unknown vocabulary`, their columns, and the detail texts.
5. The JSON report. Every key, with the full IRIs that JSON prints.
6. Import diagnostics in the report. Unknown vocabulary, vocabulary of another aspect, unknown graphs, and `--strict-vocabulary`.
7. Exit codes.

## docs/api/actions.md: Actions and events

Sources: `Leanonia/Action.lean`, `Leanonia/Submit.lean`, `Leanonia/Preserve.lean`, `Leanonia/Report.lean`, `examples/library/Library.lean`, `docs/design/m5-events-actions.md` sections 5, 6, and 9, `docs/design/m6-contexts-bindings.md` section 7.

1. Write an action. `Action` fields (`name`, `params`, `run`), `Args`, `Args.value`, `Args.iri`, `Args.date`, and the records that `run` returns.
2. Steps. `Step` (`submit`, `commit`, `abort`), `Dataset.apply`, `Outcome` (`accepted`, `rejected`, `error`).
3. The local check. `localCheck`, `LocalCheck`, which rules a step selects, and why only new failures are reported.
4. The `run` command. Step syntax, argument parsing by range, `--then`, files, the table and JSON output, and exit codes.
5. Guarantees. `apply_preserves`, `localCheck_sound`, `apply_extends`.

## docs/api/classification.md: Classify by definitions

Sources: `Leanonia/Semantics.lean`, `Leanonia/Classify.lean`, `Leanonia/ClassifySound.lean`, `docs/design/m7-classification.md` sections 3, 4, and 6.

1. Definitions and the least fixpoint. `Graph.Matches`, `Graph.Derives`, `Graph.Closed`, `Graph.Classified`.
2. The classifier. `Graph.classify`, `Classification`, `classify`, `Membership`.
3. The `classify` command. Table, JSON, the `basis` column, exit codes.
4. Guarantees. `Graph.mem_instances`, `Graph.classified_fixpoint`, `Graph.classified_least`, `mem_classify`.
5. Rules do not target derived classes (F18).

## docs/api/shacl.md: Export SHACL

Sources: `Leanonia/Shacl.lean`, `Leanonia/ShaclAgree.lean`, `docs/design/m8-shacl-export.md` sections 3 to 13 and 19.

1. The `shacl` command. Files, `--view`, exit codes, deterministic output.
2. Shapes for each rule form. One row per `Test` and `ValueTest` form with the SHACL Core terms that the export writes.
3. Slot states in SHACL. How unknown, absent, and void markers appear in shapes and in the rendered view.
4. Names and IRIs. `shapeNamespace`, rule names in shape IRIs.
5. Refused rules and data. `Shacl.problems`, `Shacl.dataProblems`, and the `oneOf` check in `Schema.problems`.
6. The model and the theorem. `Shacl.Conforms`, `Shacl.Violates`, `Shacl.render`, `Shacl.exportRule`, `Shacl.shacl_agreement` and its three assumptions.
7. Running pySHACL. Settings for agreement and the ten known differences on input files (the README table).

## docs/api/queries.md: Query data

Sources: `Leanonia/Query.lean`, `Leanonia/QuerySound.lean`, `Leanonia/Cli.lean`, `docs/design/m9-queries.md`. Write this document after milestone 9 closes, from the merged code.

1. Write a query. `Query` fields, `Query.Term` (variables and constants), `Query.Atom` (path atoms and class atoms), and the `selected` proof that `by decide` gives.
2. SPARQL equivalents. A table from query atoms to SPARQL patterns.
3. Meaning. `Graph.Sat`, `Graph.Answers`, `Query.Answers`, and why variables match filled values only.
4. Results. `Query.run`, `Query.csv`, CSV quoting, sorting, and duplicate removal.
5. The `query` command. Listing, selecting by name or number, files, exit codes.
6. Guarantees. `Query.mem_run`, `Query.nodup_run`, `Query.mem_lines`, `Query.nodup_lines`.

## docs/api/commands.md: The command line

Sources: `Leanonia/Cli.lean`, `Leanonia/Report.lean`, `LeanoniaTest/Cli.lean`, the design documents' command sections.

1. Build an executable. `App` fields (`data`, `actions`, `queries`), `cli`, and the one-line `main`.
2. The usage line, as `usage` prints it.
3. One section per command: `vocab`, `check`, `classify`, `quads`, `shacl`, `run`, `query`. Each section gives the arguments, the output, and the exit codes.
4. File arguments. Format by extension, `--context` for CSV files, reading all files before converting.
5. Errors that stop every command. Ontology problems, usage errors, read errors with file and line.

## docs/api/theorems.md: Theorems

Sources: `evals/Statements.lean`, `Leanonia/CheckSound.lean`, `Leanonia/Preserve.lean`, `Leanonia/Submit.lean`, `Leanonia/ClassifySound.lean`, `Leanonia/ShaclAgree.lean`, `Leanonia/QuerySound.lean`, `Leanonia/Dataset.lean`.

1. How to check a theorem. `lake env lean evals/Statements.lean`, `#print axioms`, and the three standard axioms.
2. The four fixed theorems. For each one, the Lean statement as `evals/Statements.lean` fixes it, the library theorem that proves it, and a plain reading.
3. Other theorems. `append_extends`, `apply_extends`, `check_settled`, `mem_classify`, and the query theorems.
4. Examples that fix the meaning. The examples in `evals/Statements.lean` that show, for instance, that an absent value fails a `minCount 1` rule.

## README links

| README section | Links to |
|---|---|
| Installation | none |
| First use | `docs/api/schema.md` (field reference), `docs/api/commands.md` (`check` options) |
| Commands and exit codes | `docs/api/commands.md` |
| API | all nine documents |
| Input formats | `docs/api/data.md`, `docs/api/commands.md` (file arguments) |
| SHACL export scope | `docs/api/shacl.md` |
| Theorems | `docs/api/theorems.md` |
| Limitations | none |
