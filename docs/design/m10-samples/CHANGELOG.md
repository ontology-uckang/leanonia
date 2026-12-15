# Changelog

This file lists the changes in each version of leanonia that a user of the library or of its executables can notice. leanonia uses version numbers of the form 0.x.y. While the major version is 0, a minor version can change the API, and this file names every such change under **Changed** or **Removed**.

## Unreleased

No changes yet.

## 0.1.0 - YYYY-MM-DD

The first version.

### Added

- Schemas in Lean. Each context declares its classes and properties as enumerations and gives their IRIs, superclasses, value ranges with units, slots, rules, and definitions as ordinary Lean functions. A misspelled name, a missing `match` case, or a property of another aspect fails `lake build`.
- Ontologies with a default context, aspect contexts with their own schemas, and bindings between aspects. `Ontology.single` builds an ontology without aspects.
- Lean data through `Records`: entities with typed values, the slot states unknown, absent, and void, `accepts` for voids, events, and event statuses. `Dataset.append` is the only way to add records, and `Dataset.append_extends` proves that it keeps every earlier record.
- Rules at the level of SHACL Core: `minCount`, `maxCount`, qualified counts, value tests (class, range, unit, comparisons, `oneOf`, `not`, `and`, `or`), paths (`prop`, `inv`, `seq`, `plus`), and conditions. Every schema also gets the derived rules `slot(p)`, `consistent(p)`, `range(p)`, and `unit(p)`.
- The checker `check` and the theorems `check_sound`, `check_complete`, and `check_settled`.
- The `check` command with a table report and a JSON report (`--json`). It returns exit code 0 without violations, 1 with violations, and 2 when it cannot check.
- Import of Turtle, TriG, N-Triples, and N-Quads, with H-RDF slot markers, H-RDF events, and QUDT quantities. Unknown vocabulary is reported in its own section, and `--strict-vocabulary` counts it as violations. A syntax error reports the file name and line and stops the command with exit code 2.
- The `quads` command, which prints the imported quads as N-Quads.
- Import of JSON-LD 1.1 documents with local contexts, and of CSVW tables with their metadata. `--context <graph IRI>` places a CSV file in an aspect.
- Events and actions. `Dataset.apply` submits an action's records, commits an event, or aborts an event, after a local check of the rules that the step can change. The theorems `apply_preserves` and `localCheck_sound` show that an accepted step keeps the data valid.
- The `run` command, which applies a sequence of steps to the data in memory and reports results, events, and changes.
- Event findings: a value next to a void (`void(p)`), two committed fills of one void (`fill-conflict`), a fill that the void does not accept (`fill-type`), and an event that is both committed and aborted (`status-conflict`).
- Bindings between aspects, active when their condition on the default context holds. A binding violation appears in the report with the context `-`. Vocabulary of another aspect in an aspect graph is a violation.
- Classification by definitions (intersections and existential restrictions) up to the least fixpoint, with cyclic definitions allowed. The `classify` command and the theorems `Graph.mem_instances`, `Graph.classified_fixpoint`, and `Graph.classified_least`.
- SHACL export. The `shacl` command writes SHACL Core shapes for each context and, with `--view`, the rendered current state as N-Triples. The theorem `Shacl.shacl_agreement` shows that a SHACL Core model in Lean finds the same rule violations as `check`.
- Queries in Lean: patterns of triple atoms and class atoms within one context, and paths with `plus`. The `query` command lists the queries or prints the rows of one query as CSV.
- Three examples: equipment anomalies with three aspects (`plant`), library loans and reservations with actions (`library`), and caffeine HPLC data (`caffeine`).
- The README, the API documents in `docs/api/`, and the design commentary in Korean in `docs/commentary/`.
