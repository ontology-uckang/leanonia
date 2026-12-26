# Query data

A query is a list of atoms over the vocabulary of one context. It returns the values of its selected variables for every way to match all atoms against the current state of that context. The `query` command prints the rows as CSV. Lean theorems show that the rows are exactly the answers of the query's meaning, each printed once.

The examples in this document assume `import Leanonia`, `import Library`, and `open Leanonia`. `Library` is the library of `examples/library/`.

| Name | Section | Defined in |
|---|---|---|
| `Query`, `Query.Term`, `Query.Atom`, `Query.Atom.fact` | [Write a query](#write-a-query) | `Leanonia/Query.lean` |
| `Graph.Sat`, `Graph.Answers`, `Query.Answers`, `Query.Assignment` | [Meaning](#meaning) | `Leanonia/Query.lean` |
| `Query.run`, `Query.lines`, `Query.line`, `Query.csv` | [Results](#results) | `Leanonia/Query.lean` |
| `query` command, `App.queries` | [The `query` command](#the-query-command) | `Leanonia/Cli.lean` |
| `Query.mem_run`, `Query.nodup_run`, `Query.mem_lines`, `Query.nodup_lines`, `Graph.mem_rows` | [Guarantees](#guarantees) | `Leanonia/QuerySound.lean` |

## Write a query

A `Query O` is a structure for the ontology `O`:

| Field | Type | Meaning |
|---|---|---|
| `name` | `String` | The name that `query <name>` uses. It must be IRI-safe, not only digits, and unique in `App.queries`. |
| `context` | `Context O.Aspect` | `.base` for the default context, or `.aspect a`. The query reads this context only. It has no default, because the type of `pattern` depends on it. |
| `select` | `List String` | The selected variables, in column order. |
| `pattern` | `List (Query.Atom (O.schemaOf context))` | The atoms. Every atom must hold. |
| `selected` | `∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars` | Every selected variable occurs in the pattern. The default proof is `by decide`. |

A term is a variable or a constant:

| `Query.Term` | Meaning |
|---|---|
| `.var name` | A variable. Two terms with the same name must have the same value. |
| `.node iri` | An entity. An IRI that the data does not contain has no value, so an atom that uses it never holds. |
| `.lit l` | A literal, compared by equality. `85.0` and `85.00` are different decimals. |

An atom is a path atom or a class atom:

| `Query.Atom S` | Holds when |
|---|---|
| `.path subject path object` | `path` leads from the value of `subject` to the filled value of `object`. `path` is a `Path S.Property`, as in rules. |
| `.isA subject cls` | The value of `subject` is an entity whose recorded type is `cls` or a subclass of `cls`. |
| `.fact subject p object` | The same as `.path subject (.prop p) object`. |

The properties and classes of an atom are constructors of the context's schema. A property of another context does not build. This query lists the loans of `book_1` and the names of their borrowers:

```lean
def loansOfBook1 : Query Library.ontology where
  name := "loans-of-book-1"
  context := .base
  select := ["loan", "name"]
  pattern := [
    .isA (.var "loan") .loan,
    .fact (.var "loan") .item (.node (Library.ex "book_1")),
    .fact (.var "loan") .borrower (.var "member"),
    .fact (.var "member") .name (.var "name") ]

#guard loansOfBook1.csv Library.dataset ==
  "loan,name\nhttp://example.org/library/data#loan_2,\"Bob\"\n"
```

`loan_1` also had `book_1`, but a committed event ended it. The borrower of `loan_2` was a void that a committed event filled with `bob`.

When you write a query as a constant, `by decide` proves `selected`. A program that builds queries at run time must prove `selected` itself. If a selected variable is missing from the pattern, the build fails. This is the message for `select := ["loan", "nmae"]` in a file `Queries.lean`:

```text
Queries.lean:6:38: error: could not synthesize default value for field 'selected' of 'Leanonia.Query' using tactics
Queries.lean:6:38: error: Tactic `decide` proved that the proposition
  ∀ (x : String),
    x ∈ ["loan", "nmae"] →
      x ∈
        List.flatMap Query.Atom.vars
          [Query.Atom.fact (Query.Term.var "loan") Library.Property.borrower (Query.Term.var "member"),
            Query.Atom.fact (Query.Term.var "member") Library.Property.name (Query.Term.var "name")]
is false
```

A misspelled variable that only joins atoms is not a build error. It joins nothing, and the query returns more rows.

The atoms are joined from left to right. The order changes the time, not the rows. Put atoms whose terms are constants or already bound first.

## SPARQL equivalents

The left column uses the library and plant vocabularies with the prefixes `lib:`, `plant:`, and `ex:`.

| SPARQL | Query |
|---|---|
| `SELECT ?loan ?name` | `select := ["loan", "name"]` |
| `?loan lib:borrower ?member` | `.fact (.var "loan") .borrower (.var "member")` |
| `?loan a lib:Loan` | `.isA (.var "loan") .loan` |
| `ex:book_1` | `.node (Library.ex "book_1")` |
| `"Bob"` | `.lit (.string "Bob")` |
| `"Dune"@en` | `.lit (.langString "Dune" "en")` |
| `85.0` | `.lit (.decimal 85.0)` |
| `?item ^lib:item ?loan` | `.path (.var "item") (.inv .item) (.var "loan")` |
| `?member ^lib:borrower/lib:item ?item` | `.path (.var "member") (.seq (.inv .borrower) (.prop .item)) (.var "item")` |
| `?e plant:partOf+ ?unit` | `.path (.var "e") (.plus (.prop .partOf)) (.var "unit")` |
| `?e plant:partOf* ?unit` | `.path (.var "e") (.zeroOrMore (.prop .partOf)) (.var "unit")` |
| `?r (lib:borrower\|lib:reservedBy) ?member` | `.path (.var "r") (.alternative (.prop .borrower) (.prop .reservedBy)) (.var "member")` |
| `GRAPH <http://example.org/plant/graph/safety> { ... }` | `context := .aspect .safety` |
| A variable used twice | The same variable name in two atoms |

These SPARQL features have no query form: a variable in the predicate position, `OPTIONAL`, `FILTER`, `UNION` of patterns, aggregates, and `p?`. An alternative of paths, `(a|b)`, has the form `.alternative`. To filter or aggregate, compute over the rows of `Query.run` in Lean.

A query differs from SPARQL over the same RDF data in four ways:

- A variable matches filled values only. In SPARQL, a variable also matches an `hrdf:Unknown` node or `hrdf:Absent`.
- A class atom uses the recorded types and the `parents` of the schema. It does not use memberships that definitions derive. Use `classify` for those.
- A query reads the current state, after committed events. SPARQL over an input file also sees the event records and the entities that events ended.
- A path atom starts only from a value that occurs in the graph (`Graph.Occurs`). SPARQL also starts a zero-length path from a constant that the graph does not contain, so `ex:press_9 plant:partOf* ?unit` gives the row `ex:press_9` in SPARQL and no row as a query. See [Meaning](#meaning).

## Meaning

A `Query.Assignment` is a function `String → Option (Value NodeId)` from variable names to values. `Graph.Sat g find σ a` says that the atom `a` holds in the graph `g` under `σ`, where `find` turns constant IRIs into node numbers. `Graph.Answers` and `Query.Answers` collect the rows. These four facts restate the definitions:

```lean
example {S : Schema} (g : Graph S) (find : IRI → Option NodeId) (σ : Query.Assignment)
    (s o : Query.Term) (p : Path S.Property) :
    g.Sat find σ (.path s p o) ↔
      ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧
        g.Occurs v ∧ g.Reach p v (.filled w) :=
  Iff.rfl

example {S : Schema} (g : Graph S) (find : IRI → Option NodeId) (σ : Query.Assignment)
    (t : Query.Term) (c : S.Class) :
    g.Sat find σ (.isA t c) ↔ ∃ n, t.value? find σ = some (.node n) ∧ g.hasType n c = true :=
  Iff.rfl

example {S : Schema} (g : Graph S) (find : IRI → Option NodeId) (pattern : List (Query.Atom S))
    (select : List String) (row : List (Value NodeId)) :
    g.Answers find pattern select row ↔
      ∃ σ : Query.Assignment, (∀ a ∈ pattern, g.Sat find σ a) ∧ select.mapM σ = some row :=
  Iff.rfl

example {O : Ontology} (q : Query O) (d : Dataset O) (row : List (Value IRI)) :
    q.Answers d row ↔
      ∃ r, (d.view.get q.context).Answers d.find? q.pattern q.select r ∧
        row = r.map (Value.map d.iri) :=
  Iff.rfl
```

`Graph.Occurs g v` holds when `v` is an entity of `g` or a filled value of some cell of `g`. A path that is not nullable reaches a value only from a start that occurs, so for such a path the condition changes nothing. `Graph.sat_path_iff` (`Leanonia/QuerySound.lean`) states this:

```lean
example {S : Schema} (g : Graph S) (find : IRI → Option NodeId) (σ : Query.Assignment)
    (s o : Query.Term) (p : Path S.Property) (hp : p.nullable = false) :
    g.Sat find σ (.path s p o) ↔
      ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧ g.Reach p v (.filled w) :=
  Graph.sat_path_iff hp
```

A nullable path, such as `.zeroOrMore p`, reaches its start value after zero steps. The condition keeps such a path from giving a row for a start that the graph does not contain. A free start variable ranges over the values that occur. In the plant data, `press_1` is part of `line_3`, which is part of `site_1`, and `press_9` is not in the data:

```lean
open Leanonia in
def unitsOrSelf : Query Plant.ontology where
  name := "units-or-self"
  context := .base
  select := ["unit"]
  pattern := [.path (.node (Plant.ex "press_1")) (.zeroOrMore (.prop .partOf)) (.var "unit")]

open Leanonia in
def fromMissing : Query Plant.ontology where
  name := "from-missing"
  context := .base
  select := ["unit"]
  pattern := [.path (.node (Plant.ex "press_9")) (.zeroOrMore (.prop .partOf)) (.var "unit")]

#guard unitsOrSelf.csv Plant.dataset ==
  "unit\nhttp://example.org/plant/data#line_3\nhttp://example.org/plant/data#press_1\n" ++
    "http://example.org/plant/data#site_1\n"

#guard fromMissing.csv Plant.dataset == "unit\n"
```

A row is the list of the selected variables' values under one assignment that satisfies every atom. `Query.Answers` reads `d.view`, the current state after committed events. An entity that an event ended has no slots there, and a void that an event filled holds its value. A value outside the property's range is still a value, so it appears in rows. `check` reports it.

A path atom needs `Graph.Reach p v (.filled w)`. An unknown, absent, or void slot is not filled, so no variable matches it. Rules (`Condition.some`) and definitions (`ClassExpr.some`) use the same filled ends, so a path gives the same values in a rule, a definition, and a query. Two unknown values are not known to be equal, so a join on them would connect unrelated entities.

The plant query `vibrations` shows this. `anomaly_85` has an unknown vibration and `anomaly_80` has an absent vibration, so only `anomaly_79` has a row:

```text
$ lake exe plant query vibrations
anomaly,temperature,vibration
http://example.org/plant/data#anomaly_79,79.9 http://qudt.org/vocab/unit/DEG_C,4.2 http://qudt.org/vocab/unit/MilliM-PER-SEC
```

## Results

| Function | Result |
|---|---|
| `q.run d : List (List (Value IRI))` | The rows, with node numbers replaced by IRIs and duplicate rows removed. The order is the order of evaluation. |
| `q.lines d : List String` | Each row as one CSV line (`Query.line`), with duplicate lines removed, sorted by string order. |
| `q.csv d : String` | A header line with the names in `select`, then `q.lines d`. Every line ends with `\n`. The header is printed when there are no rows. |

Two answers that differ only in variables that are not selected give one row. Two different values can print as one CSV cell, such as the integer `85` and the decimal `85` with no digits after the point. `Query.lines` removes duplicates again after printing, so each line appears once. String order puts `10` before `9`.

Each value becomes one CSV cell:

| Value | Cell | Example |
|---|---|---|
| Entity | The IRI | `http://example.org/plant/data#press_1` |
| String | In quotes | `"Press 1"` |
| Language-tagged string | In quotes, then `@` and the tag | `"Dune"@en` |
| Integer | The digits | `12` |
| Decimal | The digits, with the recorded digits after the point | `85.0` |
| Quantity | The amount, a space, and the unit IRI | `85.0 http://qudt.org/vocab/unit/DEG_C` |
| Date | `YYYY-MM-DD` | `2026-04-01` |
| Date-time | The lexical form, in UTC with `Z` or without a time zone | `2026-03-01T08:00:00Z` |
| Boolean | `true` or `false` | `true` |
| Literal of another datatype, or a malformed literal | In quotes, then `^^` and the datatype IRI | `"7.5"^^http://www.w3.org/2001/XMLSchema#double` |
| Quantity that the importer could not read | Its report text, in quotes | `"7.5 (no unit)"` |

A quote inside a quoted cell is doubled. An IRI is quoted only when it contains a comma, a quote, or a line break, as RFC 4180 requires. So a CSV reader sees such an IRI as a string. The `@` and `^^` suffixes are outside RFC 4180, and a general CSV reader keeps them as part of the string.

```lean
#guard Query.line [.node ⟨"http://example.org/a,b"⟩, .lit (.string "say \"hi\""),
    .lit (.langString "Dune" "en"), .lit (.decimal 85.0), .lit (.integer 12)] ==
  "\"http://example.org/a,b\",\"say \"\"hi\"\"\",\"Dune\"@en,85.0,12"
```

## The `query` command

```text
<exe> query [<query name or number> [<file> [--context <graph IRI>]]...]
```

Without arguments, `query` lists the queries in `App.queries`. Each query has a line with its number, name, context, kind, and selected variables, and a line with its pattern. The kind is `path` when an atom has a path other than one property, and `pattern` otherwise:

```text
$ lake exe library query
queries: 3
  1  current-loans  default  pattern  loan, name, title, due
     ?loan a Loan . ?loan borrower ?member . ?member name ?name . ?loan item ?item . ?item title ?title . ?loan dueDate ?due
  2  reservations  default  pattern  reservation, title, reservedBy, recipient
     ?reservation a Reservation . ?reservation item ?item . ?item title ?title . ?reservation reservedBy ?member . ?member name ?reservedBy . ?reservation recipient ?next . ?next name ?recipient
  3  borrowed-titles  default  path  member, name, title
     ?member name ?name . ?member ^borrower/item/title ?title
```

With a name or a number, `query` prints the CSV of that query. The number is the position in `App.queries`, starting at 1. It changes when you add or reorder queries, so use the name in scripts. Without files, the query runs on the Lean data in `App.data`. With files, `query` reads them as `check` does, including `--context` after a CSV file:

```text
$ lake exe library query current-loans
loan,name,title,due
http://example.org/library/data#loan_2,"Bob","Dune",2026-04-01
$ lake exe library query 3 examples/library/library.ttl
member,name,title
http://example.org/library/data#bob,"Bob","Dune"
```

`query` prints no import diagnostics and no unknown vocabulary. It prints [warnings](commands.md#warnings) on standard error. A misspelled key that the importer ignores, such as the JSON-LD key `temprature` without `@vocab`, gets a warning. A misspelled predicate IRI in a data file, such as `plant:temprature` in place of `plant:temperature`, removes rows without a message, so run `check` on the files first.

| Exit code | When |
|---|---|
| 0 | The list, or the rows of one query, including a query with no rows |
| 2 | An unknown name or number. The message lists the queries, such as `unknown query 4; library has 1 current-loans, 2 reservations, 3 borrowed-titles`. |
| 2 | An unknown `--context` graph, or a file that cannot be read or parsed. The messages are those of `check`. |
| 2 | `--json`, `--strict-vocabulary`, or `--context` without a file before it. The usage line follows the message. `--json` has no message of its own. |
| 2 | A problem in a query definition. Every command checks these first. The messages are `duplicate query name <name>` and `query name is empty, not IRI-safe or a number: <name>`. |

## Guarantees

`Leanonia/QuerySound.lean` proves that `Query.run` computes exactly the answers of `Query.Answers`, for every query, including joins, constants, class atoms, inverse paths, alternative paths, and `plus` and `zeroOrMore` paths over cycles. It also proves that the printed lines are exactly the CSV forms of those rows, each once:

```lean
example {O : Ontology} (q : Query O) (d : Dataset O) (row : List (Value IRI)) :
    row ∈ q.run d ↔ q.Answers d row :=
  Query.mem_run q d row

example {O : Ontology} (q : Query O) (d : Dataset O) : (q.run d).Nodup :=
  Query.nodup_run q d

example {O : Ontology} (q : Query O) (d : Dataset O) (l : String) :
    l ∈ q.lines d ↔ ∃ row ∈ q.run d, Query.line row = l :=
  Query.mem_lines q d l

example {O : Ontology} (q : Query O) (d : Dataset O) : (q.lines d).Nodup :=
  Query.nodup_lines q d
```

`Graph.mem_rows` is the same statement as `Query.mem_run` for one graph, before node numbers become IRIs. It needs the `selected` property as an assumption. [theorems.md](theorems.md) lists the axioms of each theorem.
