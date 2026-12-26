# Lean data and datasets

Data in Lean is a `Records` value: entries for each context, events, and event statuses. `Records.build` turns records into a `Dataset`, which numbers every IRI and stores one graph per context. `Dataset.view` computes the current state, which `check`, `classify`, and queries read. The RDF, JSON-LD, and CSVW importers produce the same `Records` values. The [Input formats](../../README.md#input-formats) section of the README describes the files.

The examples on this page use the library example (`examples/library/Library.lean`). Each block opens `Leanonia` and `Library`, so it runs in a file that imports both.

## Records

`Records`, `Entry`, `Stmt`, and the helpers are defined in `Leanonia/Records.lean`. `Records O` holds data for ontology `O`.

| `Records` field | Type | Default | Holds |
|---|---|---|---|
| `base` | `List (Entry O.base)` | `[]` | The entries of the default context |
| `aspects` | `(a : O.Aspect) → List (Entry (O.schema a))` | `fun _ => []` | The entries of each aspect |
| `events` | `List (Event IRI)` | `[]` | The events (see [Events](#events)) |
| `statuses` | `List (IRI × Status)` | `[]` | The status of each settled event |

| `Entry` constructor | Holds |
|---|---|
| `node subject types stmts` | An entity, its classes in this context, and its statements |
| `accepts void classes` | The classes that a void accepts. An event can fill the void only with an entity of all these classes. |

| `Stmt` constructor | Holds |
|---|---|
| `slot p s` | A slot of property `p` whose value has the type of `p`'s range, `Slot IRI ((S.range p).El IRI)` |
| `raw p s` | A slot of property `p` with any value, `Slot IRI (Value IRI)`. The importers write `raw` statements. A value outside the range is stored as a misfit and fails `range(p)`. |

A slot has one of four states. `Slot` is defined in `Leanonia/Value.lean`.

| `Slot` constructor | Means |
|---|---|
| `filled a` | The value `a` |
| `unknown u` | A value exists, but it is not known. `u` is the IRI of the unknown node in RDF input, or `none`. |
| `absent` | There is no value |
| `void v` | A value that an event fills later. `v` is the IRI of the void. |

Write entries with these helpers. Each helper builds one constructor.

| Helper | Builds |
|---|---|
| `node subject types stmts` | `Entry.node subject types stmts`. `stmts` defaults to `[]`. |
| `has p x` | `Stmt.slot p (.filled x)`, where `x` has type `(S.range p).El IRI` |
| `unknown p` | `Stmt.slot p (.unknown none)` |
| `absent p` | `Stmt.slot p .absent` |
| `void p v` | `Stmt.slot p (.void v)` |
| `accepts v classes` | `Entry.accepts v classes` |

The value of `has` has the Lean type of the range. For a `langString` property it is a pair such as `("Presse", "de")`, for a `datatypes` property a `Typed` value such as `{ datatype := .integer, value := (5 : Int) }`, and for a `dateTime` property a `DateTime` (see [Date-times](#date-times)).

An entity can have entries in several contexts, with different classes in each. Several `has` statements for one property give the property several values. A value of the wrong type fails the build. For `has .dueDate "May"`, Lean prints a message that begins ``Application type mismatch: The argument "May" has type String but is expected to have type (ontology.base.range Property.dueDate).El IRI``.

These records add one loan whose due date is unknown. The event `ev_loan_9` begins the loan, and its status commits it.

```lean
open Leanonia Library in
def moreLoans : Records ontology where
  base := [
    node (ex "loan_9") [.loan]
      [has .item (ex "book_2"), has .borrower (ex "bob"), unknown .dueDate] ]
  events := [{ id := ex "ev_loan_9", begins := [ex "loan_9"] }]
  statuses := [(ex "ev_loan_9", .committed)]
```

`Library.records` in `examples/library/Library.lean` uses `has`, `unknown`, `void`, and `accepts`, and `Plant.records` in `examples/plant/Plant.lean` uses `absent`.

## Date-times

A `Literal.dateTime t` holds a `DateTime` (see [schema.md](schema.md#value-ranges)). In Lean data, write `DateTime.utc year month day hour minute second` for a value with a time zone and `DateTime.unzoned` for a value without one. The second is a `Decimal` and defaults to `0`, as in `has .started (DateTime.utc 2026 3 1 8 0)`.

Both functions take a last argument `_valid`, a proof of `DateTime.fieldsValid year month day hour minute second = true`, which defaults to `by decide`. `DateTime.fieldsValid` accepts the fields that the importers read: a year from 1 to 9999, a day of the calendar, an hour below 24, a minute below 60, and a second from 0 to below 60. A `DateTime` stores only its instant, so a field out of range would silently give another instant, such as 2024-03-01 for February 30. A constant out of range fails the build instead. For `DateTime.utc 2024 2 30 0 0`, Lean prints these errors, shown here without the file name and the position:

```text
error: could not synthesize default value for parameter '_valid' using tactics
error: Tactic `decide` proved that the proposition
  DateTime.fieldsValid 2024 2 30 0 0 0 = true
is false
```

A program that builds a date-time from fields that are not constants must prove `DateTime.fieldsValid` itself, or read the literal with `DateTime.parse`.

The importers read the literals of `xsd:dateTime` and `xsd:dateTimeStamp` in every format with `Lexical.literal` (`Leanonia/Lexical.lean`). In CSVW, the column datatypes `dateTime`, `datetime`, and `dateTimeStamp` give these literals. The lexical form is `YYYY-MM-DDThh:mm:ss`, with an optional fraction of the second and an optional time zone:

- The year has four digits and is at least `0001`. A sign and a year of five or more digits are not read.
- The date is a day of the calendar. The hour is `00` to `23`, the minute `00` to `59`, and the second below 60. `24:00:00` and a leap second are not read.
- A fraction is a period and one or more digits. leanonia keeps every digit as an exact decimal. rdflib and pySHACL keep only microseconds, so two date-times that differ only below a microsecond can compare differently in pySHACL (see [shacl.md](shacl.md#running-pyshacl)).
- A time zone is `Z` or `+hh:mm` or `-hh:mm`, at most `14:00` away from UTC. An `xsd:dateTimeStamp` literal needs a time zone.

A value with a time zone is stored as its instant in UTC. leanonia does not keep the offset, so `2024-01-01T09:00:00+09:00` and `2024-01-01T00:00:00Z` are the same value. Trailing zeros of the fraction are removed. Reports, `quads`, the view, and the shapes write the value in this form, with `Z` for a value with a time zone and no time zone otherwise. The datatype they write is always `xsd:dateTime`, also for a value read from `xsd:dateTimeStamp`. A value without a time zone stays without one. It has no order with a value that has a time zone, and comparisons between the two fail.

`LeanoniaTest/data/datetimes.ttl` states three date-times. The first two name the same instant, so `quads` prints two quads:

```text
$ lake exe plant quads LeanoniaTest/data/datetimes.ttl
<http://example.org/meeting> <http://example.org/starts> "2024-01-01T00:00:00Z"^^<http://www.w3.org/2001/XMLSchema#dateTime> .
<http://example.org/meeting> <http://example.org/starts> "2024-01-01T09:00:00"^^<http://www.w3.org/2001/XMLSchema#dateTime> .
```

A literal that does not have this form becomes `Literal.raw`, which fails the `range` rule and every comparison. So does a literal whose form and date are right but whose instant in UTC falls outside the years 0001 to 9999, such as `0001-01-01T00:30:00+01:00`. A SHACL engine reads such a literal as a date-time, so `shacl --view` refuses data that has one (see [shacl.md](shacl.md#refused-rules-and-data)).

```lean
open Leanonia in
#guard DateTime.parse "2024-01-01T09:00:00+09:00" == some (DateTime.utc 2024 1 1 0 0)

open Leanonia in
#guard (DateTime.parse "2024-01-01T09:00:00+09:00").map DateTime.lexical == some "2024-01-01T00:00:00Z"

open Leanonia in
#guard Lexical.literal "2024-01-01T24:00:00Z" (Rdf.xsd "dateTime") ==
  .raw "2024-01-01T24:00:00Z" (Rdf.xsd "dateTime")

open Leanonia in
#guard Lexical.literal "0001-01-01T00:30:00+01:00" (Rdf.xsd "dateTime") ==
  .raw "0001-01-01T00:30:00+01:00" (Rdf.xsd "dateTime")
```

## Events

`Event` and `Status` are defined in `Leanonia/Records.lean`. An event records a change. Its status decides whether the change is in the current state.

| `Event` field | Type | Default | Holds |
|---|---|---|---|
| `id` | `Ref` | none | The event IRI |
| `fills` | `List (Ref × Value Ref)` | `[]` | Pairs of a void and the value that fills it |
| `begins` | `List Ref` | `[]` | The entities that the event begins |
| `ends` | `List Ref` | `[]` | The entities that the event ends |

In `Records`, `Ref` is `IRI`. `Status` has two constructors, `committed` and `aborted`. `Records.statuses` pairs an event IRI with a status.

| Statuses of an event | Effect on the current state |
|---|---|
| none | None. The event is pending. |
| `committed` | The event fills its voids, begins its entities, and ends its entities |
| `aborted` | None |
| both `committed` and `aborted` | None. `check` reports `status-conflict`. |

An entity is in the current state (`Dataset.live`, in `Leanonia/View.lean`) when no event begins it or a committed event begins it, and no committed event ends it. An entity that only pending or aborted events begin is not in the current state.

A void is filled in the current state when exactly one committed event fills it, with one value, and `Dataset.admits` accepts that value. `admits` requires these conditions in every context:

- Every node in the value is in the current state.
- The value is an entity of every class that `accepts` declares for the void.
- The value is in the range of every slot that holds the void.

Otherwise the slot stays a void. `check` reports `fill-conflict` for two committed fills and `fill-type` for a fill that `admits` refuses (see [checker.md](checker.md#findings)).

Records only grow, so a committed effect stays. To undo it, record a new event. The library's `return` action ends a loan instead of removing it. This block shows that an event to end `loan_2` has no effect until its status is committed:

```lean
open Leanonia Library in
def endLoan2 (statuses : List (IRI × Status)) : Records ontology where
  events := [{ id := ex "ev_return_9", ends := [ex "loan_2"] }]
  statuses := statuses

open Leanonia Library in
#guard match dataset.find? (ex "loan_2") with
  | some e =>
    (dataset.append (endLoan2 [])).view.base.typesOf e == [.loan] &&
      (dataset.append (endLoan2 [(ex "ev_return_9", .committed)])).view.base.typesOf e == []
  | none => false
```

## Datasets

`Dataset`, `Records.build`, `Dataset.append`, `Dataset.find?`, and `Dataset.iri` are defined in `Leanonia/Dataset.lean`.

`Records.build r` is `({} : Dataset O).append r`. `Dataset.append d r` adds the records `r` to the dataset `d`. A dataset has these fields:

| `Dataset` field | Type | Holds |
|---|---|---|
| `names` | `Array IRI` | Every IRI, at the position of its number |
| `graphs` | `Graphs O` | One stored graph per context |
| `events` | `List (Event NodeId)` | The events, with numbers in place of IRIs |
| `statuses` | `List (NodeId × Status)` | The statuses, with numbers in place of IRIs |

`Graphs O` has a field `base : Graph O.base` and a field `aspects : (a : O.Aspect) → Graph (O.schema a)`. `Graphs.get c` returns the graph of context `c`. A `Graph S` stores four lists: `types` (entity and class), `facts` (entity, property, and slot), `misfits` (statements whose value is outside the range), and `accepts` (void and class).

`NodeId` (`Leanonia/Value.lean`) is a structure with one field, `idx : Nat`. `append` numbers IRIs in the order of `Records.iris`:

1. The IRIs of the base entries, in order. A `node` entry gives its subject first and then the IRIs in its statements. An `accepts` entry gives its void.
2. The IRIs of each aspect's entries, in the order of `aspects`.
3. The IRIs of the events: the event, each void and the nodes in its value, the begun entities, and the ended entities.
4. The event IRIs of the statuses.

An IRI that the dataset already has keeps its number. A new IRI gets the next number, which is the size of `names`. `Dataset.find? i` returns the number of IRI `i`, or `none`. `Dataset.iri n` returns the IRI with number `n`, or the empty IRI `⟨""⟩` when no IRI has that number.

```lean
open Leanonia Library in
#guard dataset.find? (ex "alice") == some ⟨0⟩ && dataset.iri ⟨0⟩ == ex "alice"

open Leanonia Library in
#guard dataset.names.size == 13 && (dataset.append moreLoans).find? (ex "loan_9") == some ⟨13⟩
```

## The current state

`Dataset.view` is defined in `Leanonia/View.lean`. It returns a `Graphs O` with one graph per context. Each graph of the view is the stored graph with these changes:

- The type rows, facts, and misfits of entities that are not in the current state are removed.
- A void whose fill is accepted (`Dataset.acceptedFill`) is replaced by the filled value, if the value decodes in the property's range.
- The `accepts` rows stay.

The stored graphs, `d.graphs`, keep every record. `check` judges rules on the view. `Dataset.VoidsAlone` and the `void(p)` rows read the stored graphs (see [checker.md](checker.md#the-meaning)).

These functions read a graph. `Graph.cells`, `Graph.values`, and `Graph.typesOf` are defined in `Leanonia/Dataset.lean`, and `Graph.hasType` in `Leanonia/Semantics.lean`.

| Function | Returns |
|---|---|
| `Graph.cells e p` | Every cell of property `p` for entity `e`, as `Slot NodeId (Value NodeId)`, without duplicates. Misfit values are filled cells. |
| `Graph.values e p` | The slots of `p` for `e` with values of `p`'s range, without misfits |
| `Graph.typesOf e` | The classes recorded for `e`, without their superclasses |
| `Graph.hasType e c` | Whether a class recorded for `e` is `c` or a subclass of `c` |

`Cell` (`Leanonia/Semantics.lean`) is `Slot NodeId (Value NodeId)`. In the library data, the committed event `ev_handover_2` fills the void `next_book_1` with `bob`, and the committed event `ev_return_1` ends `loan_1`. The stored graph keeps the void and the loan. The view shows the value and drops the loan:

```lean
open Leanonia Library in
def shown (d : Dataset ontology) (cells : List Cell) : List (Slot IRI (Value IRI)) :=
  cells.map fun c => c.map d.iri (fun x => x.map d.iri)

open Leanonia Library in
#guard match dataset.find? (ex "loan_2"), dataset.find? (ex "loan_1") with
  | some loan2, some loan1 =>
    shown dataset (dataset.graphs.base.cells loan2 .borrower) == [.void (ex "next_book_1")] &&
      shown dataset (dataset.view.base.cells loan2 .borrower) == [.filled (.node (ex "bob"))] &&
      dataset.graphs.base.typesOf loan1 == [.loan] && dataset.view.base.typesOf loan1 == []
  | _, _ => false
```

## What `append` keeps

`Dataset.Extends` and `Dataset.append_extends` are defined in `Leanonia/Dataset.lean`. `Dataset.Extends d d'` holds when each of these lists of `d` is a prefix of the same list of `d'`:

- `names`
- `types`, `facts`, `misfits`, and `accepts` of the default graph and of every aspect graph
- `events`
- `statuses`

`Dataset.append_extends d r` proves `d.Extends (d.append r)`. So `append` never renumbers an IRI and never removes a stored row, and every `NodeId` of `d` names the same IRI in `d.append r`. The view can change, because new statuses settle events. [actions.md](actions.md#guarantees) gives `apply_extends`, the same guarantee for an accepted step.

```lean
open Leanonia Library in
example : dataset.Extends (dataset.append moreLoans) := dataset.append_extends moreLoans
```
