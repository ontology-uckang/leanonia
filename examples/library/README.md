# Library example

The library example describes loans and reservations of library items. A loan and a reservation are relation entities. Each one is an entity of the class `loan` or `reservation`, and its slots name the item and the members. Events begin and end these relations. A return event ends a loan, and a handover event begins a new loan. A reservation and the new loan share one void, the member who receives the item next, and the void accepts a `member`. One reservation event is aborted. The actions `checkout`, `handOver`, and `return` create events, and the rules of the schema are the conditions for submitting them. `Library.lean` holds the schema, the Lean data, the actions, and the queries, and `LibraryMain.lean` builds the executable `library`.

## Run the example

Build the repository once, and then run the commands from the repository root:

```text
lake build
lake exe library vocab
lake exe library check
lake exe library query
```

`check` without a file checks the Lean data in `Library.lean`. With a file, it checks the data in the file:

```text
$ lake exe library check examples/library/library.ttl
read: 41 quads, 1 context (default)
checked: 6 entities in 1 context (default)
violations: 0
pending: 0
unknown vocabulary: 0
```

The query `reservations` shows the reservation whose recipient the handover event filled:

```text
$ lake exe library query reservations
reservation,title,reservedBy,recipient
http://example.org/library/data#reservation_1,"Dune","Bob","Bob"
```

`run` applies an action and event steps to the data in memory. This command submits a `checkout` and then commits its event. Each step lists the rules that it checked, `loan-limit` and `item-one-loan` among them:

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

[actions.md](../../docs/api/actions.md) describes the actions, and [queries.md](../../docs/api/queries.md) describes the queries.

## Read the tables

- The Class and Property columns hold the Lean constructor. The IRI column holds the IRI that `classIri` or `propertyIri` gives it. Reports and derived rule names use the local name of the IRI, such as `Loan` for `loan`.
- The Superclasses column comes from `parents`. The Slots column comes from `slots` and lists the slots that the class declares.
- The Range column holds the `Range` constructor that `range` gives the property. [Value ranges](../../docs/api/schema.md#value-ranges) describes each constructor.
- A rule checks the entities of its Target classes and of their subclasses. The Rules table lists the rules of `rules`. The schema also has the derived rules `slot(p)`, `consistent(p)`, and `range(p)` for each property, which [Derived rules](../../docs/api/schema.md#derived-rules) describes.
- [Read a schema](../../docs/api/schema.md#read-a-schema) explains why each name appears in an enumeration, in a list, and in an IRI function.

Reports shorten IRIs with the two prefixes of the ontology. `lib:` is `http://example.org/library#`, and `ex:` is `http://example.org/library/data#`.

## Default context

The ontology has one context, `default`, and no aspects. `Ontology.single` builds it from `Library.schema`, whose enumerations are `Library.Class` and `Library.Property`. The ontology has no bindings.

### Classes

| Class | IRI | Superclasses | Slots | Meaning |
|---|---|---|---|---|
| `member` | `http://example.org/library#Member` | none | `name` | A member of the library, who borrows and reserves items. |
| `item` | `http://example.org/library#Item` | none | `title` | An item that members borrow and reserve. In the data, the items are the books `"Dune"` and `"Emma"`. |
| `loan` | `http://example.org/library#Loan` | none | `item`, `borrower`, `dueDate` | A relation entity for one loan of an item to a member. An event begins the loan, and a return event ends it. An ended loan stays in the data but leaves the current state. |
| `reservation` | `http://example.org/library#Reservation` | none | `item`, `reservedBy`, `recipient` | A relation entity for one reservation of an item. An event begins it. An aborted event never begins it. |

### Properties

| Property | IRI | Range | Meaning |
|---|---|---|---|
| `name` | `http://example.org/library#name` | `string` | The name of a member, such as `"Alice"`. It is a slot of `member`. |
| `title` | `http://example.org/library#title` | `string` | The title of an item, such as `"Dune"`. It is a slot of `item`. |
| `item` | `http://example.org/library#item` | `entity item` | The item of a loan or of a reservation. It is a slot of both `loan` and `reservation`. |
| `borrower` | `http://example.org/library#borrower` | `entity member` | The member who borrows the item of a loan. It is a slot of `loan`. A void can stand for a member that an event names later. |
| `dueDate` | `http://example.org/library#dueDate` | `date` | The date on which a loan is due, such as 2026-04-01. It is a slot of `loan`. |
| `reservedBy` | `http://example.org/library#reservedBy` | `entity member` | The member who made a reservation. It is a slot of `reservation`. |
| `recipient` | `http://example.org/library#recipient` | `entity member` | The member who receives the reserved item next. It is a slot of `reservation`. In the data, one reservation states it as a void that an event fills, and the other states it as `unknown`. |

### Rules

| Rule | Target | Meaning |
|---|---|---|
| `loan-limit` | `member` | A member is the `borrower` of at most 2 loans in the current state. Reports print the message `a member may hold at most 2 loans`. `run` rejects a `checkout` that would give a member a third loan. |
| `item-one-loan` | `item` | At most one loan in the current state has the item as its `item` value. Reservations also have an `item`, and they do not count. |

## Data files

The two data files hold the same data. Each one reads as 41 quads, and `check` gives the same report for each. The Lean data `records` in `Library.lean` has the same current state.

| File | Format | Contents |
|---|---|---|
| `library.ttl` | Turtle | Two members, two items, two loans, two reservations, one void, and four events with their statuses |
| `library.jsonld` | JSON-LD 1.1 | The same data, with the prefixes in a local `@context` |

### Situations in the data

| Entity | Situation |
|---|---|
| `ex:alice`, `ex:bob` | The members `"Alice"` and `"Bob"`. |
| `ex:book_1`, `ex:book_2` | The items `"Dune"` and `"Emma"`. |
| `ex:loan_1` | Alice borrowed `ex:book_1`, due 2026-03-01. The committed return event `ex:ev_return_1` ends the loan, so the current state no longer has it. |
| `ex:reservation_1` | Bob reserved `ex:book_1`. Its recipient is the void `ex:next_book_1`, which accepts a `member`. The committed event `ex:ev_reserve_1` begins it. |
| `ex:loan_2` | A loan of `ex:book_1`, due 2026-04-01. Its borrower is the same void `ex:next_book_1`. The committed handover event `ex:ev_handover_2` fills the void with Bob and begins the loan. Bob becomes the borrower of `ex:loan_2` and the recipient of `ex:reservation_1`. |
| `ex:reservation_2` | Alice reserved `ex:book_2` with an `unknown` recipient. The event `ex:ev_reserve_2` that would begin it is aborted, so the current state does not have it. |

`check` finds no violation. Two loans name `ex:book_1`, and `item-one-loan` passes because the return event ended `ex:loan_1`.
