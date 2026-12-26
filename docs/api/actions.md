# Actions and events

An action turns named arguments into new records: entries and at least one event. A step submits an action, or commits or aborts a recorded event. `Dataset.apply` runs a step, checks the rules that the step can change, and accepts or rejects it. An accepted step keeps every rule that held before.

`Action` and `Args` are defined in `Leanonia/Action.lean`. `Step`, `Outcome`, `Dataset.apply`, `localCheck`, and `LocalCheck` are defined in `Leanonia/Submit.lean`. The `run` command is in `Leanonia/Cli.lean`, and its output in `Leanonia/Report.lean`. The examples on this page use the library example (`examples/library/Library.lean`), whose actions are `checkout`, `handOver`, and `return`.

## Write an action

`Action O` is a structure with three fields:

| Field | Type | Default | Holds |
|---|---|---|---|
| `name` | `String` | none | The name that `run` takes. `commit` and `abort` are reserved. |
| `params` | `List (String × Range O.base.Class)` | `[]` | Each argument name and its range in the default context |
| `run` | `Dataset O → Args → Except String (Records O)` | none | A function from the current dataset and the arguments to new records, or an error message |

`Args` is `List (String × Value IRI)`, the arguments by name. Three functions read an argument and fail with a message that `run` can pass on:

| Function | Returns | Error |
|---|---|---|
| `Args.value args name` | The value | `missing argument <name>` |
| `Args.iri args name` | The IRI of a node | `missing argument <name>`, or `argument <name> is not an IRI` |
| `Args.date args name` | A date literal | `missing argument <name>`, or `argument <name> is not a date` |

Before `run` is called, the arguments are checked against `params` (see [Steps](#steps)), so these errors occur only when `params` and `run` disagree.

This is the `checkout` action of the library example. It is written here with `Library.ontology`, outside the `Library` namespace:

```lean
open Leanonia in
def checkout : Action Library.ontology where
  name := "checkout"
  params := [("event", .anyEntity), ("loan", .anyEntity), ("member", .entity .member),
    ("item", .entity .item), ("due", .date)]
  run := fun _ args => do
    let event ← args.iri "event"
    let loan ← args.iri "loan"
    let member ← args.iri "member"
    let item ← args.iri "item"
    let due ← args.date "due"
    pure { base := [node loan [.loan] [has .item item, has .borrower member, has .dueDate due]]
           events := [{ id := event, begins := [loan] }] }
```

The loan is in the current state only after its event is committed. The `handOver` action in `examples/library/Library.lean` reads the dataset in `run` to find a reservation's open void, and records an event that fills it.

The records that `run` returns must pass these structural checks. Each failure is an error, prefixed with the action name, such as `checkout: event http://example.org/library/data#ev_reserve_1 already exists`:

| Message | Cause |
|---|---|
| `an action records no statuses; commit and abort do` | `statuses` is not empty |
| `an action records at least one event` | `events` is empty |
| `event <IRI> already exists` | The event IRI is already in the dataset |
| `event <IRI> is recorded twice` | Two events have the same IRI |
| `<IRI> already exists; an event begins only new entities` | An event begins an IRI that the dataset already has |
| `<IRI> is begun twice` | Two events begin the same IRI |
| `<event> ends <IRI>, which is not in the current state` | An event ends an entity that is not in the current state |
| `<event> begins and ends <IRI>` | One event begins and ends the same IRI |
| `<event> fills <IRI>, which is not an open void` | An event fills an IRI that no slot of the current state holds as a void |
| `<IRI> is recorded without an event that begins it` | A `node` entry has a subject that no event of the records begins |
| `<IRI> already exists; accepts declares only new voids` | An `accepts` entry names an IRI that the dataset already has |
| `<IRI> is not an open void` | A statement holds a void that is neither new nor open |

These checks make every new entity wait for its event. Pending records do not change the current state.

## Steps

`Step O` has three constructors:

| Constructor | Does |
|---|---|
| `submit action args` | Runs `action` with `args` and records the result. The new events are pending. |
| `commit event` | Records the status `committed` for a pending event |
| `abort event` | Records the status `aborted` for a pending event |

`Dataset.apply d step` returns an `Outcome O`:

| Constructor | Means |
|---|---|
| `accepted after added checked` | The step is accepted. `after` is `d.append added`, and `checked` is the local check. |
| `rejected tried added checked` | The step is rejected, and `checked.findings` lists the violations. `tried` is the dataset that the step was checked on (see below). `d` is unchanged. |
| `error reasons` | The step cannot be applied. `reasons` lists the messages. |

`submit` runs these stages in order and stops at the first that fails:

1. The arguments are checked against `params`. Every problem is an error reason.
2. `run` is called. Its error message becomes `<action>: <message>`.
3. The structural checks of [Write an action](#write-an-action) run.
4. Two local checks run. The first is on the dataset with the new records and with every new event committed, which is the state that the action aims at. The second is on the dataset with the new records, which is the dataset that `apply` returns. The step is accepted when neither check finds a violation. A rejected submit returns the first dataset as `tried`.

| Argument message | Cause |
|---|---|
| `<action> has no argument <name>; it takes <names>` | An argument that `params` does not list |
| `argument <name> is given twice` | A name given twice |
| `missing argument <name>` | A name of `params` not given |
| `argument <name> must be <kind>` | A value outside the range, such as `argument due must be a date` |
| `argument <name>: <IRI> is not a/an <class> in the current state` | For range `.entity c`, an IRI that is not an entity of `c` in the current state of the default context |

`commit` and `abort` first check the event:

| Message | Cause |
|---|---|
| `unknown event <IRI>` | No event of the dataset has this IRI |
| `event <IRI> is already committed` | The event has the status `committed` |
| `event <IRI> is already aborted` | The event has the status `aborted` |

A rejected commit or abort returns the dataset with the new status as `tried`.

Then a local check runs on the dataset with the new status. A commit is checked again because the data can change between the submit and the commit. Another commit can fill the same void, or a member can reach the loan limit. An abort does not change the current state, so it selects no rules.

```lean
open Leanonia Library in
#guard match dataset.apply (.submit Library.checkout checkoutArgs) with
  | .accepted pending added checked =>
    added.events.length == 1 && checked.findings.isEmpty &&
      viewTypes pending (ex "loan_3") == some [] &&
      match pending.apply (.commit (ex "ev_checkout_3")) with
      | .accepted after _ _ => viewTypes after (ex "loan_3") == some [.loan]
      | _ => false
  | _ => false

open Leanonia Library in
#guard match dataset.apply (.commit (ex "nothing")) with
  | .error reasons => reasons == ["unknown event http://example.org/library/data#nothing"]
  | _ => false
```

## The local check

`localCheck d d'` checks the step from dataset `d` to dataset `d'`. It returns a `LocalCheck O`:

| Field | Type | Holds |
|---|---|---|
| `rules` | `List (Context O.Aspect × String)` | The rules that the check selected, by context and name |
| `bindings` | `List String` | The names of the bindings that the check selected |
| `findings` | `List (Finding O)` | The violations that the step causes |

For each context, the check compares the view of `d` with the view of `d'` and selects the rules that read what changed:

- A rule reads every property of its target, of every step of its path, and of its `when` condition (`Rule.reads`).
- A rule reads every class of its target, of its `isA` and `fits (.entity c)` tests, and of its `is` conditions. A change to a subclass counts.
- A rule with a `oneOf` test reads IRIs, and it is selected when the step adds IRIs.
- A property changed when its rows differ in the two views. A class changed when the entities typed with it differ (`Graph.changes`).

Selection works by property and class, not by entity. A step that changes one `borrower` row selects every rule that reads `borrower`, including `loan-limit`, which follows `^borrower`. A binding is selected when its condition reads a changed property of the default context, when the default context's types change, or when its left or right class changes (`Binding.touched`).

The check judges each selected rule on every entity of the new view. It reports a failure of a rule and an entity only when the same rule and entity did not fail in the old view. In the same way, it reports only new `void(p)` findings, new event findings, and new binding failures. A violation that the data already has does not block a step. For example, a member who is over the loan limit in imported data can still return a loan. For data that satisfies every rule, every failure is new, so the guarantees below are the same.

A commit of a checkout in the library data selects 11 of the 23 rules. The `checked:` line of the `run` command prints them.

## The `run` command

```text
<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json]
```

A step is `<action> [<name>=<value>]...`, `commit <event IRI>`, or `abort <event IRI>`. `--then` separates the steps. Files and options come after the last step. Without files, the run starts from the Lean data of the example. With files, it starts from the imported data. The run does not report import diagnostics, so use `check` to see them. `run` prints [warnings](commands.md#warnings) on standard error.

The steps run in order, and each starts from the dataset that the previous step returned. The run stops at the first rejected step. Nothing is saved, so the next run starts from the same data again.

An argument is parsed by the range of the parameter in `params`:

| Range | Text form | Error |
|---|---|---|
| `entity c`, `anyEntity` | `prefix:local` with a prefix from `Ontology.prefixes`, or an absolute IRI | `argument <name>: "<text>" is not an IRI (use a declared prefix or an absolute IRI)` |
| `string`, `text` | Any text, without a language tag | none |
| `boolean` | `true`, `false`, `1`, or `0` | `... is not a boolean` |
| `integer` | An integer, such as `-3` | `... is not an integer` |
| `decimal` | A decimal, such as `2.5` | `... is not a decimal` |
| `date` | `YYYY-MM-DD` | `... is not a date (YYYY-MM-DD)` |
| `langString` | `<text>@<tag>`, such as `Presse@de`. The text is split at the last `@`, so the text can contain `@`. The tag is a language tag, such as `en` or `de-CH`. | `... is not a language-tagged string (text@tag)` |
| `dateTime`, `dateTimeStamp` | `YYYY-MM-DDThh:mm:ss`, with an optional fraction and time zone, such as `2026-03-01T08:00:00Z` ([data.md](data.md#date-times)) | `... is not a date-time (YYYY-MM-DDThh:mm:ss)`. A `dateTimeStamp` argument without a time zone is read, and it does not fit the range. |
| `datatypes allowed` | The text form of a datatype in `allowed`. The first datatype in list order that reads the text gives the value, so with `[.integer, .decimal]`, `5` is an integer and `5.0` a decimal. | `... is not <kinds>`, with the datatypes joined by ` or `, such as `... is not an integer or a decimal` |
| `quantity units` | `<number> <unit local name>` as one argument, such as `"3.1 MilliM-PER-SEC"` | `... is not a quantity in <units>`, or `... is not a quantity ("<number> <unit>")` |

The table report has one block per step and a last line:

| Line | Content |
|---|---|
| `step <n>: <step as written>` | The step |
| `result:` | `accepted` or `rejected` |
| `checked:` | The number of selected rules and bindings, and their names by context. Bindings appear under `-`. |
| `events:` | The events of the step, with columns `event`, `status`, `fills`, `begins`, and `ends`. The status is `pending`, `committed`, `aborted`, or `rejected`. |
| `changes:` | For an accepted step, every slot whose cells differ between the old and the new view, with columns `context`, `entity`, `slot`, `before`, and `after`. A `type` row lists the classes. |
| `reasons:` | For a rejected step, the violations, with the columns and detail texts of [checker.md](checker.md#the-table-report) |
| `run: accepted, <n> steps` or `run: rejected at step <k> of <n>` | The result of the run |

A submit changes nothing in the current state, and the commit shows the effect:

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

In this file, `loans.ttl`, `ex:alice` already holds two loans:

```turtle
@prefix lib: <http://example.org/library#> .
@prefix ex:  <http://example.org/library/data#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .

ex:alice a lib:Member ; lib:name "Alice" .
ex:book_2 a lib:Item ; lib:title "Emma" .
ex:book_6 a lib:Item ; lib:title "Persuasion" .
ex:book_7 a lib:Item ; lib:title "Middlemarch" .
ex:loan_6 a lib:Loan ; lib:item ex:book_6 ; lib:borrower ex:alice ;
    lib:dueDate "2026-05-10"^^xsd:date .
ex:loan_7 a lib:Loan ; lib:item ex:book_7 ; lib:borrower ex:alice ;
    lib:dueDate "2026-05-20"^^xsd:date .
```

A third checkout breaks `loan-limit`:

```text
$ lake exe library run checkout event=ex:ev_checkout_5 loan=ex:loan_5 member=ex:alice item=ex:book_2 due=2026-06-01 loans.ttl
step 1: checkout event=ex:ev_checkout_5 loan=ex:loan_5 member=ex:alice item=ex:book_2 due=2026-06-01
result: rejected
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status    fills  begins     ends
  ex:ev_checkout_5  rejected  -      ex:loan_5  -
reasons: 1
  context  entity    rule        detail
  default  ex:alice  loan-limit  a member may hold at most 2 loans (3 values, at most 2 allowed)
run: rejected at step 1 of 1
```

With `--json`, the command prints one object with `steps` and `result`. Each step has the keys `step` (the action name, `commit`, or `abort`), `arguments`, `result`, `rules`, `events`, `changes` (with `property`, `before`, and `after` as full IRIs and values), and `reasons`. The same rejected run prints:

```text
$ lake exe library run checkout event=ex:ev_checkout_5 loan=ex:loan_5 member=ex:alice item=ex:book_2 due=2026-06-01 loans.ttl --json
{
  "steps": [
  {
    "step": "checkout",
    "arguments": [{"name": "event", "value": "http://example.org/library/data#ev_checkout_5"}, {"name": "loan", "value": "http://example.org/library/data#loan_5"}, {"name": "member", "value": "http://example.org/library/data#alice"}, {"name": "item", "value": "http://example.org/library/data#book_2"}, {"name": "due", "value": "2026-06-01"}],
    "result": "rejected",
    "rules": [{"context": "default", "rule": "slot(item)"}, {"context": "default", "rule": "consistent(item)"}, {"context": "default", "rule": "range(item)"}, {"context": "default", "rule": "slot(borrower)"}, {"context": "default", "rule": "consistent(borrower)"}, {"context": "default", "rule": "range(borrower)"}, {"context": "default", "rule": "slot(dueDate)"}, {"context": "default", "rule": "consistent(dueDate)"}, {"context": "default", "rule": "range(dueDate)"}, {"context": "default", "rule": "loan-limit"}, {"context": "default", "rule": "item-one-loan"}],
    "events": [{"event": "http://example.org/library/data#ev_checkout_5", "status": "rejected", "fills": [], "begins": ["http://example.org/library/data#loan_5"], "ends": []}],
    "changes": [],
    "reasons": [{"context": "default", "entity": "http://example.org/library/data#alice", "rule": "loan-limit", "detail": "a member may hold at most 2 loans (3 values, at most 2 allowed)"}]
  }
  ],
  "result": "rejected"
}
```

| Exit code | Means |
|---|---|
| 0 | Every step is accepted |
| 1 | A step is rejected. The report shows the steps up to it. |
| 2 | An error. The command prints the messages on standard error and prints no report. |

Errors that give exit code 2 include the argument and structural messages of [Steps](#steps), and these:

| Message | Cause |
|---|---|
| `unknown action <name>; <ontology> has <actions>` | No action has this name, as in `unknown action lend; library has checkout, handOver, return` |
| `commit and abort need an event IRI` | `commit` or `abort` without an IRI |
| `commit: "<text>" is not an IRI (use a declared prefix or an absolute IRI)` | The event of `commit` or `abort` is not a prefixed name or an absolute IRI |
| `run needs an action name, commit or abort before <token>` | A step starts with an argument or an option |
| `unexpected <token>; files and options come after the last step` | A file or an option comes before `--then` |
| `argument <token> comes after the files; give arguments right after the action name` | An argument comes after a file |
| `<action>: <message>` | `run` returned an error, as in `handOver: reservation has no open recipient` |

The parse errors are followed by the usage line. [commands.md](commands.md) lists the errors that every command shares.

## Guarantees

These theorems hold for every ontology, action, and dataset. [theorems.md](theorems.md) also gives the last five.

| Theorem | Module | States |
|---|---|---|
| `apply_accepted` | `Leanonia/Submit.lean` | If `d.apply step = .accepted d' r lc`, then `d' = d.append r` and `(localCheck d d').findings = []` |
| `apply_extends` | `Leanonia/Submit.lean` | If `d.apply step = .accepted d' r lc`, then `d' = d.append r` and `d.Extends d'` |
| `localCheck_sound` | `Leanonia/Preserve.lean` | If `d.Satisfies` and `(localCheck d d').findings = []`, then `d'.Satisfies` |
| `apply_preserves` | `Leanonia/Preserve.lean` | If `d.Satisfies` and `d.apply step = .accepted d' r lc`, then `d'.Satisfies` |
| `localCheck_rules_sound` | `Leanonia/Preserve.lean` | If `d.RulesHold`, `d.BindingsHold`, and `(localCheck d d').findings = []`, then `d'.RulesHold` and `d'.BindingsHold` |
| `apply_preserves_rules` | `Leanonia/Preserve.lean` | If `d.RulesHold`, `d.BindingsHold`, and `d.apply step = .accepted d' r lc`, then `d'.RulesHold` and `d'.BindingsHold` |

`apply_extends` means that an accepted step only adds records, and it keeps the number of every IRI ([data.md](data.md#what-append-keeps)). `apply_preserves` means that a step from data without violations never leads to data with violations, although the local check judges only the selected rules. `Dataset.Satisfies` includes bindings and event conditions ([checker.md](checker.md#the-meaning)).

```lean
open Leanonia in
example {O : Ontology} (d d' : Dataset O) (step : Step O) (r : Records O) (lc : LocalCheck O)
    (hs : d.Satisfies) (h : d.apply step = .accepted d' r lc) : d'.Satisfies :=
  apply_preserves d step d' r lc hs h
```
