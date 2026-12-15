import Leanonia

namespace Library
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

inductive Class where
  | member | item | loan | reservation
  deriving DecidableEq, Repr

inductive Property where
  | name | title | item | borrower | dueDate | reservedBy | recipient
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .item, .loan, .reservation]
  properties := [.name, .title, .item, .borrower, .dueDate, .reservedBy, .recipient]
  classIri
    | .member => lib "Member"
    | .item => lib "Item"
    | .loan => lib "Loan"
    | .reservation => lib "Reservation"
  propertyIri
    | .name => lib "name"
    | .title => lib "title"
    | .item => lib "item"
    | .borrower => lib "borrower"
    | .dueDate => lib "dueDate"
    | .reservedBy => lib "reservedBy"
    | .recipient => lib "recipient"
  range
    | .name | .title => .string
    | .item => .entity .item
    | .borrower | .reservedBy | .recipient => .entity .member
    | .dueDate => .date
  slots
    | .member => [.name]
    | .item => [.title]
    | .loan => [.item, .borrower, .dueDate]
    | .reservation => [.item, .reservedBy, .recipient]
  rules := [
    { name := "loan-limit", target := .classes [.member], path := .inv .borrower,
      test := .maxCount 2, message := "a member may hold at most 2 loans" },
    { name := "item-one-loan", target := .classes [.item], path := .inv .item,
      test := .maxCountOf 1 (.isA .loan) } ]

abbrev ontology : Ontology := .single "library" schema
  [("lib", "http://example.org/library#"), ("ex", "http://example.org/library/data#")]

def records : Records ontology where
  base := [
    node (ex "alice") [.member] [has .name "Alice"],
    node (ex "bob") [.member] [has .name "Bob"],
    node (ex "book_1") [.item] [has .title "Dune"],
    node (ex "book_2") [.item] [has .title "Emma"],
    node (ex "loan_1") [.loan]
      [has .item (ex "book_1"), has .borrower (ex "alice"), has .dueDate ⟨2026, 3, 1⟩],
    node (ex "reservation_1") [.reservation]
      [has .item (ex "book_1"), has .reservedBy (ex "bob"), void .recipient (ex "next_book_1")],
    node (ex "loan_2") [.loan]
      [has .item (ex "book_1"), void .borrower (ex "next_book_1"), has .dueDate ⟨2026, 4, 1⟩],
    accepts (ex "next_book_1") [.member],
    node (ex "reservation_2") [.reservation]
      [has .item (ex "book_2"), has .reservedBy (ex "alice"), unknown .recipient] ]
  events := [
    { id := ex "ev_return_1", ends := [ex "loan_1"] },
    { id := ex "ev_reserve_1", begins := [ex "reservation_1"] },
    { id := ex "ev_handover_2", fills := [(ex "next_book_1", .node (ex "bob"))],
      begins := [ex "loan_2"] },
    { id := ex "ev_reserve_2", begins := [ex "reservation_2"] } ]
  statuses := [(ex "ev_return_1", .committed), (ex "ev_reserve_1", .committed),
    (ex "ev_handover_2", .committed), (ex "ev_reserve_2", .aborted)]

def checkout : Action ontology where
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

def handOver : Action ontology where
  name := "handOver"
  params := [("event", .anyEntity), ("loan", .anyEntity), ("reservation", .entity .reservation),
    ("member", .entity .member), ("due", .date)]
  run := fun d args => do
    let event ← args.iri "event"
    let loan ← args.iri "loan"
    let reservation ← args.iri "reservation"
    let member ← args.iri "member"
    let due ← args.date "due"
    let some reservationId := d.find? reservation
      | throw s!"unknown reservation {reservation}"
    let current := d.view.base
    let some itemId := (current.values reservationId .item).findSome?
        (fun | .filled i => some i | _ => none)
      | throw "reservation has no item"
    let some voidId := (current.values reservationId .recipient).findSome?
        (fun | .void v => some v | _ => none)
      | throw "reservation has no open recipient"
    pure { base := [node loan [.loan]
             [has .item (d.iri itemId), void .borrower (d.iri voidId), has .dueDate due]]
           events := [{ id := event, fills := [(d.iri voidId, .node member)], begins := [loan] }] }

def returnLoan : Action ontology where
  name := "return"
  params := [("event", .anyEntity), ("loan", .entity .loan)]
  run := fun _ args => do
    let event ← args.iri "event"
    let loan ← args.iri "loan"
    pure { events := [{ id := event, ends := [loan] }] }

def currentLoans : Query ontology where
  name := "current-loans"
  context := .base
  select := ["loan", "name", "title", "due"]
  pattern := [
    .isA (.var "loan") .loan,
    .fact (.var "loan") .borrower (.var "member"),
    .fact (.var "member") .name (.var "name"),
    .fact (.var "loan") .item (.var "item"),
    .fact (.var "item") .title (.var "title"),
    .fact (.var "loan") .dueDate (.var "due") ]

def reservations : Query ontology where
  name := "reservations"
  context := .base
  select := ["reservation", "title", "reservedBy", "recipient"]
  pattern := [
    .isA (.var "reservation") .reservation,
    .fact (.var "reservation") .item (.var "item"),
    .fact (.var "item") .title (.var "title"),
    .fact (.var "reservation") .reservedBy (.var "member"),
    .fact (.var "member") .name (.var "reservedBy"),
    .fact (.var "reservation") .recipient (.var "next"),
    .fact (.var "next") .name (.var "recipient") ]

def borrowedTitles : Query ontology where
  name := "borrowed-titles"
  context := .base
  select := ["member", "name", "title"]
  pattern := [
    .fact (.var "member") .name (.var "name"),
    .path (.var "member") (.seq (.inv .borrower) (.seq (.prop .item) (.prop .title)))
      (.var "title") ]

def app : App ontology :=
  { data := records, actions := [checkout, handOver, returnLoan],
    queries := [currentLoans, reservations, borrowedTitles] }

def dataset : Dataset ontology := records.build

def viewCells (d : Dataset ontology) (subject : IRI) (p : Property) :
    Option (List (Slot IRI (Value IRI))) :=
  (d.find? subject).map fun e =>
    (d.view.base.cells e p).map fun cell => cell.map d.iri (fun value => value.map d.iri)

def viewTypes (d : Dataset ontology) (subject : IRI) : Option (List Class) :=
  (d.find? subject).map d.view.base.typesOf

def storedTypes (d : Dataset ontology) (subject : IRI) : Option (List Class) :=
  (d.find? subject).map d.graphs.base.typesOf

#guard ontology.problems == []

#guard schema.allRules.map Rule.name == [
  "slot(name)", "consistent(name)", "range(name)",
  "slot(title)", "consistent(title)", "range(title)",
  "slot(item)", "consistent(item)", "range(item)",
  "slot(borrower)", "consistent(borrower)", "range(borrower)",
  "slot(dueDate)", "consistent(dueDate)", "range(dueDate)",
  "slot(reservedBy)", "consistent(reservedBy)", "range(reservedBy)",
  "slot(recipient)", "consistent(recipient)", "range(recipient)",
  "loan-limit", "item-one-loan"]

#guard viewCells dataset (ex "loan_2") .borrower == some [.filled (.node (ex "bob"))]
#guard viewCells dataset (ex "reservation_1") .recipient == some [.filled (.node (ex "bob"))]

#guard viewTypes dataset (ex "loan_1") == some [] &&
  storedTypes dataset (ex "loan_1") == some [.loan]
#guard viewTypes dataset (ex "reservation_2") == some [] &&
  storedTypes dataset (ex "reservation_2") == some [.reservation]

def checkoutArgs : Args := [
  ("event", .node (ex "ev_checkout_3")), ("loan", .node (ex "loan_3")),
  ("member", .node (ex "alice")), ("item", .node (ex "book_2")),
  ("due", .lit (.date ⟨2026, 5, 1⟩))]

#guard match checkout.run dataset checkoutArgs with
  | .ok newRecords =>
    let submitted := dataset.append newRecords
    let committed := submitted.append { statuses := [(ex "ev_checkout_3", .committed)] }
    viewTypes submitted (ex "loan_3") == some [] &&
      viewCells committed (ex "loan_3") .item == some [.filled (.node (ex "book_2"))] &&
      viewCells committed (ex "loan_3") .borrower == some [.filled (.node (ex "alice"))] &&
      viewCells committed (ex "loan_3") .dueDate == some [.filled (.lit (.date ⟨2026, 5, 1⟩))]
  | .error _ => false

def beforeHandOver : Records ontology :=
  { records with
    base := records.base.filter fun
      | .node subject _ _ => subject != ex "loan_2"
      | .accepts _ _ => true
    events := records.events.filter fun event => event.id != ex "ev_handover_2"
    statuses := records.statuses.filter fun (event, _) => event != ex "ev_handover_2" }

def handOverArgs : Args := [
  ("event", .node (ex "ev_handover_2")), ("loan", .node (ex "loan_2")),
  ("reservation", .node (ex "reservation_1")), ("member", .node (ex "bob")),
  ("due", .lit (.date ⟨2026, 4, 1⟩))]

#guard
  let before := beforeHandOver.build
  match handOver.run before handOverArgs with
  | .ok newRecords =>
    let committed :=
      (before.append newRecords).append { statuses := [(ex "ev_handover_2", .committed)] }
    viewCells before (ex "reservation_1") .recipient == some [.void (ex "next_book_1")] &&
      viewCells committed (ex "reservation_1") .recipient == some [.filled (.node (ex "bob"))] &&
      viewCells committed (ex "loan_2") .borrower == some [.filled (.node (ex "bob"))]
  | .error _ => false

#guard match handOver.run dataset handOverArgs with
  | .ok _ => false
  | .error message => message == "reservation has no open recipient"

def returnArgs : Args := [("event", .node (ex "ev_return_2")), ("loan", .node (ex "loan_2"))]

#guard match returnLoan.run dataset returnArgs with
  | .ok newRecords =>
    let committed :=
      (dataset.append newRecords).append { statuses := [(ex "ev_return_2", .committed)] }
    viewTypes dataset (ex "loan_2") == some [.loan] &&
      viewTypes committed (ex "loan_2") == some [] &&
      viewCells committed (ex "loan_2") .borrower == some [] &&
      storedTypes committed (ex "loan_2") == some [.loan]
  | .error _ => false

def applyAll (d : Dataset ontology) : List (Step ontology) → Option (Dataset ontology)
  | [] => some d
  | step :: rest =>
    match d.apply step with
    | .accepted after _ _ => applyAll after rest
    | _ => none

def viewRows (d : Dataset ontology) : List (List (NodeId × Cell)) × List (List NodeId) :=
  (schema.properties.map d.view.base.propRows, schema.classes.map d.view.base.classRows)

#guard match applyAll dataset [.submit checkout checkoutArgs] with
  | some submitted =>
    viewRows submitted == viewRows dataset &&
      match applyAll submitted [.commit (ex "ev_checkout_3")] with
      | some committed =>
        viewTypes committed (ex "loan_3") == some [.loan] &&
          viewCells committed (ex "loan_3") .borrower == some [.filled (.node (ex "alice"))]
      | none => false
  | none => false

#guard match applyAll dataset [.submit checkout checkoutArgs, .abort (ex "ev_checkout_3")] with
  | some aborted => viewRows aborted == viewRows dataset
  | none => false

def shelf : Records ontology :=
  { records with
    base := records.base ++ ([
      node (ex "book_3") [.item] [has .title "Persuasion"],
      node (ex "book_4") [.item] [has .title "Middlemarch"]] : List (Entry schema)) }

def loanArgs (n : Nat) (item : String) : Args := [
  ("event", .node (ex s!"ev_checkout_{n}")), ("loan", .node (ex s!"loan_{n}")),
  ("member", .node (ex "alice")), ("item", .node (ex item)),
  ("due", .lit (.date ⟨2026, 6, 1⟩))]

#guard match applyAll shelf.build [
    .submit checkout (loanArgs 3 "book_3"), .commit (ex "ev_checkout_3"),
    .submit checkout (loanArgs 4 "book_4"), .commit (ex "ev_checkout_4")] with
  | some twoLoans =>
    match twoLoans.apply (.submit checkout (loanArgs 5 "book_2")) with
    | .rejected tried _ lc =>
      (rows tried lc.findings).map (fun row => (row.rule, row.entity)) ==
        [("loan-limit", ex "alice")]
    | _ => false
  | none => false

#guard match applyAll beforeHandOver.build [.submit handOver handOverArgs] with
  | some submitted =>
    viewCells submitted (ex "reservation_1") .recipient == some [.void (ex "next_book_1")] &&
      match applyAll submitted [.commit (ex "ev_handover_2")] with
      | some committed =>
        viewCells committed (ex "reservation_1") .recipient == some [.filled (.node (ex "bob"))] &&
          viewCells committed (ex "loan_2") .borrower == some [.filled (.node (ex "bob"))]
      | none => false
  | none => false

def storedFacts (d : Dataset ontology) (subject : IRI) : Option Nat :=
  (d.find? subject).map fun n => (d.graphs.base.facts.filter (·.subject == n)).length

#guard match applyAll dataset [.submit returnLoan returnArgs, .commit (ex "ev_return_2")] with
  | some returned =>
    viewTypes returned (ex "loan_2") == some [] &&
      viewCells returned (ex "loan_2") .borrower == some [] &&
      storedTypes returned (ex "loan_2") == some [.loan] &&
      storedFacts returned (ex "loan_2") == storedFacts dataset (ex "loan_2") &&
      (dataset.events.map (·.id)).isPrefixOf (returned.events.map (·.id)) &&
      dataset.statuses.isPrefixOf returned.statuses
  | none => false

end Library
