import Leanonia
import Library

namespace LeanoniaTest.Action
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

inductive Class where
  | member | loan
  deriving DecidableEq, Repr

inductive Property where
  | borrower | due
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .loan]
  properties := [.borrower, .due]
  classIri
    | .member => lib "Member"
    | .loan => lib "Loan"
  propertyIri
    | .borrower => lib "borrower"
    | .due => lib "due"
  range
    | .borrower => .entity .member
    | .due => .date

abbrev ontology : Ontology := .single "library" schema

def errorOf {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

def args : Args := [
  ("event", .node (ex "ev_1")), ("loan", .node (ex "loan_1")), ("member", .node (ex "alice")),
  ("due", .lit (.date ⟨2026, 3, 1⟩)), ("note", .lit (.string "first loan"))]

#guard (args.value "note").toOption == some (.lit (.string "first loan"))
#guard (args.iri "member").toOption == some (ex "alice")
#guard (args.date "due").toOption == some ⟨2026, 3, 1⟩
#guard errorOf (args.value "renewal") == some "missing argument renewal"
#guard errorOf (args.iri "renewal") == some "missing argument renewal"
#guard errorOf (args.date "renewal") == some "missing argument renewal"
#guard errorOf (args.iri "due") == some "argument due is not an IRI"
#guard errorOf (args.date "member") == some "argument member is not a date"
#guard errorOf (args.date "note") == some "argument note is not a date"

def checkout : Action ontology where
  name := "checkout"
  params := [("event", .anyEntity), ("loan", .anyEntity), ("member", .entity .member),
    ("due", .date)]
  run := fun d args => do
    let ev ← args.iri "event"
    let loan ← args.iri "loan"
    let member ← args.iri "member"
    let due ← args.date "due"
    if (d.find? member).isNone then throw s!"unknown member {member}"
    pure { base := [node loan [.loan] [has .borrower member, has .due due]]
           events := [{ id := ev, begins := [loan] }] }

def members : Records ontology where
  base := [node (ex "alice") [.member]]

def loanCells (d : Dataset ontology) : Option (List (Slot IRI (Value IRI))) :=
  (d.find? (ex "loan_1")).map fun l =>
    (d.view.base.cells l .borrower ++ d.view.base.cells l .due).map (·.map d.iri (·.map d.iri))

#guard match checkout.run members.build args with
  | .ok r =>
    let submitted := members.build.append r
    let committed := submitted.append { statuses := [(ex "ev_1", .committed)] }
    loanCells submitted == some [] &&
      loanCells committed ==
        some [.filled (.node (ex "alice")), .filled (.lit (.date ⟨2026, 3, 1⟩))]
  | .error _ => false

#guard errorOf (checkout.run members.build (args.filter (·.1 != "member"))) ==
  some "missing argument member"
#guard errorOf (checkout.run members.build (("member", .node (ex "bob")) :: args)) ==
  some "unknown member http://example.org/library/data#bob"

def lending : Records ontology where
  base := [
    node (ex "alice") [.member],
    node (ex "dan") [.member],
    node (ex "loan_0") [.loan] [void .borrower (ex "next_0"), has .due ⟨2026, 3, 1⟩],
    accepts (ex "next_0") [.member],
    node (ex "loan_9") [.loan] [has .borrower (ex "alice"), has .due ⟨2026, 3, 1⟩] ]
  events := [
    { id := ex "ev_open", begins := [ex "loan_0"] },
    { id := ex "ev_closed", begins := [ex "dan", ex "loan_9"] },
    { id := ex "ev_waiting", fills := [(ex "next_0", .node (ex "alice"))] } ]
  statuses := [(ex "ev_open", .committed), (ex "ev_closed", .aborted)]

def reasons (step : Step ontology) : Option (List String) :=
  match lending.build.apply step with
  | .error reasons => some reasons
  | _ => none

def isAccepted (step : Step ontology) : Bool :=
  match lending.build.apply step with
  | .accepted .. => true
  | _ => false

def valid : Args := args.filter (·.1 != "note")

def withMember (member : IRI) : Args :=
  valid.map fun (k, v) => if k == "member" then (k, .node member) else (k, v)

#guard isAccepted (.submit checkout valid)
#guard isAccepted (.commit (ex "ev_waiting"))

#guard reasons (.submit checkout args) ==
  some ["checkout has no argument note; it takes event, loan, member, due"]
#guard reasons (.submit checkout [("event", .node (ex "ev_1")), ("loan", .node (ex "loan_1")),
    ("member", .lit (.string "alice")), ("member", .node (ex "alice"))]) ==
  some ["argument member is given twice", "missing argument due",
    "argument member must be a Member"]
#guard reasons (.submit checkout (valid.map fun (k, v) =>
    if k == "due" then (k, .node (ex "tomorrow")) else (k, v))) ==
  some ["argument due must be a date"]
#guard reasons (.submit checkout (withMember (ex "loan_0"))) ==
  some ["argument member: http://example.org/library/data#loan_0 is not a Member " ++
    "in the current state"]
#guard reasons (.submit checkout (withMember (ex "dan"))) ==
  some ["argument member: http://example.org/library/data#dan is not a Member in the current state"]
#guard reasons (.submit checkout (withMember (ex "zoe"))) ==
  some ["argument member: http://example.org/library/data#zoe is not a Member in the current state"]

def itemReasons (item : Value IRI) : Option (List String) :=
  let args := Library.checkoutArgs.map fun (k, v) => if k == "item" then (k, item) else (k, v)
  match Library.dataset.apply (.submit Library.checkout args) with
  | .error reasons => some reasons
  | _ => none

#guard itemReasons (.lit (.string "Emma")) == some ["argument item must be an Item"]
#guard itemReasons (.node (ex "alice")) ==
  some ["argument item: http://example.org/library/data#alice is not an Item in the current state"]

def refusing : Action ontology where
  name := "refuse"
  run := fun _ _ => throw "no copies left"

#guard reasons (.submit refusing []) == some ["refuse: no copies left"]

def recording (r : Records ontology) : Action ontology where
  name := "record"
  run := fun _ _ => pure r

def recorded (r : Records ontology) : Option (List String) := reasons (.submit (recording r) [])

#guard recorded {} == some ["record: an action records at least one event"]
#guard recorded { events := [{ id := ex "ev_new" }], statuses := [(ex "ev_new", .committed)] } ==
  some ["record: an action records no statuses; commit and abort do"]
#guard recorded { events := [{ id := ex "ev_open" }, { id := ex "ev_new" }, { id := ex "ev_new" }] } ==
  some ["record: event http://example.org/library/data#ev_open already exists",
    "record: event http://example.org/library/data#ev_new is recorded twice"]
#guard recorded { events := [{ id := ex "ev_a", begins := [ex "alice", ex "loan_5"] },
    { id := ex "ev_b", begins := [ex "loan_5"] }] } ==
  some ["record: http://example.org/library/data#alice already exists; " ++
      "an event begins only new entities",
    "record: http://example.org/library/data#loan_5 is begun twice"]
#guard recorded { events := [{ id := ex "ev_a", ends := [ex "loan_9"] },
    { id := ex "ev_b", begins := [ex "loan_5"], ends := [ex "loan_5"] }] } ==
  some ["record: http://example.org/library/data#ev_a ends " ++
      "http://example.org/library/data#loan_9, which is not in the current state",
    "record: http://example.org/library/data#ev_b ends " ++
      "http://example.org/library/data#loan_5, which is not in the current state",
    "record: http://example.org/library/data#ev_b begins and ends " ++
      "http://example.org/library/data#loan_5"]
#guard recorded { events := [{ id := ex "ev_a", fills := [(ex "next_9", .node (ex "alice")),
    (ex "next_0", .node (ex "alice"))] }] } ==
  some ["record: http://example.org/library/data#ev_a fills " ++
    "http://example.org/library/data#next_9, which is not an open void"]
#guard recorded {
    base := [node (ex "carol") [.member], accepts (ex "next_0") [.member],
      node (ex "loan_5") [.loan] [void .borrower (ex "alice"), void .due (ex "due_5")]]
    events := [{ id := ex "ev_a", begins := [ex "loan_5"] }] } ==
  some ["record: http://example.org/library/data#carol is recorded without an event " ++
      "that begins it",
    "record: http://example.org/library/data#next_0 already exists; " ++
      "accepts declares only new voids",
    "record: http://example.org/library/data#alice is not an open void"]

#guard reasons (.commit (ex "ev_nope")) ==
  some ["unknown event http://example.org/library/data#ev_nope"]
#guard reasons (.abort (ex "alice")) == some ["unknown event http://example.org/library/data#alice"]
#guard reasons (.commit (ex "ev_open")) ==
  some ["event http://example.org/library/data#ev_open is already committed"]
#guard reasons (.abort (ex "ev_open")) ==
  some ["event http://example.org/library/data#ev_open is already committed"]
#guard reasons (.commit (ex "ev_closed")) ==
  some ["event http://example.org/library/data#ev_closed is already aborted"]
#guard reasons (.abort (ex "ev_closed")) ==
  some ["event http://example.org/library/data#ev_closed is already aborted"]

end LeanoniaTest.Action
