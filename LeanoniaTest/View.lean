import Leanonia

namespace LeanoniaTest.View
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

namespace Base

inductive Class where
  | member | staff | item | loan | reservation
  deriving DecidableEq, Repr

inductive Property where
  | name | borrower | recipient | due
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .staff, .item, .loan, .reservation]
  properties := [.name, .borrower, .recipient, .due]
  classIri
    | .member => lib "Member"
    | .staff => lib "Staff"
    | .item => lib "Item"
    | .loan => lib "Loan"
    | .reservation => lib "Reservation"
  propertyIri
    | .name => lib "name"
    | .borrower => lib "borrower"
    | .recipient => lib "recipient"
    | .due => lib "due"
  parents
    | .staff => [.member]
    | _ => []
  range
    | .name => .string
    | .borrower | .recipient => .entity .member
    | .due => .date

end Base

namespace Audit

inductive Class where
  | check
  deriving DecidableEq, Repr

inductive Property where
  | checkedBy
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "audit"
  shapeNamespace := "http://example.org/library/shapes/audit#"
  Class := Class
  Property := Property
  classes := [.check]
  properties := [.checkedBy]
  classIri | .check => lib "Check"
  propertyIri | .checkedBy => lib "checkedBy"
  range | .checkedBy => .anyEntity

end Audit

inductive Aspect where
  | audit
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "library"
  base := Base.schema
  Aspect := Aspect
  aspects := [.audit]
  schema | .audit => Audit.schema
  graphIri | .audit => ⟨"http://example.org/library/graph/audit"⟩

def committedOf (r : Records ontology) (s : String) : Option Bool :=
  let d := r.build
  (d.find? (ex s)).map d.isCommitted

def liveOf (r : Records ontology) (s : String) : Option Bool :=
  let d := r.build
  (d.find? (ex s)).map d.live

def fillValue (r : Records ontology) (s : String) : Option (Option (Value IRI)) :=
  let d := r.build
  (d.find? (ex s)).map fun v => (d.fillOf? v).map (·.map d.iri)

def cellsIn (d : Dataset ontology) (gs : Graphs ontology) (c : Context ontology.Aspect)
    (s : String) (p : (ontology.schemaOf c).Property) : Option (List (Slot IRI (Value IRI))) :=
  (d.find? (ex s)).map fun e => ((gs.get c).cells e p).map (·.map d.iri (·.map d.iri))

def typesIn (d : Dataset ontology) (gs : Graphs ontology) (c : Context ontology.Aspect)
    (s : String) : Option (List (ontology.schemaOf c).Class) :=
  (d.find? (ex s)).map (gs.get c).typesOf

def viewCells (r : Records ontology) := cellsIn r.build r.build.view
def storedCells (r : Records ontology) := cellsIn r.build r.build.graphs
def viewTypes (r : Records ontology) := typesIn r.build r.build.view
def storedTypes (r : Records ontology) := typesIn r.build r.build.graphs

def statusLog : Records ontology where
  events := [{ id := ex "ev_done" }, { id := ex "ev_dropped" }, { id := ex "ev_both" },
    { id := ex "ev_open" }]
  statuses := [(ex "ev_done", .committed), (ex "ev_dropped", .aborted),
    (ex "ev_both", .committed), (ex "ev_both", .aborted)]

#guard committedOf statusLog "ev_done" == some true
#guard committedOf statusLog "ev_dropped" == some false
#guard committedOf statusLog "ev_both" == some false
#guard committedOf statusLog "ev_open" == some false

def lifecycle : Records ontology where
  base := [
    node (ex "standing") [.member], node (ex "joined") [.member], node (ex "pending") [.member],
    node (ex "refused") [.member], node (ex "left") [.member], node (ex "leaving") [.member],
    node (ex "rejoined") [.member] ]
  events := [
    { id := ex "ev_join", begins := [ex "joined"] },
    { id := ex "ev_apply", begins := [ex "pending"] },
    { id := ex "ev_refuse", begins := [ex "refused"] },
    { id := ex "ev_leave", ends := [ex "left"] },
    { id := ex "ev_resign", ends := [ex "leaving"] },
    { id := ex "ev_first_try", begins := [ex "rejoined"] },
    { id := ex "ev_second_try", begins := [ex "rejoined"] } ]
  statuses := [(ex "ev_join", .committed), (ex "ev_refuse", .aborted),
    (ex "ev_leave", .committed), (ex "ev_first_try", .aborted), (ex "ev_second_try", .committed)]

#guard liveOf lifecycle "standing" == some true
#guard liveOf lifecycle "joined" == some true
#guard liveOf lifecycle "pending" == some false
#guard liveOf lifecycle "refused" == some false
#guard liveOf lifecycle "left" == some false
#guard liveOf lifecycle "leaving" == some true
#guard liveOf lifecycle "rejoined" == some true

def fills : Records ontology where
  base := [node (ex "bob") [.member], node (ex "carol") [.member], node (ex "dave") [.member]]
  events := [
    { id := ex "ev_one", fills := [(ex "v_one", .node (ex "bob"))] },
    { id := ex "ev_two_a", fills := [(ex "v_two", .node (ex "bob"))] },
    { id := ex "ev_two_b", fills := [(ex "v_two", .node (ex "carol"))] },
    { id := ex "ev_same_a", fills := [(ex "v_same", .node (ex "bob"))] },
    { id := ex "ev_same_b", fills := [(ex "v_same", .node (ex "bob"))] },
    { id := ex "ev_logged", fills := [(ex "v_logged", .node (ex "bob"))] },
    { id := ex "ev_logged", fills := [(ex "v_logged", .node (ex "bob"))] },
    { id := ex "ev_kept", fills := [(ex "v_mixed", .node (ex "bob"))] },
    { id := ex "ev_waiting", fills := [(ex "v_mixed", .node (ex "carol"))] },
    { id := ex "ev_cancelled", fills := [(ex "v_mixed", .node (ex "dave"))] },
    { id := ex "ev_unsent", fills := [(ex "v_pending", .node (ex "bob"))] } ]
  statuses := [(ex "ev_one", .committed), (ex "ev_two_a", .committed),
    (ex "ev_two_b", .committed), (ex "ev_same_a", .committed), (ex "ev_same_b", .committed),
    (ex "ev_logged", .committed), (ex "ev_kept", .committed), (ex "ev_cancelled", .aborted)]

#guard fillValue fills "v_one" == some (some (.node (ex "bob")))
#guard fillValue fills "v_two" == some none
#guard fillValue fills "v_same" == some none
#guard fillValue fills "v_logged" == some (some (.node (ex "bob")))
#guard fillValue fills "v_mixed" == some (some (.node (ex "bob")))
#guard fillValue fills "v_pending" == some none

def notLive : Records ontology where
  base := [
    node (ex "carol") [.member], node (ex "dave") [.member],
    node (ex "loan_carol") [.loan] [void .borrower (ex "v_carol")],
    node (ex "loan_dave") [.loan] [void .borrower (ex "v_dave")],
    accepts (ex "v_carol") [.member], accepts (ex "v_dave") [.member] ]
  events := [
    { id := ex "ev_join_carol", begins := [ex "carol"] },
    { id := ex "ev_join_dave", begins := [ex "dave"] },
    { id := ex "ev_fill",
      fills := [(ex "v_carol", .node (ex "carol")), (ex "v_dave", .node (ex "dave"))] } ]
  statuses := [(ex "ev_join_carol", .aborted), (ex "ev_join_dave", .committed),
    (ex "ev_fill", .committed)]

#guard viewCells notLive .base "loan_carol" .borrower == some [.void (ex "v_carol")]
#guard viewCells notLive .base "loan_dave" .borrower == some [.filled (.node (ex "dave"))]

def notLiveAny : Records ontology where
  base := [node (ex "carol") [.member]]
  aspects | .audit => [node (ex "check_1") [.check] [void .checkedBy (ex "v_carol")]]
  events := [
    { id := ex "ev_join_carol", begins := [ex "carol"] },
    { id := ex "ev_fill", fills := [(ex "v_carol", .node (ex "carol"))] } ]
  statuses := [(ex "ev_join_carol", .aborted), (ex "ev_fill", .committed)]

def liveAny : Records ontology :=
  { notLiveAny with statuses := [(ex "ev_join_carol", .committed), (ex "ev_fill", .committed)] }

#guard viewCells notLiveAny (.aspect .audit) "check_1" .checkedBy == some [.void (ex "v_carol")]
#guard viewCells liveAny (.aspect .audit) "check_1" .checkedBy ==
  some [.filled (.node (ex "carol"))]

def narrowed : Records ontology where
  base := [
    node (ex "bob") [.member], node (ex "sam") [.staff],
    node (ex "loan_bob") [.loan] [void .borrower (ex "v_bob")],
    node (ex "loan_sam") [.loan] [void .borrower (ex "v_sam")],
    accepts (ex "v_bob") [.member], accepts (ex "v_bob") [.staff],
    accepts (ex "v_sam") [.member], accepts (ex "v_sam") [.staff] ]
  events := [
    { id := ex "ev_fill",
      fills := [(ex "v_bob", .node (ex "bob")), (ex "v_sam", .node (ex "sam"))] } ]
  statuses := [(ex "ev_fill", .committed)]

#guard viewCells narrowed .base "loan_bob" .borrower == some [.void (ex "v_bob")]
#guard viewCells narrowed .base "loan_sam" .borrower == some [.filled (.node (ex "sam"))]

def literalFills : Records ontology where
  base := [
    node (ex "zed") [.member] [void .name (ex "v_guarded")],
    node (ex "yan") [.member] [void .name (ex "v_open")],
    accepts (ex "v_guarded") [.member] ]
  events := [
    { id := ex "ev_name",
      fills := [(ex "v_guarded", .lit (.string "Zed")), (ex "v_open", .lit (.string "Yan"))] } ]
  statuses := [(ex "ev_name", .committed)]

#guard viewCells literalFills .base "zed" .name == some [.void (ex "v_guarded")]
#guard viewCells literalFills .base "yan" .name == some [.filled (.lit (.string "Yan"))]

def rangeFills : Records ontology where
  base := [
    node (ex "book") [.item], node (ex "eve") [.member],
    node (ex "loan_bad") [.loan] [void .due (ex "v_text"), void .borrower (ex "v_book")],
    node (ex "loan_good") [.loan] [void .due (ex "v_date"), void .borrower (ex "v_eve")] ]
  events := [
    { id := ex "ev_fill",
      fills := [(ex "v_text", .lit (.string "soon")), (ex "v_book", .node (ex "book")),
        (ex "v_date", .lit (.date ⟨2026, 5, 1⟩)), (ex "v_eve", .node (ex "eve"))] } ]
  statuses := [(ex "ev_fill", .committed)]

#guard viewCells rangeFills .base "loan_bad" .due == some [.void (ex "v_text")]
#guard viewCells rangeFills .base "loan_bad" .borrower == some [.void (ex "v_book")]
#guard viewCells rangeFills .base "loan_good" .due == some [.filled (.lit (.date ⟨2026, 5, 1⟩))]
#guard viewCells rangeFills .base "loan_good" .borrower == some [.filled (.node (ex "eve"))]
#guard match rangeFills.build.find? (ex "loan_good") with
  | some l => rangeFills.build.view.base.values l .due == [.filled ⟨2026, 5, 1⟩]
  | none => false

def sharedVoid : Records ontology where
  base := [
    node (ex "bob") [.member],
    node (ex "res_1") [.reservation] [void .recipient (ex "v_next")],
    node (ex "loan_2") [.loan] [void .borrower (ex "v_next")],
    accepts (ex "v_next") [.member] ]
  events := [
    { id := ex "ev_hand_over", fills := [(ex "v_next", .node (ex "bob"))],
      begins := [ex "loan_2"] } ]
  statuses := [(ex "ev_hand_over", .committed)]

#guard viewCells sharedVoid .base "res_1" .recipient == some [.filled (.node (ex "bob"))]
#guard viewCells sharedVoid .base "loan_2" .borrower == some [.filled (.node (ex "bob"))]

def crossContext : Records ontology where
  base := [
    node (ex "bob") [.member], node (ex "book") [.item],
    node (ex "loan_book") [.loan] [void .borrower (ex "v_book")],
    node (ex "loan_bob") [.loan] [void .borrower (ex "v_bob")] ]
  aspects
    | .audit => [
        node (ex "check_book") [.check] [void .checkedBy (ex "v_book")],
        node (ex "check_bob") [.check] [void .checkedBy (ex "v_bob")] ]
  events := [
    { id := ex "ev_fill",
      fills := [(ex "v_book", .node (ex "book")), (ex "v_bob", .node (ex "bob"))] } ]
  statuses := [(ex "ev_fill", .committed)]

#guard viewCells crossContext .base "loan_book" .borrower == some [.void (ex "v_book")]
#guard viewCells crossContext (.aspect .audit) "check_book" .checkedBy ==
  some [.void (ex "v_book")]
#guard viewCells crossContext .base "loan_bob" .borrower == some [.filled (.node (ex "bob"))]
#guard viewCells crossContext (.aspect .audit) "check_bob" .checkedBy ==
  some [.filled (.node (ex "bob"))]

def ended : Records ontology where
  base := [
    node (ex "alice") [.member] [has .name "Alice"],
    node (ex "loan_old") [.loan]
      [has .borrower (ex "alice"), .raw .due (.filled (.lit (.string "never")))],
    node (ex "res_old") [.reservation] [void .recipient (ex "v_next")],
    accepts (ex "v_next") [.member] ]
  aspects | .audit => [node (ex "loan_old") [.check] [has .checkedBy (ex "alice")]]
  events := [{ id := ex "ev_close", ends := [ex "loan_old", ex "res_old"] }]
  statuses := [(ex "ev_close", .committed)]

#guard storedTypes ended .base "loan_old" == some [.loan] &&
  viewTypes ended .base "loan_old" == some []
#guard storedCells ended .base "loan_old" .borrower == some [.filled (.node (ex "alice"))] &&
  viewCells ended .base "loan_old" .borrower == some []
#guard storedCells ended .base "loan_old" .due == some [.filled (.lit (.string "never"))] &&
  viewCells ended .base "loan_old" .due == some []
#guard ended.build.graphs.base.misfits.length == 1 && ended.build.view.base.misfits.isEmpty
#guard storedCells ended .base "res_old" .recipient == some [.void (ex "v_next")] &&
  viewCells ended .base "res_old" .recipient == some []
#guard storedTypes ended (.aspect .audit) "loan_old" == some [.check] &&
  viewTypes ended (.aspect .audit) "loan_old" == some []
#guard ended.build.graphs.base.accepts.length == 1 &&
  ended.build.view.base.accepts == ended.build.graphs.base.accepts
#guard viewTypes ended .base "alice" == some [.member] &&
  viewCells ended .base "alice" .name == some [.filled (.lit (.string "Alice"))]

def typeRows (r : Records ontology) (c : Context ontology.Aspect) :
    List (IRI × (ontology.schemaOf c).Class) :=
  let d := r.build
  (d.view.get c).types.map fun (n, k) => (d.iri n, k)

def factRows (r : Records ontology) (c : Context ontology.Aspect) :
    List (IRI × (ontology.schemaOf c).Property × Slot IRI (Value IRI)) :=
  let d := r.build
  (d.view.get c).facts.map fun f =>
    (d.iri f.subject, f.prop,
      (f.slot.map id ((ontology.schemaOf c).range f.prop).encode).map d.iri (·.map d.iri))

inductive EventRow where
  | conflicting (event : IRI)
  | overfilled (void : IRI)
  | refused (void event : IRI) (value : Value IRI)
  deriving DecidableEq

def eventRows (r : Records ontology) : List EventRow :=
  let d := r.build
  d.eventFindings.map fun
    | .conflicting ev => .conflicting (d.iri ev)
    | .overfilled v => .overfilled (d.iri v)
    | .refused v ev x => .refused (d.iri v) (d.iri ev) (x.map d.iri)

def bothStatuses : Records ontology where
  base := [
    node (ex "bob") [.member],
    node (ex "loan_1") [.loan] [void .borrower (ex "v_1")],
    node (ex "loan_2") [.loan],
    accepts (ex "v_1") [.member] ]
  events := [
    { id := ex "ev_both", fills := [(ex "v_1", .node (ex "bob"))], begins := [ex "loan_2"] },
    { id := ex "ev_also" } ]
  statuses := [(ex "ev_also", .aborted), (ex "ev_both", .committed), (ex "ev_also", .committed),
    (ex "ev_both", .aborted), (ex "ev_also", .committed)]

#guard typeRows bothStatuses .base == [(ex "bob", .member), (ex "loan_1", .loan)]
#guard factRows bothStatuses .base == [(ex "loan_1", .borrower, .void (ex "v_1"))]
#guard eventRows bothStatuses == [.conflicting (ex "ev_both"), .conflicting (ex "ev_also")]

def twoFills : Records ontology where
  base := [
    node (ex "bob") [.member], node (ex "carol") [.member],
    node (ex "loan_1") [.loan] [void .borrower (ex "v_1")],
    node (ex "loan_2") [.loan] [void .borrower (ex "v_2")],
    node (ex "loan_3") [.loan] [void .borrower (ex "v_3")],
    accepts (ex "v_1") [.member], accepts (ex "v_2") [.member], accepts (ex "v_3") [.member] ]
  events := [
    { id := ex "ev_bob", fills := [(ex "v_1", .node (ex "bob")), (ex "v_2", .node (ex "bob"))] },
    { id := ex "ev_carol", fills := [(ex "v_1", .node (ex "carol"))] },
    { id := ex "ev_again", fills := [(ex "v_2", .node (ex "bob"))] },
    { id := ex "ev_twice",
      fills := [(ex "v_3", .node (ex "carol")), (ex "v_3", .node (ex "carol"))] } ]
  statuses := [(ex "ev_bob", .committed), (ex "ev_carol", .committed),
    (ex "ev_again", .committed), (ex "ev_twice", .committed)]

#guard typeRows twoFills .base == [(ex "bob", .member), (ex "carol", .member),
  (ex "loan_1", .loan), (ex "loan_2", .loan), (ex "loan_3", .loan)]
#guard factRows twoFills .base == [(ex "loan_1", .borrower, .void (ex "v_1")),
  (ex "loan_2", .borrower, .void (ex "v_2")),
  (ex "loan_3", .borrower, .filled (.node (ex "carol")))]
#guard eventRows twoFills == [.overfilled (ex "v_1"), .overfilled (ex "v_2")]

def refusedFill : Records ontology where
  base := [
    node (ex "book") [.item], node (ex "sam") [.staff],
    node (ex "loan_1") [.loan] [void .borrower (ex "v_1")],
    node (ex "res_1") [.reservation] [void .recipient (ex "v_2")],
    node (ex "res_2") [.reservation] [void .recipient (ex "v_3")],
    accepts (ex "v_2") [.staff], accepts (ex "v_3") [.staff] ]
  aspects | .audit => [node (ex "check_1") [.check] [void .checkedBy (ex "v_1")]]
  events := [
    { id := ex "ev_book", fills := [(ex "v_1", .node (ex "book"))] },
    { id := ex "ev_name", fills := [(ex "v_2", .lit (.string "Sam"))] },
    { id := ex "ev_sam", fills := [(ex "v_3", .node (ex "sam"))] } ]
  statuses := [(ex "ev_book", .committed), (ex "ev_name", .committed), (ex "ev_sam", .committed)]

#guard typeRows refusedFill .base == [(ex "book", .item), (ex "sam", .staff),
  (ex "loan_1", .loan), (ex "res_1", .reservation), (ex "res_2", .reservation)]
#guard factRows refusedFill .base == [(ex "loan_1", .borrower, .void (ex "v_1")),
  (ex "res_1", .recipient, .void (ex "v_2")), (ex "res_2", .recipient, .filled (.node (ex "sam")))]
#guard typeRows refusedFill (.aspect .audit) == [(ex "check_1", .check)]
#guard factRows refusedFill (.aspect .audit) == [(ex "check_1", .checkedBy, .void (ex "v_1"))]
#guard eventRows refusedFill == [.refused (ex "v_1") (ex "ev_book") (.node (ex "book")),
  .refused (ex "v_2") (ex "ev_name") (.lit (.string "Sam"))]

def endedValue : Records ontology where
  base := [
    node (ex "dave") [.member], node (ex "erin") [.member],
    node (ex "loan_1") [.loan] [void .borrower (ex "v_1")],
    node (ex "loan_2") [.loan] [void .borrower (ex "v_2")] ]
  events := [
    { id := ex "ev_leave", ends := [ex "dave"] },
    { id := ex "ev_fill",
      fills := [(ex "v_1", .node (ex "dave")), (ex "v_2", .node (ex "erin"))] } ]
  statuses := [(ex "ev_leave", .committed), (ex "ev_fill", .committed)]

#guard typeRows endedValue .base ==
  [(ex "erin", .member), (ex "loan_1", .loan), (ex "loan_2", .loan)]
#guard factRows endedValue .base == [(ex "loan_1", .borrower, .void (ex "v_1")),
  (ex "loan_2", .borrower, .filled (.node (ex "erin")))]
#guard eventRows endedValue == [.refused (ex "v_1") (ex "ev_fill") (.node (ex "dave"))]

def abortedBegin : Records ontology where
  base := [
    node (ex "gil") [.member] [has .name "Gil"],
    node (ex "loan_1") [.loan] [has .borrower (ex "gil")],
    node (ex "loan_2") [.loan] [has .borrower (ex "gil")] ]
  aspects | .audit => [node (ex "loan_1") [.check] [has .checkedBy (ex "gil")]]
  events := [
    { id := ex "ev_lend_1", begins := [ex "loan_1"] },
    { id := ex "ev_lend_2", begins := [ex "loan_2"] } ]
  statuses := [(ex "ev_lend_1", .aborted), (ex "ev_lend_2", .committed)]

#guard typeRows abortedBegin .base == [(ex "gil", .member), (ex "loan_2", .loan)]
#guard factRows abortedBegin .base == [(ex "gil", .name, .filled (.lit (.string "Gil"))),
  (ex "loan_2", .borrower, .filled (.node (ex "gil")))]
#guard typeRows abortedBegin (.aspect .audit) == []
#guard factRows abortedBegin (.aspect .audit) == []
#guard eventRows abortedBegin == []

def endedEntity : Records ontology where
  base := [
    node (ex "hal") [.member] [has .name "Hal"], node (ex "book") [.item],
    node (ex "res_1") [.reservation] [void .recipient (ex "v_1")],
    node (ex "loan_old") [.loan] [void .borrower (ex "v_2")],
    accepts (ex "v_1") [.member] ]
  aspects | .audit => [node (ex "check_1") [.check] [void .checkedBy (ex "v_2")]]
  events := [
    { id := ex "ev_close", ends := [ex "res_1", ex "loan_old"] },
    { id := ex "ev_fill", fills := [(ex "v_1", .node (ex "hal")), (ex "v_2", .node (ex "book"))] } ]
  statuses := [(ex "ev_close", .committed), (ex "ev_fill", .committed)]

#guard typeRows endedEntity .base == [(ex "hal", .member), (ex "book", .item)]
#guard factRows endedEntity .base == [(ex "hal", .name, .filled (.lit (.string "Hal")))]
#guard typeRows endedEntity (.aspect .audit) == [(ex "check_1", .check)]
#guard factRows endedEntity (.aspect .audit) == [(ex "check_1", .checkedBy, .void (ex "v_2"))]
#guard eventRows endedEntity == [.refused (ex "v_2") (ex "ev_fill") (.node (ex "book"))]

def allCells (d : Dataset ontology) : List (List (Slot IRI (Value IRI))) :=
  ontology.contexts.flatMap fun c =>
    (List.range d.names.size).flatMap fun i =>
      (ontology.schemaOf c).properties.map fun p =>
        ((d.view.get c).cells ⟨i⟩ p).map (·.map d.iri (·.map d.iri))

def scenarios : List (Records ontology) :=
  [statusLog, lifecycle, fills, notLive, notLiveAny, liveAny, narrowed, literalFills, rangeFills,
   sharedVoid, crossContext, ended]

#guard scenarios.all fun r =>
  let twice := r.build.append r
  twice.events.length == 2 * r.build.events.length &&
    twice.graphs.base.facts.length == 2 * r.build.graphs.base.facts.length
#guard scenarios.all fun r => allCells (r.build.append r) == allCells r.build

end LeanoniaTest.View
