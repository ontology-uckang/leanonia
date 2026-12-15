import Leanonia

namespace LeanoniaTest.Dataset
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

namespace Base

inductive Class where
  | member | staff | loan
  deriving DecidableEq, Repr

inductive Property where
  | name | borrower | count | due
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .staff, .loan]
  properties := [.name, .borrower, .count, .due]
  classIri
    | .member => lib "Member"
    | .staff => lib "Staff"
    | .loan => lib "Loan"
  propertyIri
    | .name => lib "name"
    | .borrower => lib "borrower"
    | .count => lib "count"
    | .due => lib "due"
  range
    | .name => .string
    | .borrower => .entity .member
    | .count => .integer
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

namespace Catalog

inductive Class where
  | shelfMark
  deriving DecidableEq, Repr

inductive Property where
  | shelf
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "catalog"
  shapeNamespace := "http://example.org/library/shapes/catalog#"
  Class := Class
  Property := Property
  classes := [.shelfMark]
  properties := [.shelf]
  classIri | .shelfMark => lib "ShelfMark"
  propertyIri | .shelf => lib "shelf"
  range | .shelf => .string

end Catalog

inductive Aspect where
  | catalog | audit
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "library"
  base := Base.schema
  Aspect := Aspect
  aspects := [.audit, .catalog]
  schema
    | .catalog => Catalog.schema
    | .audit => Audit.schema
  graphIri
    | .catalog => ⟨"http://example.org/library/graph/catalog"⟩
    | .audit => ⟨"http://example.org/library/graph/audit"⟩

def records : Records ontology where
  base := [
    node (ex "alice") [.member] [has .name "Alice"],
    node (ex "loan_1") [.loan]
      [has .borrower (ex "alice"), has .count 2, has .due ⟨2026, 3, 1⟩,
       .raw .borrower (.filled (.node (ex "bob"))), .raw .count (.filled (.lit (.integer 3))),
       .raw .count (.filled (.lit (.string "three"))), .raw .name (.filled (.node (ex "carol")))],
    node (ex "loan_2") [.loan]
      [.raw .borrower (.unknown (some (ex "u_1"))), .raw .count .absent,
       .raw .borrower (.void (ex "next_1"))],
    accepts (ex "next_1") [.member, .staff] ]
  aspects
    | .catalog => [node (ex "shelf_1") [.shelfMark] [has .shelf "A-3"]]
    | .audit => [node (ex "check_1") [.check] [has .checkedBy (ex "dave")]]
  events := [
    { id := ex "ev_1", fills := [(ex "next_1", .node (ex "erin"))], begins := [ex "loan_2"],
      ends := [ex "loan_1"] } ]
  statuses := [(ex "ev_1", .committed)]

def more : Records ontology where
  base := [
    node (ex "bob") [.member] [has .name "Bob"],
    node (ex "loan_3") [.loan] [has .borrower (ex "frank"), void .due (ex "next_3")] ]
  aspects
    | .catalog => [node (ex "shelf_2") [.shelfMark]]
    | .audit => []
  events := [
    { id := ex "ev_2", fills := [(ex "next_3", .lit (.date ⟨2026, 5, 1⟩))],
      begins := [ex "loan_3"] } ]
  statuses := [(ex "ev_1", .committed), (ex "ev_2", .committed)]

def d : Dataset ontology := records.build
def d2 : Dataset ontology := d.append more

#guard d.names.toList == [
  "alice", "loan_1", "bob", "carol", "loan_2", "u_1", "next_1",
  "check_1", "dave", "shelf_1",
  "ev_1", "erin"].map ex
#guard records.iris.all fun i => (d.find? i).map d.iri == some i
#guard d.find? (ex "loan_3") == none

#guard (records.iris ++ more.iris).all fun i => (d2.find? i).map d2.iri == some i
#guard records.iris.all fun i => d2.find? i == d.find? i
#guard d2.names.size == d.names.size + 5
#guard d2.names.toList ==
  d.names.toList ++ ["loan_3", "frank", "next_3", "shelf_2", "ev_2"].map ex

def idOf (s : String) : NodeId := (d.find? (ex s)).getD ⟨1000⟩

#guard d.graphs.base.types ==
  [(idOf "alice", .member), (idOf "loan_1", .loan), (idOf "loan_2", .loan)]
#guard d.graphs.base.values (idOf "alice") .name == [.filled "Alice"]
#guard d.graphs.base.values (idOf "loan_1") .borrower ==
  [.filled (idOf "alice"), .filled (idOf "bob")]
#guard d.graphs.base.values (idOf "loan_1") .count == [.filled 2, .filled 3]
#guard d.graphs.base.values (idOf "loan_1") .due == [.filled ⟨2026, 3, 1⟩]
#guard d.graphs.base.misfits.map (fun m => (m.subject, m.prop, m.value)) == [
  (idOf "loan_1", .count, .lit (.string "three")),
  (idOf "loan_1", .name, .node (idOf "carol"))]
#guard d.graphs.base.values (idOf "loan_1") .name == [] &&
  d.graphs.base.cells (idOf "loan_1") .name == [.filled (.node (idOf "carol"))]
#guard d.graphs.base.values (idOf "loan_2") .borrower ==
  [.unknown (some (idOf "u_1")), .void (idOf "next_1")]
#guard d.graphs.base.values (idOf "loan_2") .count == [.absent]
#guard d.graphs.base.accepts == [(idOf "next_1", .member), (idOf "next_1", .staff)]

#guard (d.graphs.aspects .audit).types == [(idOf "check_1", .check)]
#guard (d.graphs.aspects .audit).values (idOf "check_1") .checkedBy == [.filled (idOf "dave")]
#guard (d.graphs.aspects .catalog).types == [(idOf "shelf_1", .shelfMark)]
#guard (d.graphs.aspects .catalog).values (idOf "shelf_1") .shelf == [.filled "A-3"]

#guard d.events.map (fun ev => (ev.id, ev.fills, ev.begins, ev.ends)) ==
  [(idOf "ev_1", [(idOf "next_1", .node (idOf "erin"))], [idOf "loan_2"], [idOf "loan_1"])]
#guard d.statuses == [(idOf "ev_1", .committed)]

example : List (Slot NodeId Date) := d.graphs.base.values (idOf "loan_1") .due
example : List (Slot NodeId NodeId) := d.graphs.base.values (idOf "loan_1") .borrower

#guard d.graphs.base.cells (idOf "loan_1") .count ==
  [.filled (.lit (.integer 2)), .filled (.lit (.integer 3)), .filled (.lit (.string "three"))]
#guard d.graphs.base.cells (idOf "loan_2") .borrower ==
  [.unknown (some (idOf "u_1")), .void (idOf "next_1")]

def repeated : Records ontology where
  base := [
    node (ex "bob") [.member]
      [has .name "Bob", has .name "Bob", .raw .name (.filled (.lit (.string "Bob"))),
       .raw .count (.filled (.lit (.string "x"))), .raw .count (.filled (.lit (.string "x")))] ]

#guard match repeated.build.find? (ex "bob") with
  | some b =>
    let g := repeated.build.graphs.base
    g.values b .name == [.filled "Bob", .filled "Bob", .filled "Bob"] &&
      g.cells b .name == [.filled (.lit (.string "Bob"))] &&
      g.misfits.length == 2 && g.cells b .count == [.filled (.lit (.string "x"))]
  | none => false

example : d.Extends d2 := Dataset.append_extends d more

/--
info: 'Leanonia.Dataset.append_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Leanonia.Dataset.append_extends

end LeanoniaTest.Dataset
