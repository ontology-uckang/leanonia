import Leanonia

namespace LeanoniaTest.Records
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

namespace Base

inductive Class where
  | member | loan
  deriving DecidableEq, Repr

inductive Property where
  | name | label | borrower | count | due | temp
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .loan]
  properties := [.name, .label, .borrower, .count, .due, .temp]
  classIri
    | .member => lib "Member"
    | .loan => lib "Loan"
  propertyIri
    | .name => lib "name"
    | .label => lib "label"
    | .borrower => lib "borrower"
    | .count => lib "count"
    | .due => lib "due"
    | .temp => lib "temp"
  range
    | .name => .string
    | .label => .text
    | .borrower => .entity .member
    | .count => .integer
    | .due => .date
    | .temp => .quantity [degC]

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

example : (has .count 12 : Stmt Base.schema) = .slot .count (.filled 12) := rfl
example : (has .due ⟨2026, 3, 1⟩ : Stmt Base.schema) = .slot .due (.filled ⟨2026, 3, 1⟩) := rfl
example : (has .temp ⟨85.0, degC⟩ : Stmt Base.schema) =
    .slot .temp (.filled ⟨⟨850, 1⟩, degC⟩) := rfl
example : (has .label "회원" : Stmt Base.schema) = .slot .label (.filled ⟨"회원", none⟩) := rfl
example : (has .label ⟨"member", some "en"⟩ : Stmt Base.schema) =
    .slot .label (.filled ⟨"member", some "en"⟩) := rfl
example : (unknown .count : Stmt Base.schema) = .slot .count (.unknown none) := rfl
example : (absent .count : Stmt Base.schema) = .slot .count .absent := rfl
example : (void .borrower (ex "next_1") : Stmt Base.schema) =
    .slot .borrower (.void (ex "next_1")) := rfl
example : (node (ex "alice") [.member] : Entry Base.schema) =
    .node (ex "alice") [.member] [] := rfl
example : (accepts (ex "next_1") [.member] : Entry Base.schema) =
    .accepts (ex "next_1") [.member] := rfl

def records : Records ontology where
  base := [
    node (ex "alice") [.member] [has .name "Alice", has .label "회원"],
    node (ex "loan_1") [.loan]
      [has .borrower (ex "alice"), has .due ⟨2026, 3, 1⟩, has .count 12, has .temp ⟨85.0, degC⟩,
       .slot .borrower (.unknown (some (ex "u_1"))), absent .label],
    node (ex "loan_2") [.loan]
      [void .borrower (ex "next_1"), unknown .count, .raw .borrower (.filled (.node (ex "bob"))),
       .raw .name (.filled (.lit (.string "x")))],
    accepts (ex "next_1") [.member] ]
  aspects
    | .catalog => [node (ex "shelf_1") [.shelfMark] [has .shelf "A-3"]]
    | .audit => [node (ex "check_1") [.check] [has .checkedBy (ex "carol")]]
  events := [
    { id := ex "ev_1", fills := [(ex "next_1", .node (ex "bob"))], begins := [ex "loan_2"],
      ends := [ex "loan_1"] } ]
  statuses := [(ex "ev_1", .committed)]

#guard records.iris == [
  "alice", "loan_1", "alice", "u_1", "loan_2", "next_1", "bob", "next_1",
  "check_1", "carol", "shelf_1",
  "ev_1", "next_1", "bob", "loan_2", "loan_1",
  "ev_1"].map ex

/--
error: Unknown constant `Leanonia.Schema.Class.membr`

Note: Inferred this name from the expected resulting type of `.membr`:
  ontology.base.Class
---
error: Unknown constant `LeanoniaTest.Records.Base.Class.membr`

Note: Inferred this name from the expected resulting type of `.membr`:
  ontology.base.Class
-/
#guard_msgs in
example : Records ontology where
  base := [node (ex "a") [.membr] []]

/--
error: Unknown constant `Leanonia.Schema.Property.nme`

Note: Inferred this name from the expected resulting type of `.nme`:
  ontology.base.Property
---
error: Unknown constant `LeanoniaTest.Records.Base.Property.nme`

Note: Inferred this name from the expected resulting type of `.nme`:
  ontology.base.Property
-/
#guard_msgs in
example : Records ontology where
  base := [node (ex "a") [.member] [has .nme "x"]]

/--
error: Application type mismatch: The argument
  "Alice"
has type
  String
but is expected to have type
  (ontology.base.range Base.Property.borrower).El IRI
in the application
  has Base.Property.borrower "Alice"
-/
#guard_msgs in
example : Records ontology where
  base := [node (ex "a") [.loan] [has .borrower "Alice"]]

end LeanoniaTest.Records
