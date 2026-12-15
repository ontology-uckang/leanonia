import Leanonia

namespace MissingProperty
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

inductive Class where
  | member | item
  deriving DecidableEq, Repr

inductive Property where
  | name | title
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .item]
  properties := [.name, .title]
  classIri
    | .member => lib "Member"
    | .item => lib "Item"
  propertyIri
    | .name => lib "name"
    | .title => lib "title"
  range
    | .name | .title => .string

abbrev ontology : Ontology := .single "library" schema

def records : Records ontology where
  base := [
    node (ex "alice") [.member] [has .nme "Alice"],
    node (ex "book_1") [.item] [has .title "Dune"]]

end MissingProperty
