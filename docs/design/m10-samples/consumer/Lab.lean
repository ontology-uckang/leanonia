import Leanonia

namespace Lab
open Leanonia

def lab (s : String) : IRI := ⟨"http://example.org/lab#" ++ s⟩
def chem (s : String) : IRI := ⟨"http://example.org/lab/chem#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

namespace Base

inductive Class where
  | run
  deriving DecidableEq, Repr

inductive Property where
  | label | temperature
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/lab/shapes/default#"
  Class := Class
  Property := Property
  classes := [.run]
  properties := [.label, .temperature]
  classIri
    | .run => lab "Run"
  propertyIri
    | .label => lab "label"
    | .temperature => lab "temperature"
  range
    | .label => .string
    | .temperature => .quantity [degC]
  slots
    | .run => [.label, .temperature]
  rules := [
    { name := "temperature-max", target := .classes [.run], path := .prop .temperature,
      test := .each (.atMost (.quantity ⟨150.0, degC⟩)) } ]

end Base

namespace Chem

inductive Class where
  | reaction
  deriving DecidableEq, Repr

inductive Property where
  | product
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "chem"
  shapeNamespace := "http://example.org/lab/shapes/chem#"
  Class := Class
  Property := Property
  classes := [.reaction]
  properties := [.product]
  classIri
    | .reaction => chem "Reaction"
  propertyIri
    | .product => chem "product"
  range
    | .product => .string
  slots
    | .reaction => [.product]

end Chem

inductive Aspect where
  | chem
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "lab"
  base := Base.schema
  Aspect := Aspect
  aspects := [.chem]
  schema
    | .chem => Chem.schema
  graphIri
    | .chem => ⟨"http://example.org/lab/graph/chem"⟩
  prefixes := [("lab", "http://example.org/lab#"), ("chem", "http://example.org/lab/chem#"),
    ("ex", "http://example.org/lab/data#")]

def app : App ontology := {}

end Lab
