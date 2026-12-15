import Leanonia

namespace SlotsRequired
open Leanonia

def voc (s : String) : IRI := ⟨"http://example.org/ac05/required#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/ac05/required/data#" ++ s⟩

inductive Class where
  | sample
  deriving DecidableEq, Repr

inductive Property where
  | mass
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac05/required/shapes#"
  Class := Class
  Property := Property
  classes := [.sample]
  properties := [.mass]
  classIri | .sample => voc "Sample"
  propertyIri | .mass => voc "mass"
  range | .mass => .decimal
  slots | .sample => [.mass]
  rules := [
    { name := "mass-required", target := .classes [.sample], path := .prop .mass,
      test := .minCount 1 } ]

abbrev ontology : Ontology :=
  .single "required" schema [("ex", "http://example.org/ac05/required/data#")]

def records : Records ontology where
  base := [
    node (ex "s_filled") [.sample] [has .mass 5.0],
    node (ex "s_unknown") [.sample] [unknown .mass],
    node (ex "s_absent") [.sample] [absent .mass],
    node (ex "s_void") [.sample] [void .mass (ex "v_mass")],
    node (ex "s_missing") [.sample] ]

end SlotsRequired

def main (args : List String) : IO UInt32 :=
  Leanonia.cli SlotsRequired.ontology { data := SlotsRequired.records } args
