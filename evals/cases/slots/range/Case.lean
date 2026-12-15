import Leanonia

namespace SlotsRange
open Leanonia

def voc (s : String) : IRI := ⟨"http://example.org/ac05/range#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/ac05/range/data#" ++ s⟩

inductive Class where
  | sample | container
  deriving DecidableEq, Repr

inductive Property where
  | mass | holder
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac05/range/shapes#"
  Class := Class
  Property := Property
  classes := [.sample, .container]
  properties := [.mass, .holder]
  classIri
    | .sample => voc "Sample"
    | .container => voc "Container"
  propertyIri
    | .mass => voc "mass"
    | .holder => voc "holder"
  range
    | .mass => .decimal
    | .holder => .entity .container
  slots
    | .sample => [.mass, .holder]
    | .container => []

abbrev ontology : Ontology :=
  .single "range" schema [("ex", "http://example.org/ac05/range/data#")]

def records : Records ontology where
  base := [
    node (ex "box_1") [.container],
    node (ex "s_filled") [.sample] [has .mass 5.0, has .holder (ex "box_1")],
    node (ex "s_unknown") [.sample] [unknown .mass, unknown .holder],
    node (ex "s_absent") [.sample] [absent .mass, absent .holder],
    node (ex "s_void") [.sample] [void .mass (ex "v_mass"), void .holder (ex "v_holder")],
    node (ex "s_missing") [.sample],
    node (ex "s_misfit") [.sample]
      [.raw .mass (.filled (.lit (.string "heavy"))), has .holder (ex "box_1")],
    node (ex "s_wrong_class") [.sample] [has .mass 5.0, has .holder (ex "s_filled")] ]

end SlotsRange

def main (args : List String) : IO UInt32 :=
  Leanonia.cli SlotsRange.ontology { data := SlotsRange.records } args
