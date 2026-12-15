import Leanonia

namespace OtherAspectProperty
open Leanonia

def plant (s : String) : IRI := ⟨"http://example.org/plant#" ++ s⟩
def qlt (s : String) : IRI := ⟨"http://example.org/plant/quality#" ++ s⟩
def sft (s : String) : IRI := ⟨"http://example.org/plant/safety#" ++ s⟩
def graph (s : String) : IRI := ⟨"http://example.org/plant/graph/" ++ s⟩

namespace Base

inductive Class where
  | anomaly
  deriving DecidableEq, Repr

inductive Property where
  | label
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/plant/shapes/default#"
  Class := Class
  Property := Property
  classes := [.anomaly]
  properties := [.label]
  classIri | .anomaly => plant "Anomaly"
  propertyIri | .label => plant "label"
  range | .label => .string

end Base

namespace Safety

inductive Class where
  | hazard
  deriving DecidableEq, Repr

inductive Property where
  | severity
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "safety"
  shapeNamespace := "http://example.org/plant/shapes/safety#"
  Class := Class
  Property := Property
  classes := [.hazard]
  properties := [.severity]
  classIri | .hazard => sft "Hazard"
  propertyIri | .severity => sft "severity"
  range | .severity => .string

end Safety

namespace Quality

inductive Class where
  | defectCause
  deriving DecidableEq, Repr

inductive Property where
  | defectType
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "quality"
  shapeNamespace := "http://example.org/plant/shapes/quality#"
  Class := Class
  Property := Property
  classes := [.defectCause]
  properties := [.defectType]
  classIri | .defectCause => qlt "DefectCause"
  propertyIri | .defectType => qlt "defectType"
  range | .defectType => .string
  rules := [
    { name := "severity-required", target := .classes [.defectCause], path := .prop .severity,
      test := .minCount 1 } ]

end Quality

inductive Aspect where
  | quality | safety
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "plant"
  base := Base.schema
  Aspect := Aspect
  aspects := [.quality, .safety]
  schema
    | .quality => Quality.schema
    | .safety => Safety.schema
  graphIri
    | .quality => graph "quality"
    | .safety => graph "safety"

end OtherAspectProperty
