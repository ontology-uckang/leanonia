import Leanonia

namespace LeanoniaTest.Ontology
open Leanonia

def plant (s : String) : IRI := ⟨"http://example.org/plant#" ++ s⟩
def graph (s : String) : IRI := ⟨"http://example.org/plant/graph/" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

namespace Base

inductive Class where
  | equipment | anomaly
  deriving DecidableEq, Repr

inductive Property where
  | label | temperature
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/plant/shapes/default#"
  Class := Class
  Property := Property
  classes := [.equipment, .anomaly]
  properties := [.label, .temperature]
  classIri
    | .equipment => plant "Equipment"
    | .anomaly => plant "Anomaly"
  propertyIri
    | .label => plant "label"
    | .temperature => plant "temperature"
  range
    | .label => .string
    | .temperature => .quantity [degC]

end Base

namespace Quality

def qlt (s : String) : IRI := ⟨"http://example.org/plant/quality#" ++ s⟩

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

end Quality

namespace Safety

def sft (s : String) : IRI := ⟨"http://example.org/plant/safety#" ++ s⟩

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

/--
error: Unknown constant `LeanoniaTest.Ontology.Safety.Property.defectType`

Note: Inferred this name from the expected resulting type of `.defectType`:
  Property
-/
#guard_msgs in
example : Schema where
  name := "safety"
  shapeNamespace := "http://example.org/plant/shapes/safety#"
  Class := Class
  Property := Property
  classes := [.hazard]
  properties := [.severity]
  classIri | .hazard => sft "Hazard"
  propertyIri | .severity => sft "severity"
  range | .severity => .string
  rules := [
    { name := "defect-type-required", target := .classes [.hazard], path := .prop .defectType,
      test := .minCount 1 } ]

end Safety

inductive Aspect where
  | safety | quality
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
  bindings := [
    { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard,
      when := .some (.prop .temperature) (.atLeast (.quantity ⟨80.0, degC⟩)) } ]

#guard ontology.problems == []
#guard ontology.contexts == [.base, .aspect .quality, .aspect .safety]
#guard ontology.contexts.map ontology.contextName == ["default", "quality", "safety"]
#guard ontology.vocabulary == [
  ("default", "class", plant "Equipment"),
  ("default", "class", plant "Anomaly"),
  ("default", "property", plant "label"),
  ("default", "property", plant "temperature"),
  ("quality", "class", Quality.qlt "DefectCause"),
  ("quality", "property", Quality.qlt "defectType"),
  ("safety", "class", Safety.sft "Hazard"),
  ("safety", "property", Safety.sft "severity")]
#guard ontology.vocabulary.length == 8
#guard ontology.bindings.map Binding.name == ["binding(DefectCause ~ Hazard)"]

inductive ClashingAspect where
  | quality | qualityAgain | safety
  deriving DecidableEq, Repr

abbrev clashing : Ontology where
  name := "clashing"
  base := Base.schema
  Aspect := ClashingAspect
  aspects := [.quality, .qualityAgain, .safety]
  schema
    | .quality | .qualityAgain => Quality.schema
    | .safety => Safety.schema
  graphIri
    | .quality | .qualityAgain => graph "quality"
    | .safety => graph "safety"
  bindings := [
    { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard },
    { left := .qualityAgain, leftClass := .defectCause, right := .safety,
      rightClass := .hazard } ]

#guard clashing.problems == [
  "duplicate context name quality",
  "duplicate shape namespace http://example.org/plant/shapes/quality#",
  "duplicate graph IRI http://example.org/plant/graph/quality",
  "duplicate binding binding(DefectCause ~ Hazard)"]

namespace Lone

inductive Class where
  | item
  deriving DecidableEq, Repr

inductive Property where
  | weight
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/lone/shapes#"
  Class := Class
  Property := Property
  classes := [.item]
  properties := [.weight]
  classIri | .item => ⟨"http://example.org/lone#Item"⟩
  propertyIri | .weight => ⟨"http://example.org/lone#weight"⟩
  range | .weight => .quantity []

end Lone

abbrev lone : Ontology := .single "lone" Lone.schema

#guard lone.name == "lone"
#guard lone.aspects.isEmpty
#guard lone.contexts.map lone.contextName == ["default"]
#guard lone.vocabulary == [
  ("default", "class", ⟨"http://example.org/lone#Item"⟩),
  ("default", "property", ⟨"http://example.org/lone#weight"⟩)]
#guard lone.problems == ["default: no units declared for http://example.org/lone#weight"]

end LeanoniaTest.Ontology
