import Leanonia

namespace Plant
open Leanonia

def plant (s : String) : IRI := ⟨"http://example.org/plant#" ++ s⟩
def unit (s : String) : IRI := ⟨"http://qudt.org/vocab/unit/" ++ s⟩
def degC : IRI := unit "DEG_C"
def mmPerSec : IRI := unit "MilliM-PER-SEC"
def ex (s : String) : IRI := ⟨"http://example.org/plant/data#" ++ s⟩

namespace Base

inductive Class where
  | equipment | anomaly | anomalousEquipment | watchedEquipment | escalatedAnomaly
  deriving DecidableEq, Repr

inductive Property where
  | label | onEquipment | temperature | vibration | partOf
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/plant/shapes/default#"
  Class := Class
  Property := Property
  classes := [.equipment, .anomaly, .anomalousEquipment, .watchedEquipment, .escalatedAnomaly]
  properties := [.label, .onEquipment, .temperature, .vibration, .partOf]
  classIri
    | .equipment => plant "Equipment"
    | .anomaly => plant "Anomaly"
    | .anomalousEquipment => plant "AnomalousEquipment"
    | .watchedEquipment => plant "WatchedEquipment"
    | .escalatedAnomaly => plant "EscalatedAnomaly"
  propertyIri
    | .label => plant "label"
    | .onEquipment => plant "onEquipment"
    | .temperature => plant "temperature"
    | .vibration => plant "vibration"
    | .partOf => plant "partOf"
  parents
    | .anomalousEquipment | .watchedEquipment => [.equipment]
    | .escalatedAnomaly => [.anomaly]
    | _ => []
  range
    | .label => .string
    | .onEquipment | .partOf => .entity .equipment
    | .temperature => .quantity [degC]
    | .vibration => .quantity [mmPerSec]
  slots
    | .equipment => [.label]
    | .anomaly => [.onEquipment, .temperature, .vibration]
    | _ => []
  rules := [
    { name := "vibration-nonnegative", target := .classes [.anomaly], path := .prop .vibration,
      test := .each (.atLeast (.decimal 0)) } ]
  defs := [
    { cls := .anomalousEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .anomaly)) },
    { cls := .watchedEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .escalatedAnomaly)) },
    { cls := .escalatedAnomaly,
      expr := .and (.cls .anomaly) (.some (.prop .onEquipment) (.cls .watchedEquipment)) } ]

end Base

namespace Maintenance

def mnt (s : String) : IRI := ⟨"http://example.org/plant/maintenance#" ++ s⟩

inductive Class where
  | failure
  deriving DecidableEq, Repr

inductive Property where
  | failureMode
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "maintenance"
  shapeNamespace := "http://example.org/plant/shapes/maintenance#"
  Class := Class
  Property := Property
  classes := [.failure]
  properties := [.failureMode]
  classIri | .failure => mnt "Failure"
  propertyIri | .failureMode => mnt "failureMode"
  range | .failureMode => .string
  slots | .failure => [.failureMode]

end Maintenance

namespace Quality

def qlt (s : String) : IRI := ⟨"http://example.org/plant/quality#" ++ s⟩

inductive Class where
  | defectCause
  deriving DecidableEq, Repr

inductive Property where
  | defectType | affectedUnits
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "quality"
  shapeNamespace := "http://example.org/plant/shapes/quality#"
  Class := Class
  Property := Property
  classes := [.defectCause]
  properties := [.defectType, .affectedUnits]
  classIri | .defectCause => qlt "DefectCause"
  propertyIri
    | .defectType => qlt "defectType"
    | .affectedUnits => qlt "affectedUnits"
  range
    | .defectType => .string
    | .affectedUnits => .integer
  slots | .defectCause => [.defectType]
  rules := [
    { name := "affected-units-nonnegative", target := .classes [.defectCause],
      path := .prop .affectedUnits, test := .each (.atLeast (.integer 0)) } ]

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
  slots | .hazard => [.severity]
  rules := [
    { name := "severity-scale", target := .classes [.hazard], path := .prop .severity,
      test := .each (.oneOf
        [.lit (.string "low"), .lit (.string "medium"), .lit (.string "high")]) } ]

end Safety

inductive Aspect where
  | maintenance | quality | safety
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "plant"
  base := Base.schema
  Aspect := Aspect
  aspects := [.maintenance, .quality, .safety]
  schema
    | .maintenance => Maintenance.schema
    | .quality => Quality.schema
    | .safety => Safety.schema
  graphIri
    | .maintenance => ⟨"http://example.org/plant/graph/maintenance"⟩
    | .quality => ⟨"http://example.org/plant/graph/quality"⟩
    | .safety => ⟨"http://example.org/plant/graph/safety"⟩
  bindings := [
    { left := .maintenance, leftClass := .failure, right := .quality, rightClass := .defectCause },
    { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard,
      when := .some (.prop .temperature) (.atLeast (.quantity ⟨80.0, degC⟩)) } ]
  prefixes := [("plant", "http://example.org/plant#"), ("ex", "http://example.org/plant/data#")]

def records : Records ontology where
  base := [
    node (ex "press_1") [.equipment] [has .label "Press 1", has .partOf (ex "line_3")],
    node (ex "line_3") [.equipment] [has .label "Line 3", has .partOf (ex "site_1")],
    node (ex "site_1") [.equipment] [has .label "Site 1"],
    node (ex "anomaly_85") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨85.0, degC⟩, unknown .vibration],
    node (ex "anomaly_80") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨80.0, degC⟩, absent .vibration],
    node (ex "anomaly_79") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨79.9, degC⟩,
       has .vibration ⟨4.2, mmPerSec⟩] ]
  aspects
    | .maintenance => [node (ex "anomaly_85") [.failure] [has .failureMode "overheating"]]
    | .quality => [
        node (ex "anomaly_85") [.defectCause] [has .defectType "warping", has .affectedUnits 12] ]
    | .safety => [
        node (ex "anomaly_85") [.hazard] [has .severity "high"],
        node (ex "anomaly_80") [.hazard] [has .severity "medium"],
        node (ex "anomaly_79") [.hazard] [has .severity "low"] ]

def temperatures : Query ontology where
  name := "temperatures"
  context := .base
  select := ["anomaly", "equipment", "temperature"]
  pattern := [
    .isA (.var "anomaly") .anomaly,
    .fact (.var "anomaly") .onEquipment (.var "e"),
    .fact (.var "e") .label (.var "equipment"),
    .fact (.var "anomaly") .temperature (.var "temperature") ]

def vibrations : Query ontology where
  name := "vibrations"
  context := .base
  select := ["anomaly", "temperature", "vibration"]
  pattern := [
    .isA (.var "anomaly") .anomaly,
    .fact (.var "anomaly") .temperature (.var "temperature"),
    .fact (.var "anomaly") .vibration (.var "vibration") ]

def hazards : Query ontology where
  name := "hazards"
  context := .aspect .safety
  select := ["anomaly", "severity"]
  pattern := [
    .isA (.var "anomaly") .hazard,
    .fact (.var "anomaly") .severity (.var "severity") ]

def equipmentUnits : Query ontology where
  name := "equipment-units"
  context := .base
  select := ["equipment", "unit", "label"]
  pattern := [
    .isA (.var "equipment") .equipment,
    .path (.var "equipment") (.plus (.prop .partOf)) (.var "unit"),
    .fact (.var "unit") .label (.var "label") ]

def app : App ontology :=
  { data := records, queries := [temperatures, vibrations, hazards, equipmentUnits] }

def dataset : Dataset ontology := records.build

def viewCells (c : Context Aspect) (subject : IRI) (p : (ontology.schemaOf c).Property) :
    Option (List (Slot IRI (Value IRI))) :=
  (dataset.find? subject).map fun e =>
    ((dataset.view.get c).cells e p).map fun cell =>
      cell.map dataset.iri (fun value => value.map dataset.iri)

def interpretedIn (subject : IRI) : Option (List Aspect) :=
  (dataset.find? subject).map fun e =>
    ontology.aspects.filter fun a => !((dataset.view.aspects a).typesOf e).isEmpty

#guard ontology.problems == []

#guard ontology.bindings.map Binding.name ==
  ["binding(Failure ~ DefectCause)", "binding(DefectCause ~ Hazard)"]

#guard ontology.contexts.map ontology.contextName == ["default", "maintenance", "quality", "safety"]

#guard ontology.vocabulary.length == 17

#guard Base.schema.allRules.map Rule.name == [
  "slot(label)", "consistent(label)", "range(label)",
  "slot(onEquipment)", "consistent(onEquipment)", "range(onEquipment)",
  "slot(temperature)", "consistent(temperature)", "range(temperature)", "unit(temperature)",
  "slot(vibration)", "consistent(vibration)", "range(vibration)", "unit(vibration)",
  "consistent(partOf)", "range(partOf)",
  "vibration-nonnegative"]

#guard Maintenance.schema.allRules.map Rule.name ==
  ["slot(failureMode)", "consistent(failureMode)", "range(failureMode)"]

#guard Quality.schema.allRules.map Rule.name == [
  "slot(defectType)", "consistent(defectType)", "range(defectType)",
  "consistent(affectedUnits)", "range(affectedUnits)",
  "affected-units-nonnegative"]

#guard Safety.schema.allRules.map Rule.name ==
  ["slot(severity)", "consistent(severity)", "range(severity)", "severity-scale"]

#guard interpretedIn (ex "anomaly_85") == some [.maintenance, .quality, .safety]
#guard interpretedIn (ex "anomaly_80") == some [.safety]
#guard interpretedIn (ex "anomaly_79") == some [.safety]

#guard viewCells .base (ex "anomaly_85") .vibration == some [.unknown none]
#guard viewCells .base (ex "anomaly_80") .vibration == some [.absent]
#guard viewCells .base (ex "anomaly_79") .vibration ==
  some [.filled (.lit (.quantity ⟨4.2, mmPerSec⟩))]

#guard viewCells .base (ex "anomaly_85") .temperature ==
  some [.filled (.lit (.quantity ⟨85.0, degC⟩))]
#guard viewCells .base (ex "anomaly_80") .temperature ==
  some [.filled (.lit (.quantity ⟨80.0, degC⟩))]
#guard viewCells .base (ex "anomaly_79") .temperature ==
  some [.filled (.lit (.quantity ⟨79.9, degC⟩))]

#guard viewCells (.aspect .safety) (ex "anomaly_85") .severity ==
  some [.filled (.lit (.string "high"))]
#guard viewCells (.aspect .safety) (ex "anomaly_80") .severity ==
  some [.filled (.lit (.string "medium"))]
#guard viewCells (.aspect .safety) (ex "anomaly_79") .severity ==
  some [.filled (.lit (.string "low"))]

#guard (ClassifyReport.of dataset (classify dataset)).table ==
  "classified: 6 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "memberships: 1\n" ++
  "  context  class               entity      basis\n" ++
  "  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)\n"

#guard (ClassifyReport.of dataset (classify dataset)).json ==
  "{\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 6,\n" ++
  "  \"memberships\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_1\", " ++
    "\"class\": \"http://example.org/plant#AnomalousEquipment\", \"recorded\": false, " ++
    "\"definitions\": [\"definition(AnomalousEquipment)\"]}\n" ++
  "  ]\n" ++
  "}\n"

def steps : Records ontology where
  base := [
    node (ex "press_9") [.equipment] [has .label "Press 9"],
    node (ex "anomaly_77") [.anomaly]
      [has .onEquipment (ex "press_9"), void .temperature (ex "reading_77"),
       has .vibration ⟨0.7, mmPerSec⟩],
    node (ex "anomaly_91") [.anomaly]
      [has .onEquipment (ex "press_9"), has .temperature ⟨91.0, degC⟩,
       has .vibration ⟨1.0, mmPerSec⟩],
    node (ex "anomaly_92") [.anomaly]
      [has .onEquipment (ex "press_9"), has .temperature ⟨92.0, degC⟩,
       has .vibration ⟨1.0, mmPerSec⟩],
    node (ex "anomaly_93") [.anomaly]
      [has .onEquipment (ex "press_9"), has .temperature ⟨93.0, degC⟩,
       has .vibration ⟨1.0, mmPerSec⟩] ]
  aspects
    | .maintenance => [
        node (ex "anomaly_91") [.failure] [has .failureMode "overheating"],
        node (ex "anomaly_93") [.failure] [has .failureMode "overheating"] ]
    | .quality => [
        node (ex "anomaly_91") [.defectCause] [has .defectType "warping"],
        node (ex "anomaly_93") [.defectCause] [has .defectType "warping"] ]
    | .safety => [
        node (ex "anomaly_77") [.hazard] [has .severity "high"],
        node (ex "anomaly_91") [.hazard] [has .severity "high"],
        node (ex "anomaly_92") [.hazard] [has .severity "high"],
        node (ex "anomaly_93") [.hazard] [void .severity (ex "severity_93")] ]
  events := [
    { id := ex "ev_77", fills := [(ex "reading_77", .lit (.quantity ⟨85.0, degC⟩))] },
    { id := ex "ev_91", begins := [ex "anomaly_91"] },
    { id := ex "ev_92", begins := [ex "anomaly_92"] },
    { id := ex "ev_93", fills := [(ex "severity_93", .lit (.string "medium"))] } ]

def stepData : Dataset ontology := steps.build

#guard (Report.of stepData (check stepData)).table ==
  "checked: 3 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 0\n" ++
  "pending: 2\n" ++
  "  context  entity         void            detail\n" ++
  "  default  ex:anomaly_77  ex:reading_77   waiting for an event to fill temperature\n" ++
  "  safety   ex:anomaly_93  ex:severity_93  waiting for an event to fill severity\n"

#guard match stepData.apply (.commit (ex "ev_77")) with
  | .rejected tried _ lc =>
    (rows tried lc.findings).map (fun row => (row.context, row.entity, row.rule, row.detail)) ==
      [("-", ex "anomaly_77", "binding(DefectCause ~ Hazard)",
        "Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)")]
  | _ => false

#guard match stepData.apply (.commit (ex "ev_91")) with
  | .accepted _ _ lc => lc.findings.isEmpty
  | _ => false

#guard match stepData.apply (.commit (ex "ev_92")) with
  | .rejected tried _ lc =>
    (rows tried lc.findings).map (fun row => (row.context, row.entity, row.rule, row.detail)) ==
      [("-", ex "anomaly_92", "binding(DefectCause ~ Hazard)",
        "Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)")]
  | _ => false

#guard match stepData.apply (.commit (ex "ev_77")) with
  | .rejected _ _ lc => lc.bindings == ["binding(DefectCause ~ Hazard)"]
  | _ => false

#guard match stepData.apply (.commit (ex "ev_93")) with
  | .accepted _ _ lc => lc.bindings == []
  | _ => false

end Plant
