import Leanonia
import Plant

namespace LeanoniaTest.Report
open Leanonia

def lab (s : String) : IRI := ⟨"http://example.org/lab#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/lab/data#" ++ s⟩
def unit (s : String) : IRI := ⟨"http://qudt.org/vocab/unit/" ++ s⟩
def mmPerSec : IRI := unit "MilliM-PER-SEC"
def degC : IRI := unit "DEG_C"

inductive Class where
  | sample | batch | datum | reading | sensor | coffee | tea
  deriving DecidableEq, Repr

inductive Property where
  | mass | tag | input | output | about | vibration
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/lab/shapes#"
  Class := Class
  Property := Property
  classes := [.sample, .batch, .datum, .reading, .sensor, .coffee, .tea]
  properties := [.mass, .tag, .input, .output, .about, .vibration]
  classIri
    | .sample => lab "Sample"
    | .batch => lab "Batch"
    | .datum => lab "Datum"
    | .reading => lab "Reading"
    | .sensor => lab "Sensor"
    | .coffee => lab "Coffee"
    | .tea => lab "Tea"
  propertyIri
    | .mass => lab "mass"
    | .tag => lab "tag"
    | .input => lab "input"
    | .output => lab "output"
    | .about => lab "about"
    | .vibration => lab "vibration"
  range
    | .mass => .decimal
    | .tag => .string
    | .input | .output | .about => .anyEntity
    | .vibration => .quantity [mmPerSec]
  rules := [
    { name := "mass-required", target := .classes [.sample], path := .prop .mass,
      test := .minCount 1 },
    { name := "tag-pair", target := .classes [.batch], path := .prop .tag, test := .minCount 2 },
    { name := "tag-limit", target := .classes [.batch], path := .prop .tag, test := .maxCount 2,
      message := "a batch carries at most 2 tags" },
    { name := "provenance", target := .classes [.datum],
      path := .seq (.inv .output) (.prop .input), test := .minCount 1 },
    { name := "about-drink", target := .classes [.reading], path := .prop .about,
      test := .minCountOf 1 (.or (.isA .coffee) (.isA .tea)) },
    { name := "nonnegative", target := .classes [.sensor], path := .prop .vibration,
      test := .each (.atLeast (.decimal 0)) } ]

abbrev ontology : Ontology :=
  .single "lab" schema [("lab", "http://example.org/lab#"), ("ex", "http://example.org/lab/data#")]

#guard ontology.problems == []

def violationRows {O : Ontology} (r : Records O) : List (IRI × String × String) :=
  let d := r.build
  (Report.of d (check d)).sorted.violations.map fun row => (row.entity, row.rule, row.detail)

def pendingRows {O : Ontology} (r : Records O) : List (IRI × IRI × IRI) :=
  let d := r.build
  (Report.of d (check d)).sorted.pending.map fun p => (p.entity, p.void, p.property)

def records : Records ontology where
  base := [
    node (ex "sensor_1") [.sensor] [has .vibration ⟨-0.5, mmPerSec⟩],
    node (ex "sensor_2") [.sensor] [has .vibration ⟨-1, degC⟩, has .vibration ⟨-2, degC⟩],
    node (ex "s_missing") [.sample],
    node (ex "s_absent") [.sample] [absent .mass],
    node (ex "s_mixed") [.sample] [has .mass 7, absent .mass],
    node (ex "b_one") [.batch] [has .tag "x"],
    node (ex "b_three") [.batch] [has .tag "x", has .tag "y", has .tag "z"],
    node (ex "d_orphan") [.datum],
    node (ex "r_water") [.reading] [has .about (ex "water")],
    node (ex "r_absent") [.reading] [absent .about] ]

#guard violationRows records == [
  (ex "b_one", "tag-pair", "1 value, at least 2 required"),
  (ex "b_three", "tag-limit", "a batch carries at most 2 tags (3 values, at most 2 allowed)"),
  (ex "d_orphan", "provenance", "no value along ^output/input"),
  (ex "r_absent", "about-drink",
    "marked absent, at least 1 matching (type Coffee) or (type Tea) required"),
  (ex "r_water", "about-drink",
    "0 values matching (type Coffee) or (type Tea), at least 1 required"),
  (ex "s_absent", "mass-required", "marked absent, at least 1 value required"),
  (ex "s_missing", "mass-required", "slot missing without a marker"),
  (ex "s_mixed", "consistent(mass)", "absent together with 7"),
  (ex "sensor_1", "nonnegative", "value -0.5 MilliM-PER-SEC fails >= 0"),
  (ex "sensor_2", "unit(vibration)", "values -1 DEG_C, -2 DEG_C fail unit in (MilliM-PER-SEC)"),
  (ex "sensor_2", "nonnegative", "values -1 DEG_C, -2 DEG_C fail >= 0")]

def voids : Records ontology where
  base := [
    node (ex "s_late") [.sample] [void .tag (ex "v_2"), void .mass (ex "v_1")],
    node (ex "s_early") [.sample] [void .tag (ex "v_shared"), void .mass (ex "v_shared")] ]

#guard violationRows voids == []

#guard pendingRows voids == [
  (ex "s_early", ex "v_shared", lab "mass"),
  (ex "s_early", ex "v_shared", lab "tag"),
  (ex "s_late", ex "v_1", lab "mass"),
  (ex "s_late", ex "v_2", lab "tag")]

def importRow : Row where
  contextRank := 0
  context := "default"
  entity := ex "a_first"
  ruleRank := 0
  rule := "import"
  detail := "unreadable line"

def appended : Report :=
  let d := ({ base := [node (ex "s_missing") [.sample]] } : Records ontology).build
  let report := Report.of d (check d)
  { report with violations := report.violations ++ [importRow] }

#guard appended.table ==
  "checked: 1 entity in 1 context (default)\n" ++
  "violations: 2\n" ++
  "  context  entity        rule           detail\n" ++
  "  default  ex:a_first    import         unreadable line\n" ++
  "  default  ex:s_missing  mass-required  slot missing without a marker\n" ++
  "pending: 0\n"

#guard appended.json ==
  "{\n" ++
  "  \"contexts\": [\"default\"],\n" ++
  "  \"entities\": 1,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/lab/data#a_first\", " ++
    "\"rule\": \"import\", \"detail\": \"unreadable line\"},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/lab/data#s_missing\", " ++
    "\"rule\": \"mass-required\", \"detail\": \"slot missing without a marker\"}\n" ++
  "  ],\n" ++
  "  \"pending\": []\n" ++
  "}\n"

def a (s : String) : IRI := ⟨"http://example.org/a#" ++ s⟩
def b (s : String) : IRI := ⟨"http://example.org/b#" ++ s⟩

def scrambled : Report where
  prefixes := [("z", "http://example.org/a#"), ("a", "http://example.org/b#")]
  contexts := ["default", "audit"]
  entities := 2
  violations := [
    { contextRank := 1, context := "audit", entity := a "x", ruleRank := 0, rule := "r0",
      detail := "d" },
    { contextRank := 0, context := "default", entity := b "x", ruleRank := 0, rule := "r0",
      detail := "d" },
    { contextRank := 0, context := "default", entity := a "x", ruleRank := 1, rule := "r1",
      detail := "d" },
    { contextRank := 0, context := "default", entity := a "x", ruleRank := 0, rule := "r9",
      detail := "d2" },
    { contextRank := 0, context := "default", entity := a "x", ruleRank := 0, rule := "r9",
      detail := "d1" } ]
  pending := [
    { contextRank := 1, context := "audit", entity := a "x", void := a "v", property := lab "p",
      propertyName := "p" },
    { contextRank := 0, context := "default", entity := b "x", void := b "v", property := lab "p",
      propertyName := "p" } ]

#guard scrambled.table ==
  "checked: 2 entities in 2 contexts (default, audit)\n" ++
  "violations: 5\n" ++
  "  context  entity  rule  detail\n" ++
  "  default  z:x     r9    d1\n" ++
  "  default  z:x     r9    d2\n" ++
  "  default  z:x     r1    d\n" ++
  "  default  a:x     r0    d\n" ++
  "  audit    z:x     r0    d\n" ++
  "pending: 2\n" ++
  "  context  entity  void  detail\n" ++
  "  default  a:x     a:v   waiting for an event to fill p\n" ++
  "  audit    z:x     z:v   waiting for an event to fill p\n"

#guard Util.abbreviate [("ex", "http://example.org/"), ("lab", "http://example.org/lab#")]
  (lab "mass") == "lab:mass"
#guard Util.abbreviate [("lab", "http://example.org/lab#"), ("ex", "http://example.org/")]
  (lab "mass") == "lab:mass"
#guard Util.abbreviate [("lab", "http://example.org/lab#")] ⟨"http://example.org/lab#"⟩ ==
  "http://example.org/lab#"
#guard Util.abbreviate [("lab", "http://example.org/lab#")] (ex "s_1") ==
  "http://example.org/lab/data#s_1"

#guard Util.jsonString "say \"hi\"" == "\"say \\\"hi\\\"\""
#guard Util.jsonString "C:\\data" == "\"C:\\\\data\""
#guard Util.jsonString "line\nnext" == "\"line\\nnext\""
#guard Util.jsonString "a\tb" == "\"a\\tb\""
#guard Util.jsonString "bell\u0007" == "\"bell\\u0007\""
#guard Util.jsonString "5 µg/L" == "\"5 µg/L\""

#guard Util.thousands 0 == "0"
#guard Util.thousands 999 == "999"
#guard Util.thousands 1000 == "1,000"
#guard Util.thousands 40212 == "40,212"
#guard Util.thousands 1000000 == "1,000,000"
#guard Util.plural 1 "quad" "quads" == "1 quad"
#guard Util.plural 999 "quad" "quads" == "999 quads"
#guard Util.plural 1000 "quad" "quads" == "1,000 quads"
#guard Util.plural 1234567 "entity" "entities" == "1,234,567 entities"

def readLine (quads : Nat) (contexts : List String) (unknownGraphs : Nat) : String :=
  let r : Report := { prefixes := [], contexts := ["default"], entities := 0, violations := []
                      pending := [], read := some { quads, contexts, unknownGraphs } }
  (r.table.splitOn "\n").headD ""

#guard readLine 11 ["default"] 0 == "read: 11 quads, 1 context (default)"
#guard readLine 40212 ["default", "quality"] 0 ==
  "read: 40,212 quads, 2 contexts (default, quality)"
#guard readLine 31 ["default", "quality", "safety"] 1 ==
  "read: 31 quads, 3 contexts (default, quality, safety), 1 unknown graph"
#guard readLine 1 [] 2 == "read: 1 quad, 0 contexts, 2 unknown graphs"

def thousandRows : Report where
  prefixes := []
  contexts := ["default"]
  entities := 1000
  violations := (List.range 1000).map fun k =>
    { contextRank := 0, context := "default", entity := ex s!"s_{k}", ruleRank := 0
      rule := "mass-required", detail := "slot missing without a marker" }
  pending := []

#guard (thousandRows.table.splitOn "\n").take 2 ==
  ["checked: 1,000 entities in 1 context (default)", "violations: 1,000"]

def mixed : Records ontology where
  base := [node (ex "s_mixed") [.sample] [has .mass 7, absent .mass]]

def mixedReport : Report :=
  let d := mixed.build
  (Report.of d (check d)).addImport {
    records := mixed, quads := 4, contexts := [.base]
    diagnostics := #[
      { context := none, entity := ex "ev_1"
        issue := .malformed "hrdf:status must be hrdf:Committed or hrdf:Aborted" },
      { context := some .base, entity := ex "s_mixed"
        issue := .malformed "rdf:type needs a class IRI" }] } (strict := false)

#guard mixedReport.table ==
  "read: 4 quads, 1 context (default)\n" ++
  "checked: 1 entity in 1 context (default)\n" ++
  "violations: 3\n" ++
  "  context  entity      rule              detail\n" ++
  "  default  ex:s_mixed  import            rdf:type needs a class IRI\n" ++
  "  default  ex:s_mixed  consistent(mass)  absent together with 7\n" ++
  "  -        ex:ev_1     import            hrdf:status must be hrdf:Committed or hrdf:Aborted\n" ++
  "pending: 0\n" ++
  "unknown vocabulary: 0\n"
#guard mixedReport.exitCode == 1

def hazard : Records Plant.ontology where
  base := [node (Plant.ex "press_2") [.equipment] [has .label "Press 2"]]
  aspects
    | .safety => [node (Plant.ex "press_2") [.hazard]]
    | _ => []

def hazardReport : Report :=
  let d := hazard.build
  (Report.of d (check d)).addImport {
    records := hazard, quads := 1234, contexts := [.base, .aspect .safety]
    diagnostics := #[
      { context := none, entity := Plant.ex "ev_1"
        issue := .malformed "hrdf:fills needs a node, not a literal" },
      { context := some .base, entity := Plant.ex "press_2"
        issue := .unknown .predicate (Plant.plant "operator") },
      { context := some (.aspect .safety), entity := Plant.ex "press_2"
        issue := .foreign .predicate (Plant.plant "label") .base },
      { context := none, entity := Plant.ex "press_2"
        issue := .unknownGraph ⟨"http://example.org/plant/graph/finance"⟩ 2 },
      { context := none, entity := Plant.ex "press_2"
        issue := .unknownGraph ⟨"http://example.org/plant/graph/audit"⟩ 1 }] } (strict := false)

#guard hazardReport.table ==
  "read: 1,234 quads, 2 contexts (default, safety), 2 unknown graphs\n" ++
  "checked: 1 entity in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 3\n" ++
  "  context  entity      rule            detail\n" ++
  "  safety   ex:press_2  vocabulary      predicate plant:label, declared in default\n" ++
  "  safety   ex:press_2  slot(severity)  slot missing without a marker\n" ++
  "  -        ex:ev_1     import          hrdf:fills needs a node, not a literal\n" ++
  "pending: 0\n" ++
  "unknown vocabulary: 3\n" ++
  "  context  iri                                     used as    uses  first entity\n" ++
  "  default  plant:operator                          predicate  1     ex:press_2\n" ++
  "  -        http://example.org/plant/graph/audit    graph      1     ex:press_2\n" ++
  "  -        http://example.org/plant/graph/finance  graph      2     ex:press_2\n"

#guard hazardReport.json ==
  "{\n" ++
  "  \"read\": {\"quads\": 1234, \"contexts\": [\"default\", \"safety\"], " ++
    "\"unknownGraphs\": 2},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 1,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"safety\", \"entity\": \"http://example.org/plant/data#press_2\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"predicate plant:label, declared in default\"},\n" ++
  "    {\"context\": \"safety\", \"entity\": \"http://example.org/plant/data#press_2\", " ++
    "\"rule\": \"slot(severity)\", \"detail\": \"slot missing without a marker\"},\n" ++
  "    {\"context\": \"-\", \"entity\": \"http://example.org/plant/data#ev_1\", " ++
    "\"rule\": \"import\", \"detail\": \"hrdf:fills needs a node, not a literal\"}\n" ++
  "  ],\n" ++
  "  \"pending\": [],\n" ++
  "  \"unknown\": [\n" ++
  "    {\"context\": \"default\", \"iri\": \"http://example.org/plant#operator\", " ++
    "\"usedAs\": \"predicate\", \"uses\": 1, " ++
    "\"entity\": \"http://example.org/plant/data#press_2\"},\n" ++
  "    {\"context\": \"-\", \"iri\": \"http://example.org/plant/graph/audit\", " ++
    "\"usedAs\": \"graph\", \"uses\": 1, " ++
    "\"entity\": \"http://example.org/plant/data#press_2\"},\n" ++
  "    {\"context\": \"-\", \"iri\": \"http://example.org/plant/graph/finance\", " ++
    "\"usedAs\": \"graph\", \"uses\": 2, " ++
    "\"entity\": \"http://example.org/plant/data#press_2\"}\n" ++
  "  ]\n" ++
  "}\n"

def vocabularyImport : Import.Imported Plant.ontology where
  records := {}
  quads := 1300
  contexts := [.base, .aspect .quality]
  diagnostics := #[
    { context := some .base, entity := Plant.ex "press_9"
      issue := .unknown .predicate (Plant.plant "operator") },
    { context := some .base, entity := Plant.ex "anomaly_9"
      issue := .unknown .predicate (Plant.plant "operator") },
    { context := some .base, entity := Plant.ex "press_9"
      issue := .unknown .predicate (Plant.plant "operator") },
    { context := none, entity := Plant.ex "anomaly_9"
      issue := .unknownGraph ⟨"http://example.org/plant/graph/finance"⟩ 1234 },
    { context := some (.aspect .quality), entity := Plant.ex "anomaly_9"
      issue := .foreign .predicate (Plant.plant "label") .base },
    { context := some (.aspect .quality), entity := Plant.ex "anomaly_9"
      issue := .foreign .predicate (Plant.plant "label") .base },
    { context := some .base, entity := Plant.ex "press_9"
      issue := .unknown .type (Plant.plant "Robot") },
    { context := some .base, entity := Plant.ex "anomaly_9"
      issue := .unknown .predicate (Plant.plant "assignee") }]

def vocabularyReport (strict : Bool) : Report :=
  let d := vocabularyImport.records.build
  (Report.of d (check d)).addImport vocabularyImport strict

def vocabularyHead : String :=
  "read: 1,300 quads, 2 contexts (default, quality), 1 unknown graph\n" ++
  "checked: 0 entities in 4 contexts (default, maintenance, quality, safety)\n"

#guard (vocabularyReport false).table == vocabularyHead ++
  "violations: 1\n" ++
  "  context  entity        rule        detail\n" ++
  "  quality  ex:anomaly_9  vocabulary  predicate plant:label, declared in default\n" ++
  "pending: 0\n" ++
  "unknown vocabulary: 4\n" ++
  "  context  iri                                     used as    uses   first entity\n" ++
  "  default  plant:assignee                          predicate  1      ex:anomaly_9\n" ++
  "  default  plant:operator                          predicate  3      ex:press_9\n" ++
  "  default  plant:Robot                             type       1      ex:press_9\n" ++
  "  -        http://example.org/plant/graph/finance  graph      1,234  ex:anomaly_9\n"
#guard (vocabularyReport false).exitCode == 1

#guard (vocabularyReport false).json ==
  "{\n" ++
  "  \"read\": {\"quads\": 1300, \"contexts\": [\"default\", \"quality\"], " ++
    "\"unknownGraphs\": 1},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 0,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"quality\", \"entity\": \"http://example.org/plant/data#anomaly_9\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"predicate plant:label, declared in default\"}\n" ++
  "  ],\n" ++
  "  \"pending\": [],\n" ++
  "  \"unknown\": [\n" ++
  "    {\"context\": \"default\", \"iri\": \"http://example.org/plant#assignee\", " ++
    "\"usedAs\": \"predicate\", \"uses\": 1, " ++
    "\"entity\": \"http://example.org/plant/data#anomaly_9\"},\n" ++
  "    {\"context\": \"default\", \"iri\": \"http://example.org/plant#operator\", " ++
    "\"usedAs\": \"predicate\", \"uses\": 3, " ++
    "\"entity\": \"http://example.org/plant/data#press_9\"},\n" ++
  "    {\"context\": \"default\", \"iri\": \"http://example.org/plant#Robot\", " ++
    "\"usedAs\": \"type\", \"uses\": 1, " ++
    "\"entity\": \"http://example.org/plant/data#press_9\"},\n" ++
  "    {\"context\": \"-\", \"iri\": \"http://example.org/plant/graph/finance\", " ++
    "\"usedAs\": \"graph\", \"uses\": 1234, " ++
    "\"entity\": \"http://example.org/plant/data#anomaly_9\"}\n" ++
  "  ]\n" ++
  "}\n"

#guard (vocabularyReport true).table == vocabularyHead ++
  "violations: 6\n" ++
  "  context  entity                                  rule        detail\n" ++
  "  default  ex:anomaly_9                            vocabulary  " ++
    "unknown predicate plant:assignee\n" ++
  "  default  ex:anomaly_9                            vocabulary  " ++
    "unknown predicate plant:operator\n" ++
  "  default  ex:press_9                              vocabulary  " ++
    "unknown predicate plant:operator\n" ++
  "  default  ex:press_9                              vocabulary  unknown type plant:Robot\n" ++
  "  quality  ex:anomaly_9                            vocabulary  " ++
    "predicate plant:label, declared in default\n" ++
  "  -        http://example.org/plant/graph/finance  vocabulary  " ++
    "unknown graph, 1,234 quads not checked\n" ++
  "pending: 0\n"
#guard (vocabularyReport true).exitCode == 1

#guard (vocabularyReport true).json ==
  "{\n" ++
  "  \"read\": {\"quads\": 1300, \"contexts\": [\"default\", \"quality\"], " ++
    "\"unknownGraphs\": 1},\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 0,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#anomaly_9\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"unknown predicate plant:assignee\"},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#anomaly_9\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"unknown predicate plant:operator\"},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_9\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"unknown predicate plant:operator\"},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/plant/data#press_9\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"unknown type plant:Robot\"},\n" ++
  "    {\"context\": \"quality\", \"entity\": \"http://example.org/plant/data#anomaly_9\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"predicate plant:label, declared in default\"},\n" ++
  "    {\"context\": \"-\", \"entity\": \"http://example.org/plant/graph/finance\", " ++
    "\"rule\": \"vocabulary\", \"detail\": \"unknown graph, 1,234 quads not checked\"}\n" ++
  "  ],\n" ++
  "  \"pending\": [],\n" ++
  "  \"unknown\": []\n" ++
  "}\n"

def plantReport : Report := Report.of Plant.records.build (check Plant.records.build)

#guard plantReport.table ==
  "checked: 6 entities in 4 contexts (default, maintenance, quality, safety)\n" ++
  "violations: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause " ++
    "in quality (when temperature >= 80.0 DEG_C)\n" ++
  "pending: 0\n"

#guard plantReport.json ==
  "{\n" ++
  "  \"contexts\": [\"default\", \"maintenance\", \"quality\", \"safety\"],\n" ++
  "  \"entities\": 6,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"-\", \"entity\": \"http://example.org/plant/data#anomaly_80\", \"rule\": " ++
    "\"binding(DefectCause ~ Hazard)\", \"detail\": \"Hazard in safety but no DefectCause in " ++
    "quality (when temperature >= 80.0 DEG_C)\"}\n" ++
  "  ],\n" ++
  "  \"pending\": []\n" ++
  "}\n"

def stepTable (s : Step Plant.ontology) (title : String) : String :=
  let report (accepted : Bool) (after : Dataset Plant.ontology) (r : Records Plant.ontology)
      (lc : LocalCheck Plant.ontology) :=
    runTable Plant.ontology.prefixes 1
      [stepReport Plant.stepData title "commit" [] accepted after r lc]
  match Plant.stepData.apply s with
  | .accepted after r lc => report true after r lc
  | .rejected tried r lc => report false tried r lc
  | .error reasons => "\n".intercalate reasons ++ "\n"

#guard stepTable (.commit (Plant.ex "ev_77")) "commit ex:ev_77" ==
  "step 1: commit ex:ev_77\n" ++
  "result: rejected\n" ++
  "checked: 5 rules (default: slot(temperature), consistent(temperature), range(temperature), " ++
    "unit(temperature); -: binding(DefectCause ~ Hazard))\n" ++
  "events: 1\n" ++
  "  event     status   fills                        begins  ends\n" ++
  "  ex:ev_77  pending  ex:reading_77 := 85.0 DEG_C  -       -\n" ++
  "reasons: 1\n" ++
  "  context  entity         rule                           detail\n" ++
  "  -        ex:anomaly_77  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause " ++
    "in quality (when temperature >= 80.0 DEG_C)\n" ++
  "run: rejected at step 1 of 1\n"

namespace Negation

def neg (s : String) : IRI := ⟨"http://example.org/neg#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/neg/data#" ++ s⟩

inductive Class where
  | sample
  deriving DecidableEq, Repr

inductive Property where
  | mass
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/neg/shapes#"
  Class := Class
  Property := Property
  classes := [.sample]
  properties := [.mass]
  classIri | .sample => neg "Sample"
  propertyIri | .mass => neg "mass"
  range | .mass => .decimal
  rules := [
    { name := "mass-forbidden", target := .classes [.sample], path := .prop .mass,
      test := .not (.minCount 1) } ]

abbrev ontology : Ontology := .single "neg" schema [("ex", "http://example.org/neg/data#")]

#guard ontology.problems == []

def records : Records ontology where
  base := [
    node (ex "s_filled") [.sample] [has .mass 5.0],
    node (ex "s_unknown") [.sample] [unknown .mass],
    node (ex "s_absent") [.sample] [absent .mass],
    node (ex "s_void") [.sample] [void .mass (ex "v_mass")],
    node (ex "s_missing") [.sample] ]

def report : Report := Report.of records.build (check records.build)

#guard report.table ==
  "checked: 5 entities in 1 context (default)\n" ++
  "violations: 2\n" ++
  "  context  entity        rule            detail\n" ++
  "  default  ex:s_filled   mass-forbidden  the negated test is satisfied\n" ++
  "  default  ex:s_unknown  mass-forbidden  the negated test is satisfied\n" ++
  "pending: 1\n" ++
  "  context  entity     void       detail\n" ++
  "  default  ex:s_void  ex:v_mass  waiting for an event to fill mass\n"

#guard report.json ==
  "{\n" ++
  "  \"contexts\": [\"default\"],\n" ++
  "  \"entities\": 5,\n" ++
  "  \"violations\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/neg/data#s_filled\", " ++
    "\"rule\": \"mass-forbidden\", \"detail\": \"the negated test is satisfied\"},\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/neg/data#s_unknown\", " ++
    "\"rule\": \"mass-forbidden\", \"detail\": \"the negated test is satisfied\"}\n" ++
  "  ],\n" ++
  "  \"pending\": [\n" ++
  "    {\"context\": \"default\", \"entity\": \"http://example.org/neg/data#s_void\", " ++
    "\"void\": \"http://example.org/neg/data#v_mass\", " ++
    "\"property\": \"http://example.org/neg#mass\"}\n" ++
  "  ]\n" ++
  "}\n"

end Negation

namespace Nested

def nst (s : String) : IRI := ⟨"http://example.org/nested#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/nested/data#" ++ s⟩

inductive Class where
  | device | assembly | part | supplier
  deriving DecidableEq, Repr

inductive Property where
  | part | supplier | label
  deriving DecidableEq, Repr

def labelled : ValueTest Class Property := .property (.prop .label) (.minCount 1)

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/nested/shapes#"
  Class := Class
  Property := Property
  classes := [.device, .assembly, .part, .supplier]
  properties := [.part, .supplier, .label]
  classIri
    | .device => nst "Device"
    | .assembly => nst "Assembly"
    | .part => nst "Part"
    | .supplier => nst "Supplier"
  propertyIri
    | .part => nst "part"
    | .supplier => nst "supplier"
    | .label => nst "label"
  range
    | .part | .supplier => .anyEntity
    | .label => .string
  rules := [
    { name := "part-labelled", target := .classes [.device], path := .prop .part,
      test := .each labelled },
    { name := "supplier-labelled", target := .classes [.assembly], path := .prop .part,
      test := .each (.property (.prop .supplier) (.each labelled)) } ]

abbrev ontology : Ontology := .single "nested" schema [("d", "http://example.org/nested/data#")]

#guard ontology.problems == []

def records : Records ontology where
  base := [
    node (ex "p_labelled") [.part] [has .label "A"],
    node (ex "p_bare") [.part],
    node (ex "s_named") [.supplier] [has .label "S"],
    node (ex "s_bare") [.supplier],
    node (ex "p_supplied") [.part] [has .supplier (ex "s_named")],
    node (ex "p_badsupplier") [.part] [has .supplier (ex "s_bare")],
    node (ex "d1") [.device] [has .part (ex "p_labelled"), has .part (ex "p_bare")],
    node (ex "a14") [.assembly] [has .part (ex "p_supplied")],
    node (ex "a15") [.assembly] [has .part (ex "p_badsupplier")] ]

#guard violationRows records == [
  (ex "a15", "supplier-labelled",
    "value d:p_badsupplier fails (supplier has each value (label has at least 1 value))"),
  (ex "d1", "part-labelled", "value d:p_bare fails (label has at least 1 value)")]

abbrev grouped : Schema := { schema with
  rules := [
    { name := "part-single-label", target := .classes [.device], path := .prop .part,
      test := .each (ValueTest.node [(.prop .label, .minCount 1), (.prop .label, .maxCount 1)]) },
    { name := "part-unlabelled", target := .classes [.assembly], path := .prop .part,
      test := .each (.not labelled) } ] }

abbrev groupedOntology : Ontology :=
  .single "nested" grouped [("d", "http://example.org/nested/data#")]

#guard groupedOntology.problems == []

def groupedRecords : Records groupedOntology where
  base := [
    node (ex "p_labelled") [.part] [has .label "A"],
    node (ex "p_bare") [.part],
    node (ex "d2") [.device] [has .part (ex "p_bare")],
    node (ex "a2") [.assembly] [has .part (ex "p_labelled")] ]

#guard violationRows groupedRecords == [
  (ex "a2", "part-unlabelled", "value d:p_labelled fails not (label has at least 1 value)"),
  (ex "d2", "part-single-label",
    "value d:p_bare fails (label has at least 1 value) and (label has at most 1 value)")]

end Nested

end LeanoniaTest.Report
