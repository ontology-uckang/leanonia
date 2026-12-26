import Leanonia
import Plant
import Library
import Caffeine

namespace LeanoniaTest.Import
open Leanonia

#guard Lexical.literal "85.0" (Rdf.xsd "decimal") == .decimal 85.0
#guard Lexical.literal "abc" (Rdf.xsd "decimal") == .raw "abc" (Rdf.xsd "decimal")
#guard Lexical.literal "007" (Rdf.xsd "integer") == .integer 7
#guard Lexical.literal "TRUE" (Rdf.xsd "boolean") == .raw "TRUE" (Rdf.xsd "boolean")
#guard Lexical.literal "2026-02-30" (Rdf.xsd "date") == .raw "2026-02-30" (Rdf.xsd "date")
#guard Lexical.literal "2026-01-01Z" (Rdf.xsd "date") == .raw "2026-01-01Z" (Rdf.xsd "date")
#guard Lexical.literal "6.5E1" (Rdf.xsd "double") == .raw "6.5E1" (Rdf.xsd "double")
#guard Import.amountOf (.typed "6.5E1" (Rdf.xsd "double")) == some 65
#guard Import.amountOf (.typed "1.25E-3" (Rdf.xsd "double")) == some 0.00125
#guard Import.amountOf (.typed "1E999999999" (Rdf.xsd "double")) == none

#guard Lexical.literal "85.00" (Rdf.xsd "decimal") == .decimal ⟨8500, 2⟩
#guard Lexical.literal ".5" (Rdf.xsd "decimal") == .decimal ⟨5, 1⟩
#guard Lexical.literal "5." (Rdf.xsd "decimal") == .decimal ⟨5, 0⟩
#guard Lexical.literal "+3" (Rdf.xsd "integer") == .integer 3
#guard Lexical.literal "-0" (Rdf.xsd "integer") == .integer 0
#guard Lexical.literal "12026-01-01" (Rdf.xsd "date") == .date ⟨12026, 1, 1⟩
#guard Lexical.literal "02026-01-01" (Rdf.xsd "date") == .raw "02026-01-01" (Rdf.xsd "date")
#guard Lexical.literal "2026-02-29" (Rdf.xsd "date") == .raw "2026-02-29" (Rdf.xsd "date")
#guard Lexical.literal "2024-02-29" (Rdf.xsd "date") == .date ⟨2024, 2, 29⟩
#guard Import.amountOf (.typed "1E1000" (Rdf.xsd "double")) == some ⟨10 ^ 1000, 0⟩
#guard Import.amountOf (.typed "1E1001" (Rdf.xsd "double")) == none

def stmtLine {S : Schema} (subject : IRI) : Stmt S → String
  | .slot p s => s!"{subject} {S.propertyIri p} {repr (s.map id (S.range p).encode)}"
  | .raw p s => s!"{subject} {S.propertyIri p} {repr s}"

def entryLines {S : Schema} : Entry S → List String
  | .node subject types stmts =>
    types.map (s!"{subject} a {S.classIri ·}") ++ stmts.map (stmtLine subject)
  | .accepts v classes => classes.map (s!"{v} accepts {S.classIri ·}")

def recordLines {O : Ontology} (r : Records O) : List String :=
  let contexts := O.contexts.flatMap fun c =>
    let entries : List (Entry (O.schemaOf c)) := match c with
      | .base => r.base
      | .aspect a => r.aspects a
    entries.flatMap fun e => (entryLines e).map (O.contextName c ++ " " ++ ·)
  let events := r.events.map fun ev =>
    s!"event {ev.id} fills {repr ev.fills} begins {ev.begins} ends {ev.ends}"
  ((contexts ++ events ++
    r.statuses.map (fun (p : IRI × Status) => s!"status {p.1} {repr p.2}")).eraseDups).mergeSort

def issueLine {O : Ontology} : Import.Issue O → String
  | .unknown position iri => s!"unknown {position.name} {iri}"
  | .foreign position iri owner =>
    s!"foreign {position.name} {iri} declared in {O.contextName owner}"
  | .unknownGraph graph quads => s!"unknown graph {graph}, {quads} quads"
  | .malformed message => s!"malformed: {message}"

def diagnosticLines {O : Ontology} (i : Import.Imported O) : List String :=
  i.diagnostics.toList.map fun d =>
    s!"{(d.context.map O.contextName).getD "-"} {d.entity} {issueLine d.issue}"

def prefixes : String := "\n".intercalate [
  "@prefix plant: <http://example.org/plant#> .",
  "@prefix qlt: <http://example.org/plant/quality#> .",
  "@prefix sft: <http://example.org/plant/safety#> .",
  "@prefix unit: <http://qudt.org/vocab/unit/> .",
  "@prefix qudt: <http://qudt.org/schema/qudt/> .",
  "@prefix hrdf: <http://example.org/hrdf-core#> .",
  "@prefix ex: <http://example.org/plant/data#> .", ""]

def importTrig (files : List String) : Option (Import.Imported Plant.ontology) := do
  let parsed ← files.zipIdx.mapM fun (text, k) =>
    (Import.parse .trig (k + 1) "inline.trig" "http://example.org/doc"
      (prefixes ++ text).toUTF8).result.toOption
  return Import.records Plant.ontology
    { files := files.map fun _ => "inline.trig", quads := Import.dedup (parsed.foldl (· ++ ·) #[]) }

def imports (files : List String) (expected : Records Plant.ontology)
    (diagnostics : List String) : Bool :=
  match importTrig files with
  | some i =>
    recordLines i.records == recordLines expected && (diagnosticLines i).isPerm diagnostics
  | none => false

open Plant (ex plant degC)
open Leanonia.Rdf (hrdf)

def twoGraphs : String := "
  ex:a1 a plant:Anomaly ; plant:temperature [ qudt:numericValue 85.0 ; qudt:unit unit:DEG_C ] .
  GRAPH <http://example.org/plant/graph/quality> {
    ex:a1 a qlt:DefectCause ; qlt:affectedUnits 12 .
  }"

#guard imports [twoGraphs]
  { base := [node (ex "a1") [.anomaly] [has .temperature ⟨85.0, degC⟩]]
    aspects := fun
      | .quality => [node (ex "a1") [.defectCause] [has .affectedUnits 12]]
      | _ => [] }
  []
#guard (importTrig [twoGraphs]).map (·.contexts) == some [.base, .aspect .quality]

def unknownGraph : String := "
  ex:a1 a plant:Anomaly ; plant:onEquipment ex:v .
  GRAPH <http://example.org/plant/graph/finance> {
    ex:a1 plant:label \"cost centre 7\" .
    ex:v a hrdf:Void .
    ex:ev hrdf:fills ex:v ; hrdf:with ex:press_1 ; hrdf:status hrdf:Committed .
  }"

#guard imports [unknownGraph]
  { base := [node (ex "a1") [.anomaly] [has .onEquipment (ex "v")]] }
  [s!"- {ex "a1"} unknown graph http://example.org/plant/graph/finance, 5 quads"]
#guard (importTrig [unknownGraph]).map (·.contexts) == some [.base]

#guard imports [
    "ex:a1 a plant:Anomaly ; plant:onEquipment ex:v .",
    "ex:v a hrdf:Void ; hrdf:accepts plant:Equipment ."]
  { base := [node (ex "a1") [.anomaly] [void .onEquipment (ex "v")],
      accepts (ex "v") [.equipment]] }
  []

#guard imports ["
  ex:a1 a plant:Anomaly ;
    plant:onEquipment ex:u ;
    plant:vibration [ a hrdf:Unknown ] ;
    plant:temperature hrdf:Absent .
  ex:u a hrdf:Unknown ."]
  { base := [node (ex "a1") [.anomaly]
      [.slot .onEquipment (.unknown (some (ex "u"))), unknown .vibration, absent .temperature]] }
  []

#guard imports ["
  ex:a1 a plant:Anomaly ; plant:temperature
    [ a qudt:QuantityValue ; qudt:numericValue 85.0 ; qudt:unit unit:DEG_C ] .
  ex:a2 a plant:Anomaly ; plant:temperature
    [ qudt:numericValue \"eighty\" ; qudt:unit unit:DEG_C ] .
  ex:a3 a plant:Anomaly ; plant:temperature
    [ qudt:numericValue 85.0 ; qudt:unit unit:DEG_C, unit:DEG_F ] .
  ex:a4 a plant:Anomaly ; plant:temperature [ qudt:numericValue 85.0 ] ."]
  { base := [
      node (ex "a1") [.anomaly] [has .temperature ⟨85.0, degC⟩],
      node (ex "a2") [.anomaly]
        [.raw .temperature (.filled (.lit (.rawQuantity (.string "eighty") (some degC))))],
      node (ex "a3") [.anomaly]
        [.raw .temperature (.filled (.lit (.rawQuantity (.decimal 85.0) none)))],
      node (ex "a4") [.anomaly]
        [.raw .temperature (.filled (.lit (.rawQuantity (.decimal 85.0) none)))]] }
  []

#guard imports ["
  ex:v a hrdf:Void ; hrdf:accepts plant:Equipment .
  ex:press_1 a plant:Equipment ; hrdf:accepts plant:Equipment ."]
  { base := [accepts (ex "v") [.equipment], node (ex "press_1") [.equipment]] }
  [s!"default {ex "press_1"} unknown predicate {hrdf "accepts"}"]

def noEntities : String := "
  plant:temperature a hrdf:Slot .
  plant:Anomaly hrdf:slot plant:temperature .
  ex:a1 plant:operator \"Kim\" .
  ex:a2 a \"Anomaly\" ."

#guard imports [noEntities] {} [
  s!"default {plant "temperature"} unknown type {hrdf "Slot"}",
  s!"default {plant "Anomaly"} unknown predicate {hrdf "slot"}",
  s!"default {ex "a1"} unknown predicate {plant "operator"}",
  s!"default {ex "a2"} malformed: rdf:type needs a class IRI"]
#guard (importTrig [noEntities]).map (·.records.base.isEmpty) == some true

#guard imports ["
  GRAPH <http://example.org/plant/graph/safety> {
    ex:a1 a sft:Hazard, qlt:DefectCause ;
      sft:severity \"high\" ; qlt:defectType \"warping\" ; plant:label \"Press 1\" .
  }"]
  { aspects := fun
      | .safety => [node (ex "a1") [.hazard] [has .severity "high"]]
      | _ => [] }
  [s!"safety {ex "a1"} foreign type {Plant.Quality.qlt "DefectCause"} declared in quality",
   s!"safety {ex "a1"} foreign predicate {Plant.Quality.qlt "defectType"} declared in quality",
   s!"safety {ex "a1"} foreign predicate {plant "label"} declared in default"]

def fillsMessage (fills withs : Nat) : String :=
  s!"an event fills one slot with one value; found {fills} hrdf:fills and {withs} hrdf:with"

#guard imports ["
  ex:ev_1 a hrdf:Event ; hrdf:fills ex:v ; hrdf:with ex:press_1 ;
    hrdf:begins ex:a1 ; hrdf:ends ex:a0 ; hrdf:status hrdf:Committed .
  ex:ev_2 hrdf:fills ex:v, ex:w ; hrdf:with ex:press_1 ; hrdf:status hrdf:Aborted .
  ex:ev_3 hrdf:fills ex:v ; hrdf:with ex:press_1, ex:press_2 .
  ex:ev_4 hrdf:fills \"v\" ; hrdf:with ex:press_1 .
  ex:ev_5 hrdf:begins \"a1\" ; hrdf:ends \"a0\" ; hrdf:status hrdf:Pending .
  ex:ev_6 hrdf:fills ex:t ; hrdf:with [ qudt:numericValue 85.0 ; qudt:unit unit:DEG_C ] ."]
  { events := [
      { id := ex "ev_1", fills := [(ex "v", .node (ex "press_1"))], begins := [ex "a1"],
        ends := [ex "a0"] },
      { id := ex "ev_2" }, { id := ex "ev_3" }, { id := ex "ev_4" }, { id := ex "ev_5" },
      { id := ex "ev_6", fills := [(ex "t", .lit (.quantity ⟨85.0, degC⟩))] }]
    statuses := [(ex "ev_1", .committed), (ex "ev_2", .aborted)] }
  [s!"- {ex "ev_2"} malformed: {fillsMessage 2 1}",
   s!"- {ex "ev_3"} malformed: {fillsMessage 1 2}",
   s!"- {ex "ev_4"} malformed: hrdf:fills needs a node, not a literal",
   s!"- {ex "ev_5"} malformed: hrdf:begins needs a node, not a literal",
   s!"- {ex "ev_5"} malformed: hrdf:ends needs a node, not a literal",
   s!"- {ex "ev_5"} malformed: hrdf:status must be hrdf:Committed or hrdf:Aborted"]

def importsExample {O : Ontology} (sources : List Import.Source) (expected : Records O)
    (issues : List String) : IO Unit := do
  let files := ", ".intercalate (sources.map (·.path))
  let read ← Import.read sources
  unless read.warnings.isEmpty do
    throw <| .userError
      ("\n".intercalate (s!"{files} gave warnings:" :: read.warnings.toList.map (·.show)))
  let input ← match read.result with
    | .ok input => pure input
    | .error errors => throw <| .userError ("\n".intercalate (errors.map (·.show)))
  let imported := Import.records O input
  let got := recordLines imported.records
  let want := recordLines expected
  let differences := (want.filter (!got.contains ·)).map ("only in Lean:   " ++ ·) ++
    (got.filter (!want.contains ·)).map ("only imported: " ++ ·)
  unless differences.isEmpty do
    throw <| .userError
      ("\n".intercalate (s!"the records of {files} differ from the Lean records:" :: differences))
  let found := (imported.diagnostics.toList.map (issueLine ·.issue)).eraseDups
  unless found.isPerm issues do
    throw <| .userError s!"{files}: diagnostics {found}, expected {issues}"

#eval importsExample [{ path := "examples/plant/line3.trig" }] Plant.records []
#eval importsExample [{ path := "examples/plant/line3.jsonld" }] Plant.records []
#eval importsExample [
    { path := "examples/plant/equipment.csv" }, { path := "examples/plant/anomalies.csv" },
    { path := "examples/plant/failures.csv"
      context := some ⟨"http://example.org/plant/graph/maintenance"⟩ },
    { path := "examples/plant/defects.csv"
      context := some ⟨"http://example.org/plant/graph/quality"⟩ },
    { path := "examples/plant/hazards.csv"
      context := some ⟨"http://example.org/plant/graph/safety"⟩ }]
  Plant.records []
#eval importsExample [{ path := "examples/library/library.ttl" }] Library.records []
#eval importsExample [{ path := "examples/library/library.jsonld" }] Library.records []

def caffeineIssues : List String :=
  (["sourceLocation", "dilutionFactor", "innerDiameter_mm", "length_mm", "partNumber",
      "particleSize_um", "stationaryPhase", "numberOfInjections"].map Caffeine.cfo ++
    [Caffeine.rdfs "comment"]).map (s!"unknown predicate {·}")

#eval importsExample [{ path := "examples/caffeine/caffeine.ttl" }]
  Caffeine.records caffeineIssues
#eval importsExample [{ path := "examples/caffeine/caffeine.jsonld" }]
  Caffeine.records caffeineIssues
#eval importsExample [{ path := "examples/caffeine/caffeine-invalid.ttl" }]
  Caffeine.invalidRecords []

def expectRead (sources : List Import.Source) (expected : List String) : IO Unit := do
  let got ← match (← Import.read sources).result with
    | .ok input => pure [s!"{input.files} {input.quads.size} quads"]
    | .error errors => pure (errors.map (·.show))
  unless got == expected do
    throw <| .userError s!"read gave {got}, expected {expected}"

def members : String := "LeanoniaTest/data/members.ttl"

#eval expectRead [{ path := members }, { path := members }]
  [s!"[{members}, {members}] 2 quads"]
#eval expectRead [
    { path := "LeanoniaTest/data/notes.txt" },
    { path := "examples/plant/line3.trig"
      context := some ⟨"http://example.org/plant/graph/safety"⟩ },
    { path := members }]
  ["LeanoniaTest/data/notes.txt: unknown format " ++
     "(use .nt, .nq, .ttl, .trig, .jsonld, .json, .csv)",
   "examples/plant/line3.trig: --context applies to CSV files; " ++
     "name the graph inside a TriG, N-Quads or JSON-LD file"]

def orders : String := "LeanoniaTest/data/csvw/orders.csv"
def acquisition : IRI := ⟨"http://example.org/library/graph/acquisition"⟩

#eval expectRead [{ path := orders, context := some acquisition }] [s!"[{orders}] 7 quads"]
#eval expectRead [{ path := orders, context := some acquisition },
    { path := members, context := some acquisition }]
  [s!"{members}: --context applies to CSV files; " ++
    "name the graph inside a TriG, N-Quads or JSON-LD file"]
#eval expectRead [{ path := "LeanoniaTest/data/csvw/lonely.csv" }]
  ["LeanoniaTest/data/csvw/lonely.csv: no CSVW metadata describes this file (looked for " ++
    "LeanoniaTest/data/csvw/lonely.csv-metadata.json and LeanoniaTest/data/csvw/csv-metadata.json)"]

def expectQuads (path : String) (expected : List String) : IO Unit := do
  let got ← match (← Import.read [{ path }]).result with
    | .ok input => pure (input.quads.toList.map Rdf.Quad.nquads)
    | .error errors => pure (errors.map (·.show))
  unless got == expected do
    throw <| .userError s!"{path} gave {got}, expected {expected}"

def starts (lexical : String) : String :=
  s!"<http://example.org/meeting> <http://example.org/starts> \"{lexical}\"^^" ++
    "<http://www.w3.org/2001/XMLSchema#dateTime> ."

#eval expectQuads "LeanoniaTest/data/datetimes.ttl"
  [starts "2024-01-01T00:00:00Z", starts "2024-01-01T09:00:00"]

def quadIn (graph : Option Rdf.Node) : Rdf.Quad :=
  { subject := .iri ⟨"http://x/s"⟩, predicate := ⟨"http://x/p"⟩
    object := .node (.iri ⟨"http://x/o"⟩), graph }

#guard Import.intoContext (some ⟨"http://x/g"⟩) #[quadIn none, quadIn none] ==
  #[quadIn (some (.iri ⟨"http://x/g"⟩)), quadIn (some (.iri ⟨"http://x/g"⟩))]
#guard Import.intoContext none #[quadIn none] == #[quadIn none]

end LeanoniaTest.Import
