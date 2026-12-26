import Std.Data.HashSet
import Leanonia.Records
import Leanonia.Lexical
import Leanonia.Turtle
import Leanonia.JsonLd
import Leanonia.Csvw

namespace Leanonia.Import
open Rdf

inductive RdfSyntax where
  | nTriples | nQuads | turtle | trig
  deriving DecidableEq, Repr

inductive Format where
  | nTriples | nQuads | turtle | trig | jsonLd | csvw
  deriving DecidableEq, Repr

def Format.extensions : List (String × Format) :=
  [(".nt", .nTriples), (".nq", .nQuads), (".ttl", .turtle), (".trig", .trig),
   (".jsonld", .jsonLd), (".json", .jsonLd), (".csv", .csvw)]

def Format.ofPath (path : String) : Option Format :=
  let p := path.toLower
  (Format.extensions.find? fun (ext, _) => p.endsWith ext).map (·.2)

def parse (format : RdfSyntax) (file : Nat) (path base : String) (src : ByteArray) :
    Warned (Except SyntaxError (Array Quad)) :=
  match format with
  | .nTriples => runReader ntDocument false file path base src
  | .nQuads => runReader ntDocument true file path base src
  | .turtle => runReader turtleDocument false file path base src
  | .trig => runReader turtleDocument true file path base src

structure Input where
  files : List String
  quads : Array Quad

inductive ReadError where
  | unreadable (path message : String)
  | unknownFormat (path : String)
  | syntax (e : SyntaxError)
  | noMetadata (path : String) (tried others : List String)
  | contextOutsideCsv (path : String)

def ReadError.show : ReadError → String
  | .unreadable path message => s!"{path}: cannot read the file: {message}"
  | .unknownFormat path =>
    s!"{path}: unknown format (use {", ".intercalate (Format.extensions.map (·.1))})"
  | .syntax e => e.show
  | .noMetadata path tried others =>
    let note := match others with
      | [] => ""
      | [o] => s!"; {o} describes other files"
      | os => s!"; {" and ".intercalate os} describe other files"
    s!"{path}: no CSVW metadata describes this file (looked for {" and ".intercalate tried}{note})"
  | .contextOutsideCsv path =>
    s!"{path}: --context applies to CSV files; " ++
      "name the graph inside a TriG, N-Quads or JSON-LD file"

structure Source where
  path : String
  context : Option IRI := none

def dedup (quads : Array Quad) : Array Quad := Id.run do
  let mut seen : Std.HashSet Quad := Std.HashSet.emptyWithCapacity quads.size
  let mut out : Array Quad := Array.mkEmpty quads.size
  for q in quads do
    if !seen.contains q then
      seen := seen.insert q
      out := out.push q
  return out

def fileIriOf (absolute : String) : String :=
  let slashed := removeDots (absolute.map fun c => if c == '\\' then '/' else c)
  let escaped := slashed.foldl (fun acc c =>
    if c.toNat ≤ 0x20 || "<>\"{}|^`%#?".contains c then
      acc ++ "%" ++ ((Util.hex4 c.toNat).drop 2).toString.toUpper
    else acc.push c) ""
  (if escaped.startsWith "/" then "file://" else "file:///") ++ escaped

def fileIri (path : System.FilePath) : IO String := do
  let cwd ← IO.currentDir
  let full := if path.isAbsolute then path else cwd / path
  return fileIriOf full.toString

def metadataPaths (path : String) : List String :=
  let dir := match (System.FilePath.mk path).parent with
    | some d =>
      if d.toString.endsWith System.FilePath.pathSeparators.contains then d.toString
      else d.toString ++ "/"
    | none => ""
  [path ++ "-metadata.json", dir ++ "csv-metadata.json"]

def readBytes (path : String) : IO (Except ReadError ByteArray) := do
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes => return .ok bytes
  | .error e => return .error (.unreadable path (toString e))

def readFile (format : Format) (file : Nat) (path : String) :
    IO (Warned (Except ReadError (Array Quad))) := do
  let bytes ← match ← readBytes path with
    | .ok bytes => pure bytes
    | .error e => return { result := .error e }
  let base ← fileIri path
  let parsed (rdfSyntax : RdfSyntax) :=
    (parse rdfSyntax file path base bytes).map (·.mapError .syntax)
  match format with
  | .nTriples => return parsed .nTriples
  | .nQuads => return parsed .nQuads
  | .turtle => return parsed .turtle
  | .trig => return parsed .trig
  | .jsonLd =>
    match Json.parse path bytes with
    | .error e => return { result := .error (.syntax e) }
    | .ok doc =>
      match ← JsonLd.loadContexts path base bytes doc {} with
      | .error e => return { result := .error (.syntax e) }
      | .ok files => return (JsonLd.quads file path base bytes doc files).map (·.mapError .syntax)
  | .csvw =>
    let tried := metadataPaths path
    let mut others : List String := []
    for candidate in tried do
      unless ← System.FilePath.pathExists candidate do continue
      let metadata ← match ← readBytes candidate with
        | .ok bytes => pure bytes
        | .error e => return { result := .error e }
      let described := Csvw.tableFor base candidate (← fileIri candidate) metadata
      match described.result with
      | .error e => return { warnings := described.warnings, result := .error (.syntax e) }
      | .ok (some table) =>
        let csv := Csvw.quads file path base bytes table
        return { warnings := described.warnings ++ csv.warnings
                 result := csv.result.mapError .syntax }
      | .ok none => others := others ++ [candidate]
    return { result := .error (.noMetadata path tried others) }

def intoContext (context : Option IRI) (quads : Array Quad) : Array Quad :=
  match context with
  | some g => quads.map ({ · with graph := some (.iri g) })
  | none => quads

def normalized : Term → Term
  | .typed lexical datatype => match Lexical.literal lexical datatype with
    | .dateTime t => .typed t.lexical (xsd "dateTime")
    | _ => .typed lexical datatype
  | t => t

def read (sources : List Source) : IO (Warned (Except (List ReadError) Input)) := do
  let mut all : Array Quad := #[]
  let mut errors : Array ReadError := #[]
  let mut warnings : Array Warning := #[]
  for (source, k) in sources.zipIdx do
    let some format := Format.ofPath source.path
      | errors := errors.push (.unknownFormat source.path)
    if source.context.isSome && format != .csvw then
      errors := errors.push (.contextOutsideCsv source.path)
    else
      let found ← readFile format (k + 1) source.path
      warnings := found.warnings.foldl addWarning warnings
      match found.result with
      | .ok quads => all := all ++ intoContext source.context quads
      | .error e => errors := errors.push e
  let result := if errors.isEmpty then
      .ok { files := sources.map (·.path),
            quads := dedup (all.map fun q => { q with object := normalized q.object }) }
    else .error errors.toList
  return { warnings := byPosition warnings, result }

def valueOf : Term → Value IRI
  | .node n => .node n.toIri
  | .typed lexical datatype => .lit (Lexical.literal lexical datatype)
  | .lang lexical tag => .lit (.langString lexical tag)

def amountOf : Term → Option Decimal
  | .typed s dt =>
    if dt == xsd "integer" then (Lexical.parseInteger s).map fun i => ⟨i, 0⟩
    else if dt == xsd "decimal" then Lexical.parseDecimal s
    else if dt == xsd "double" then Lexical.parseDouble s
    else none
  | _ => none

def nodeOf? : Term → Option Node
  | .node n => some n
  | _ => none

structure Index where
  voids : Std.HashSet Node := {}
  unknowns : Std.HashSet Node := {}
  amounts : Std.HashMap Node (Array Term) := {}
  units : Std.HashMap Node (Array Term) := {}
  objects : Std.HashSet Node := {}

def Index.build (quads : Array Quad) : Index :=
  quads.foldl (fun ix q =>
    let ix := match q.object with
      | .node n => { ix with objects := ix.objects.insert n }
      | _ => ix
    if q.predicate == rdf "type" && q.object == .node (.iri (hrdf "Void")) then
      { ix with voids := ix.voids.insert q.subject }
    else if q.predicate == rdf "type" && q.object == .node (.iri (hrdf "Unknown")) then
      { ix with unknowns := ix.unknowns.insert q.subject }
    else if q.predicate == qudt "numericValue" then
      { ix with amounts := ix.amounts.alter q.subject fun ts => some ((ts.getD #[]).push q.object) }
    else if q.predicate == qudt "unit" then
      { ix with units := ix.units.alter q.subject fun ts => some ((ts.getD #[]).push q.object) }
    else ix) {}

def Index.isValueNode (ix : Index) (n : Node) : Bool :=
  ix.objects.contains n && (ix.amounts.contains n || ix.units.contains n)

def Index.quantity? (ix : Index) (n : Node) : Option Literal :=
  let amounts := ix.amounts.getD n #[]
  let units := ix.units.getD n #[]
  if amounts.isEmpty && units.isEmpty then none
  else
    let unit := match units.toList with
      | [.node u] => some u.toIri
      | _ => none
    let shown := match amounts.toList with
      | t :: _ => match valueOf t with
        | .lit l => l
        | .node i => .raw i.val (qudt "numericValue")
      | [] => .raw "" (qudt "numericValue")
    match amounts.toList.map amountOf, unit with
    | [some d], some u => some (.quantity ⟨d, u⟩)
    | _, _ => some (.rawQuantity shown unit)

def Index.cell (ix : Index) : Term → Slot IRI (Value IRI)
  | .node n =>
    if n == .iri (hrdf "Absent") then .absent
    else if ix.voids.contains n then .void n.toIri
    else if ix.unknowns.contains n then
      .unknown (match n with
        | .iri i => some i
        | .blank _ => none)
    else match ix.quantity? n with
      | some l => .filled (.lit l)
      | none => .filled (.node n.toIri)
  | t => .filled (valueOf t)

inductive Position where
  | type | predicate
  deriving DecidableEq, Hashable, Repr

def Position.name : Position → String
  | .type => "type"
  | .predicate => "predicate"

inductive Issue (O : Ontology) where
  | unknown (position : Position) (iri : IRI)
  | foreign (position : Position) (iri : IRI) (owner : Context O.Aspect)
  | unknownGraph (graph : IRI) (quads : Nat)
  | malformed (message : String)

structure Diagnostic (O : Ontology) where
  context : Option (Context O.Aspect)
  entity : IRI
  issue : Issue O

structure Entity (S : Schema) where
  subject : IRI
  types : Array S.Class := #[]
  stmts : Array (Stmt S) := #[]

def markerTypes : List IRI := [hrdf "Void", hrdf "Unknown", hrdf "Event"]
def eventPredicates : List IRI :=
  [hrdf "fills", hrdf "with", hrdf "begins", hrdf "ends", hrdf "status"]

def owners (O : Ontology) : Std.HashMap IRI (Context O.Aspect) :=
  O.contexts.foldl (fun m c =>
    let S := O.schemaOf c
    let m := S.classes.foldl (fun m k => m.insert (S.classIri k) c) m
    S.properties.foldl (fun m p => m.insert (S.propertyIri p) c) m) {}

def convert (O : Ontology) (ix : Index) (owner : Std.HashMap IRI (Context O.Aspect))
    (c : Context O.Aspect) (quads : Array Quad) :
    List (Entry (O.schemaOf c)) × Array (Diagnostic O) := Id.run do
  let S := O.schemaOf c
  let classOf : Std.HashMap IRI S.Class := S.classes.foldl (fun m k => m.insert (S.classIri k) k) {}
  let propertyOf : Std.HashMap IRI S.Property :=
    S.properties.foldl (fun m p => m.insert (S.propertyIri p) p) {}

  let mut rows : Array (Entity S) := #[]
  let mut index : Std.HashMap Node Nat := {}
  let mut accepts : Array (Entry S) := #[]
  let mut diagnostics : Array (Diagnostic O) := #[]
  for q in quads do
    let entity := q.subject.toIri
    let vocabulary (position : Position) (i : IRI) : Diagnostic O :=
      { context := some c, entity
        issue := match owner.get? i with
          | some o => .foreign position i o
          | none => .unknown position i }
    let malformed (message : String) : Diagnostic O :=
      { context := some c, entity, issue := .malformed message }
    let mut change : Option (Entity S → Entity S) := none
    if q.predicate == rdf "type" then
      match q.object with
      | .node (.iri i) =>
        if markerTypes.contains i || (i == qudt "QuantityValue" && ix.isValueNode q.subject) then
          continue
        match classOf.get? i with
        | some k => change := some fun e => { e with types := e.types.push k }
        | none => diagnostics := diagnostics.push (vocabulary .type i)
      | _ => diagnostics := diagnostics.push (malformed "rdf:type needs a class IRI")
    else if q.predicate == hrdf "accepts" && ix.voids.contains q.subject then
      match q.object with
      | .node (.iri i) =>
        match classOf.get? i with
        | some k => accepts := accepts.push (.accepts entity [k])
        | none => diagnostics := diagnostics.push (vocabulary .type i)
      | _ => diagnostics := diagnostics.push (malformed "hrdf:accepts needs a class IRI")
    else if eventPredicates.contains q.predicate then continue
    else if (q.predicate == qudt "numericValue" || q.predicate == qudt "unit") &&
        ix.isValueNode q.subject then continue
    else
      match propertyOf.get? q.predicate with
      | some p =>
        change := some fun e => { e with stmts := e.stmts.push (.raw p (ix.cell q.object)) }
      | none => diagnostics := diagnostics.push (vocabulary .predicate q.predicate)
    if let some f := change then
      let k := index.getD q.subject rows.size
      if k == rows.size then
        rows := rows.push { subject := entity }
        index := index.insert q.subject k
      rows := rows.modify k f
  let nodes := rows.toList.map fun e => Entry.node e.subject e.types.toList e.stmts.toList
  return (nodes ++ accepts.toList, diagnostics)

structure EventParts where
  fills : Array Term := #[]
  withs : Array Term := #[]
  begins : Array Term := #[]
  ends : Array Term := #[]
  statuses : Array Term := #[]

def events (O : Ontology) (ix : Index) (quads : Array Quad) :
    List (Event IRI) × List (IRI × Status) × Array (Diagnostic O) := Id.run do
  let mut parts : Std.HashMap Node EventParts := {}
  let mut order : Array Node := #[]
  for q in quads do
    let isEvent := q.predicate == rdf "type" && q.object == .node (.iri (hrdf "Event"))
    if !(isEvent || eventPredicates.contains q.predicate) then continue
    if !parts.contains q.subject then order := order.push q.subject
    let p := parts.getD q.subject {}
    let p :=
      if q.predicate == hrdf "fills" then { p with fills := p.fills.push q.object }
      else if q.predicate == hrdf "with" then { p with withs := p.withs.push q.object }
      else if q.predicate == hrdf "begins" then { p with begins := p.begins.push q.object }
      else if q.predicate == hrdf "ends" then { p with ends := p.ends.push q.object }
      else if q.predicate == hrdf "status" then { p with statuses := p.statuses.push q.object }
      else p
    parts := parts.insert q.subject p
  let mut evs : Array (Event IRI) := #[]
  let mut statuses : Array (IRI × Status) := #[]
  let mut diagnostics : Array (Diagnostic O) := #[]
  for n in order do
    let p := parts.getD n {}
    let id := n.toIri
    let bad (message : String) : Diagnostic O :=
      { context := none, entity := id, issue := .malformed message }
    let fills ← match p.fills.toList, p.withs.toList with
      | [], [] => pure []
      | [.node v], [x] => pure [(v.toIri, match ix.cell x with
          | .filled value => value
          | _ => valueOf x)]
      | [_], [_] =>
        diagnostics := diagnostics.push (bad "hrdf:fills needs a node, not a literal")
        pure []
      | fs, ws =>
        diagnostics := diagnostics.push (bad (s!"an event fills one slot with one value; " ++
          s!"found {fs.length} hrdf:fills and {ws.length} hrdf:with"))
        pure []
    for (name, ts) in [("hrdf:begins", p.begins), ("hrdf:ends", p.ends)] do
      if ts.any fun t => (nodeOf? t).isNone then
        diagnostics := diagnostics.push (bad s!"{name} needs a node, not a literal")
    let iris (ts : Array Term) : List IRI := ts.toList.filterMap fun t => (nodeOf? t).map Node.toIri
    evs := evs.push { id, fills, begins := iris p.begins, ends := iris p.ends }
    for s in p.statuses do
      if s == .node (.iri (hrdf "Committed")) then statuses := statuses.push (id, .committed)
      else if s == .node (.iri (hrdf "Aborted")) then statuses := statuses.push (id, .aborted)
      else
        diagnostics := diagnostics.push (bad "hrdf:status must be hrdf:Committed or hrdf:Aborted")
  return (evs.toList, statuses.toList, diagnostics)

structure Imported (O : Ontology) where
  records : Records O
  diagnostics : Array (Diagnostic O)
  quads : Nat
  contexts : List (Context O.Aspect)

def lookupAspect {O : Ontology} :
    List ((a : O.Aspect) × List (Entry (O.schema a))) → (a : O.Aspect) → List (Entry (O.schema a))
  | [], _ => []
  | ⟨b, es⟩ :: rest, a => if h : b = a then h ▸ es else lookupAspect rest a

def records (O : Ontology) (input : Input) : Imported O := Id.run do
  let owner := owners O
  let rank : Std.HashMap IRI Nat :=
    O.aspects.zipIdx.foldl (fun m (a, k) => m.insert (O.graphIri a) (k + 1)) {}
  let mut parts : Array (Array Quad) := Array.replicate (O.aspects.length + 1) #[]
  let mut known : Array Quad := #[]
  let mut graphs : Array (IRI × IRI) := #[]
  let mut graphQuads : Std.HashMap IRI Nat := {}
  for q in input.quads do
    let k? := match q.graph with
      | none => some 0
      | some g => rank.get? g.toIri
    match k?, q.graph with
    | some k, _ =>
      parts := parts.modify k (·.push q)
      known := known.push q
    | none, g =>
      let g := (g.map Node.toIri).getD default
      let n := graphQuads.getD g 0
      if n == 0 then graphs := graphs.push (g, q.subject.toIri)
      graphQuads := graphQuads.insert g (n + 1)
  let ix := Index.build known
  let (base, baseDiagnostics) := convert O ix owner .base parts[0]!
  let aspectParts : List (((a : O.Aspect) × List (Entry (O.schema a))) × Array (Diagnostic O)) :=
    O.aspects.zipIdx.map fun (a, k) =>
      let (entries, ds) := convert O ix owner (.aspect a) parts[k + 1]!
      (⟨a, entries⟩, ds)
  let (evs, statuses, eventDiagnostics) := events O ix known
  let graphDiagnostics : Array (Diagnostic O) := graphs.map fun (g, first) =>
    { context := none, entity := first, issue := .unknownGraph g (graphQuads.getD g 0) }
  return {
    records := { base, aspects := lookupAspect (aspectParts.map (·.1)), events := evs, statuses }
    diagnostics := baseDiagnostics ++ (aspectParts.map (·.2)).foldl (· ++ ·) #[] ++
      eventDiagnostics ++ graphDiagnostics
    quads := input.quads.size
    contexts := O.contexts.zipIdx.filterMap fun (c, k) =>
      if parts[k]!.isEmpty then none else some c }

end Leanonia.Import
