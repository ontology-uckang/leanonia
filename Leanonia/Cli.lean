import Leanonia.Action
import Leanonia.Query
import Leanonia.Report
import Leanonia.Import
import Leanonia.Shacl

namespace Leanonia

structure App (O : Ontology) where
  data : Records O := {}
  actions : List (Action O) := []
  queries : List (Query O) := []

def usage : String :=
  "usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] " ++
    "[--strict-vocabulary] | <exe> classify [<file> [--context <graph IRI>]]... [--json] | " ++
    "<exe> query [<query name or number> [<file> [--context <graph IRI>]]...] | " ++
    "<exe> quads (<file> [--context <graph IRI>])... | " ++
    "<exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...] | " ++
    "<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], " ++
    "where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>"

structure CheckArgs where
  sources : List Import.Source := []
  json : Bool := false
  strictVocabulary : Bool := false

def CheckArgs.parse : List String → Except String CheckArgs
  | [] => pure {}
  | "--json" :: rest => do
    let a ← CheckArgs.parse rest
    if a.json then throw "--json is given twice"
    return { a with json := true }
  | "--strict-vocabulary" :: rest => do
    let a ← CheckArgs.parse rest
    if a.strictVocabulary then throw "--strict-vocabulary is given twice"
    return { a with strictVocabulary := true }
  | "--context" :: _ =>
    throw "--context names the graph of the file before it, and no file comes before it"
  | [path, "--context"] => do
    if path.startsWith "--" then throw s!"unknown option {path}"
    throw s!"--context after {path} needs a graph IRI"
  | path :: "--context" :: graph :: rest => do
    if path.startsWith "--" then throw s!"unknown option {path}"
    if !Rdf.hasScheme graph then throw s!"--context needs an absolute graph IRI, not \"{graph}\""
    if rest.head? == some "--context" then throw s!"{path} has two --context options"
    let a ← CheckArgs.parse rest
    return { a with sources := { path, context := some ⟨graph⟩ } :: a.sources }
  | path :: rest => do
    if path.startsWith "--" then throw s!"unknown option {path}"
    let a ← CheckArgs.parse rest
    return { a with sources := { path } :: a.sources }

def runCheck {O : Ontology} (app : App O) (json : Bool) : IO UInt32 := do
  let d := app.data.build
  let report := Report.of d (check d)
  IO.print (if json then report.json else report.table)
  return report.exitCode

def unknownContexts (O : Ontology) (sources : List Import.Source) : List String :=
  let known := O.aspects.map O.graphIri
  let choices :=
    if known.isEmpty then s!"{O.name} has only the default context"
    else "use one of: " ++ ", ".intercalate (known.map (·.val))
  (sources.filterMap (·.context)).filter (!known.contains ·) |>.map fun g =>
    s!"--context {g.val} names no context of {O.name}; {choices}"

def readInput (sources : List Import.Source) : IO (Option Import.Input) := do
  let read ← Import.read sources
  for w in read.warnings do IO.eprintln w.show
  match read.result with
  | .ok input => return some input
  | .error errors =>
    for e in errors do IO.eprintln e.show
    return none

def checkFiles (O : Ontology) (a : CheckArgs) : IO UInt32 := do
  let some input ← readInput a.sources | return 2
  let imported := Import.records O input
  let d := imported.records.build
  let report := (Report.of d (check d)).addImport imported a.strictVocabulary
  IO.print (if a.json then report.json else report.table)
  return report.exitCode

def classifyCommand {O : Ontology} (app : App O) (a : CheckArgs) : IO UInt32 := do
  let print (d : Dataset O) (read : Option ReadLine) : IO UInt32 := do
    let report := { ClassifyReport.of d (classify d) with read }
    IO.print (if a.json then report.json else report.table)
    return 0
  if a.sources.isEmpty then return ← print app.data.build none
  let some input ← readInput a.sources | return 2
  let imported := Import.records O input
  print imported.records.build (some (ReadLine.of imported))

def printQuads (sources : List Import.Source) : IO UInt32 := do
  let some input ← readInput sources | return 2
  let out ← IO.getStdout
  for q in input.quads do out.putStrLn q.nquads
  return 0

structure StepSpec where
  name : String
  args : List (String × String) := []

def isArgument (token : String) : Bool :=
  match token.splitOn "=" with
  | name :: _ :: _ => !name.isEmpty && name.all fun ch => ch.isAlphanum || ch == '_' || ch == '-'
  | _ => false

def splitArgument (token : String) : String × String :=
  match token.splitOn "=" with
  | name :: rest => (name, "=".intercalate rest)
  | [] => (token, "")

def parseStep : List String → Except String (StepSpec × List String)
  | ["commit"] | ["abort"] => throw "commit and abort need an event IRI"
  | "commit" :: event :: rest => pure ({ name := "commit", args := [("event", event)] }, rest)
  | "abort" :: event :: rest => pure ({ name := "abort", args := [("event", event)] }, rest)
  | name :: rest =>
    if name.startsWith "--" || isArgument name then
      throw s!"run needs an action name, commit or abort before {name}"
    else pure ({ name, args := (rest.takeWhile isArgument).map splitArgument },
      rest.dropWhile isArgument)
  | [] => throw "run needs an action name, commit or abort"

def splitThen (tokens : List String) : List (List String) :=
  (tokens.foldl (fun (groups, current) t =>
      if t == "--then" then (groups ++ [current], []) else (groups, current ++ [t]))
    (([] : List (List String)), ([] : List String))) |> fun (groups, last) => groups ++ [last]

def parseRun (tokens : List String) : Except String (List StepSpec × CheckArgs) := do
  let groups := splitThen tokens
  let mut steps : Array StepSpec := #[]
  let mut rest : List String := []
  for g in groups do
    unless rest.isEmpty do
      throw s!"unexpected {rest.head!}; files and options come after the last step"
    let (step, more) ← parseStep g
    steps := steps.push step
    rest := more
  if let some t := rest.find? isArgument then
    throw s!"argument {t} comes after the files; give arguments right after the action name"
  let a ← CheckArgs.parse rest
  if a.strictVocabulary then throw "--strict-vocabulary belongs to check"
  return (steps.toList, a)

def expandIri (prefixes : List (String × String)) (text : String) : Option IRI :=
  match text.splitOn ":" with
  | pre :: rest@(_ :: _) =>
    match prefixes.lookup pre with
    | some ns => some ⟨ns ++ ":".intercalate rest⟩
    | none => if Rdf.hasScheme text then some ⟨text⟩ else none
  | _ => none

def parseLiteral (text : String) : Datatype → Option Literal
  | .string => some (.string text)
  | .langString =>
    let parts := text.splitOn "@"
    let tag := parts.getLastD ""
    if parts.length ≥ 2 && Csvw.isLanguageTag tag then
      some (.langString ("@".intercalate parts.dropLast) tag)
    else none
  | .boolean => (Lexical.parseBoolean text).map .boolean
  | .integer => (Lexical.parseInteger text).map .integer
  | .decimal => (Lexical.parseDecimal text).map .decimal
  | .date => (Lexical.parseDate text).map .date
  | .dateTime => (DateTime.parse text).map .dateTime
  | .dateTimeStamp => ((DateTime.parse text).filter (·.zoned)).map .dateTime

def parseValue (prefixes : List (String × String)) {C : Type} (name : String) (range : Range C)
    (text : String) : Except String (Value IRI) :=
  let bad (kind : String) : Except String (Value IRI) :=
    throw s!"argument {name}: \"{text}\" is not {kind}"
  let typed (allowed : List Datatype) (kind : String) : Except String (Value IRI) :=
    match allowed.findSome? (parseLiteral text) with
    | some l => pure (.lit l)
    | none => bad kind
  match range with
  | .entity _ | .anyEntity => match expandIri prefixes text with
    | some i => pure (.node i)
    | none => bad "an IRI (use a declared prefix or an absolute IRI)"
  | .string | .text => pure (.lit (.string text))
  | .langString => typed [.langString] "a language-tagged string (text@tag)"
  | .boolean => typed [.boolean] "a boolean"
  | .integer => typed [.integer] "an integer"
  | .decimal => typed [.decimal] "a decimal"
  | .date => typed [.date] "a date (YYYY-MM-DD)"
  | .dateTime | .dateTimeStamp => typed [.dateTime] "a date-time (YYYY-MM-DDThh:mm:ss)"
  | .datatypes allowed => typed allowed (" or ".intercalate (allowed.map Datatype.kind))
  | .quantity units => match text.splitOn " " with
    | [number, unit] =>
      match Lexical.parseDecimal number, units.find? (·.localName == unit) with
      | some x, some u => pure (.lit (.quantity { value := x, unit := u }))
      | _, _ => bad s!"a quantity in {", ".intercalate (units.map IRI.localName)}"
    | _ => bad "a quantity (\"<number> <unit>\")"

def toStep {O : Ontology} (app : App O) (spec : StepSpec) :
    Except (List String) (Step O × List (String × String)) := do
  if spec.name == "commit" || spec.name == "abort" then
    let text := (spec.args.lookup "event").getD ""
    let some event := expandIri O.prefixes text
      | throw [s!"{spec.name}: \"{text}\" is not an IRI (use a declared prefix or an absolute IRI)"]
    return (if spec.name == "commit" then .commit event else .abort event, [("event", event.val)])
  let some action := app.actions.find? (·.name == spec.name)
    | throw [s!"unknown action {spec.name}; {O.name} has " ++
        ", ".intercalate (app.actions.map (·.name))]
  let parsed := spec.args.map fun (k, v) => match action.params.lookup k with
    | some range => (parseValue O.prefixes k range v).map ((k, ·))
    | none => pure (k, Value.lit (.string v))
  match parsed.filterMap (fun | .error message => some message | .ok _ => none) with
  | [] =>
    let args := parsed.filterMap fun | .ok arg => some arg | .error _ => none
    return (.submit action args, args.map fun (k, v) => (k, Value.show (·.val) v))
  | problems => throw problems

structure RunState (O : Ontology) where
  data : Dataset O
  reports : Array StepReport := #[]
  stopped : Bool := false

def runStep {O : Ontology} (app : App O) (st : RunState O) (spec : StepSpec) :
    Except (List String) (RunState O) := do
  if st.stopped then return st
  let title := " ".intercalate (spec.name :: spec.args.map fun (k, v) =>
    if spec.name == "commit" || spec.name == "abort" then v else s!"{k}={v}")
  let (step, shown) ← toStep app spec
  match st.data.apply step with
  | .error reasons => throw reasons
  | .accepted after r lc =>
    let rep := stepReport st.data title spec.name shown true after r lc
    return { data := after, reports := st.reports.push rep }
  | .rejected tried r lc =>
    let rep := stepReport st.data title spec.name shown false tried r lc
    return { st with reports := st.reports.push rep, stopped := true }

def loadData {O : Ontology} (app : App O) (sources : List Import.Source) :
    IO (Option (Dataset O)) := do
  if sources.isEmpty then return some app.data.build
  let some input ← readInput sources | return none
  return some (Import.records O input).records.build

def runCommand {O : Ontology} (app : App O) (tokens : List String) : IO UInt32 := do
  match parseRun tokens with
  | .error message =>
    IO.eprintln message
    IO.eprintln usage
    return 2
  | .ok (steps, a) =>
    let unknown := unknownContexts O a.sources
    unless unknown.isEmpty do
      for message in unknown do IO.eprintln message
      return 2
    let some d ← loadData app a.sources | return 2
    match steps.foldlM (runStep app) { data := d } with
    | .error reasons =>
      for reason in reasons do IO.eprintln reason
      return 2
    | .ok st =>
      let reports := st.reports.toList
      IO.print (if a.json then runJson reports else runTable O.prefixes steps.length reports)
      return if reports.all (·.accepted) then 0 else 1

namespace Shacl

structure ShaclArgs where
  dir : String
  view : Option (List Import.Source) := none

def ShaclArgs.parse : List String → Except String ShaclArgs
  | [] => throw "shacl needs an output directory"
  | dir :: rest => do
    if dir.startsWith "--" then throw s!"shacl needs an output directory before {dir}"
    match rest with
    | [] => return { dir }
    | "--view" :: files =>
      let a ← CheckArgs.parse files
      if a.json then throw "--json belongs to check"
      if a.strictVocabulary then throw "--strict-vocabulary belongs to check"
      return { dir, view := some a.sources }
    | t :: _ => throw s!"unexpected {t}; data files come after --view"

def shaclCommand {O : Ontology} (app : App O) (a : ShaclArgs) : IO UInt32 := do
  let fail (messages : List String) : IO UInt32 := do
    for m in messages do IO.eprintln m
    return 2
  let problems := exportProblems O
  unless problems.isEmpty do return ← fail problems
  let shapes := O.contexts.map fun c => (s!"{O.contextName c}.shapes.ttl", shapesTurtle O c)
  let views : Except (List String) (List (String × String)) ← match a.view with
    | none => pure (.ok [])
    | some sources => do
      let some d ← loadData app sources | return 2
      let ps := O.contexts.flatMap fun c =>
        (dataProblems (d.view.get c) d.iri).map (s!"{O.contextName c}: {·}")
      pure (if ps.isEmpty then .ok (O.contexts.map fun c =>
          (s!"{O.contextName c}.view.nt", renderNTriples (render (d.view.get c) d.iri)))
        else .error ps)
  match views with
  | .error errors => fail errors
  | .ok views =>
    try
      IO.FS.createDirAll a.dir
      for (name, text) in shapes ++ views do
        IO.FS.writeFile (System.FilePath.mk a.dir / name) text
        IO.println s!"wrote {System.FilePath.mk a.dir / name}"
      return 0
    catch e => fail [toString e]

end Shacl

def queryProblems {O : Ontology} (queries : List (Query O)) : List String :=
  let names := queries.map (·.name)
  (Util.duplicates names).map (s!"duplicate query name {·}") ++
  (names.filter fun n => !Util.isFragmentSafe n || n.all Char.isDigit).map
    (s!"query name is empty, not IRI-safe or a number: {·}")

def queryList {O : Ontology} (queries : List (Query O)) : String :=
  let entries := queries.zipIdx.map fun (q, i) =>
    s!"  {i + 1}  {q.name}  {O.contextName q.context}  {q.kind}  {", ".intercalate q.select}\n" ++
    s!"     {q.show}\n"
  s!"queries: {queries.length}\n" ++ String.join entries

def findQuery {O : Ontology} (queries : List (Query O)) (key : String) : Option (Query O) :=
  match key.toNat? with
  | some k => if k = 0 then none else queries[k - 1]?
  | none => queries.find? (·.name == key)

def queryCommand {O : Ontology} (app : App O) (key : String) (sources : List Import.Source) :
    IO UInt32 := do
  let some q := findQuery app.queries key
    | IO.eprintln (s!"unknown query {key}; {O.name} has " ++ ", ".intercalate
        (app.queries.zipIdx.map fun (q, i) => s!"{i + 1} {q.name}"))
      return 2
  let unknown := unknownContexts O sources
  unless unknown.isEmpty do
    for message in unknown do IO.eprintln message
    return 2
  let some d ← loadData app sources | return 2
  IO.print (q.csv d)
  return 0

def cli (O : Ontology) (app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems ++
    (app.actions.filter fun a => a.name == "commit" || a.name == "abort").map
      (fun a => s!"action {a.name}: commit and abort are step words of run") ++
    queryProblems app.queries
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  let usageError (message : String) : IO UInt32 := do
    unless message.isEmpty do IO.eprintln message
    IO.eprintln usage
    return 2
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | "run" :: tokens => runCommand app tokens
  | "shacl" :: tokens =>
    match Shacl.ShaclArgs.parse tokens with
    | .error message => usageError message
    | .ok a =>
      let unknown := unknownContexts O (a.view.getD [])
      unless unknown.isEmpty do
        for message in unknown do IO.eprintln message
        return 2
      Shacl.shaclCommand app a
  | ["query"] =>
    IO.print (queryList app.queries)
    return 0
  | "query" :: key :: rest =>
    match CheckArgs.parse rest with
    | .error message => usageError message
    | .ok { strictVocabulary := true, .. } => usageError "--strict-vocabulary belongs to check"
    | .ok { json := true, .. } => usageError ""
    | .ok a => queryCommand app key a.sources
  | command :: rest =>
    match CheckArgs.parse rest with
    | .error message => usageError message
    | .ok a =>
      let unknown := unknownContexts O a.sources
      unless unknown.isEmpty do
        for message in unknown do IO.eprintln message
        return 2
      match command, a with
      | "check", { sources := [], json, strictVocabulary := false } => runCheck app json
      | "check", { sources := [], .. } =>
        usageError "--strict-vocabulary needs files: the Lean data has no unknown vocabulary"
      | "check", _ => checkFiles O a
      | "classify", { strictVocabulary := false, .. } => classifyCommand app a
      | "classify", _ => usageError "--strict-vocabulary belongs to check"
      | "quads", { sources := sources@(_ :: _), json := false, strictVocabulary := false } =>
        printQuads sources
      | _, _ => usageError ""
  | [] => usageError ""

end Leanonia
