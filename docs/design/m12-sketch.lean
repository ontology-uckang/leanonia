import Leanonia

namespace Leanonia.Csvw.M12
open Rdf
open Leanonia.Csvw (Fields Template Column Table Dialect parseTemplate datatypeIri pctEncode
  inheritedKeys ignoreAt unitKey metadataBase)

structure Level where
  place : String
  fields : Fields

abbrev Reader (α : Type) := (place : String) → Json → Parse (Except String α)

inductive Fallback where
  | replaced (shown : String)
  | absent
  | dropped

def warnValue (pos : Nat) (key place : String) (fallback : Fallback) (reason : String) :
    Parse Unit :=
  let action := match fallback with
    | .replaced shown => s!"read the property \"{key}\" in {place} as {shown}"
    | .absent => s!"ignored the property \"{key}\" in {place}"
    | .dropped => s!"ignored an item of the property \"{key}\" in {place}"
  warnAt pos s!"{key} in {place}" s!"{action}: {reason}"

def foundValue : Json → String
  | .num _ n => n
  | .str _ s => s.quote
  | .bool _ b => toString b
  | x => x.kind

def mustBe (expected : String) (x : Json) : String :=
  s!"it must be {expected}, found {foundValue x}"

def valueOrEmpty {α : Type} (levels : List Level) (key : String) (empty : α) (shown : String)
    (read : Reader α) : Parse (Option α) := do
  let some (l, x) := levels.findSome? (fun l => (Json.get? l.fields key).map (l, ·))
    | return none
  match ← read l.place x with
  | .ok a => return some a
  | .error reason =>
    warnValue x.pos key l.place (.replaced shown) reason
    return some empty

def valueOr {α : Type} (levels : List Level) (key : String) (default : α) (shown : String)
    (read : Reader α) : Parse α := do
  return (← valueOrEmpty levels key default shown read).getD default

def valueOrAbsent {α : Type} (levels : List Level) (key : String) (read : Reader α) :
    Parse (Option α) :=
  levels.findSomeM? fun l => do
    let some x := Json.get? l.fields key | return none
    match ← read l.place x with
    | .ok a => return some a
    | .error reason =>
      warnValue x.pos key l.place .absent reason
      return none

def flagOf : Reader Bool := fun _ x => pure <| match x with
  | .bool _ b => .ok b
  | x => .error (mustBe "true or false" x)

def textOf : Reader String := fun _ x => pure <| match x with
  | .str _ s => .ok s
  | x => .error (mustBe "a string" x)

def listed (values : List String) : String :=
  match values.map String.quote with
  | [a, b] => s!"{a} or {b}"
  | qs => ", ".intercalate qs.dropLast ++ s!", or {qs.getLast!}"

def oneOf (values : List String) : Reader String := fun _ x => pure <| match x with
  | .str _ s => if values.contains s then .ok s else .error (mustBe (listed values) x)
  | x => .error (mustBe (listed values) x)

def isLanguageTag (s : String) : Bool :=
  match s.splitOn "-" with
  | first :: rest =>
    (2 ≤ first.length || ["x", "i"].contains first.toLower) && first.length ≤ 8 &&
      first.all Char.isAlpha &&
      rest.all fun t => 1 ≤ t.length && t.length ≤ 8 && t.all Char.isAlphanum
  | [] => false

def langOf : Reader (Option String) := fun _ x => pure <| match x with
  | .str _ s =>
    if !isLanguageTag s then .error s!"{s.quote} is not a language tag"
    else if s.toLower == "und" then .ok none
    else .ok (some s)
  | x => .error (mustBe "a string" x)

def separatorOf : Reader (Option String) := fun _ x => pure <| match x with
  | .null _ => .ok none
  | .str _ s => .ok (some s)
  | x => .error (mustBe "a string or null" x)

def stringItems (key place : String) (xs : Array Json) : Parse (List String) :=
  xs.toList.filterMapM fun x => match x with
    | .str _ s => pure (some s)
    | x => do
      warnValue x.pos key place .dropped (mustBe "a string" x)
      pure none

def nullsOf : Reader (List String) := fun place x => match x with
  | .str _ s => pure (.ok [s])
  | .arr _ xs => .ok <$> stringItems "null" place xs
  | x => pure (.error (mustBe "a string or an array" x))

def titlesOf : Reader (List String) := fun place x => match x with
  | .str _ s => pure (.ok [s])
  | .arr _ xs => .ok <$> stringItems "titles" place xs
  | .obj _ langs => .ok <$> langs.toList.foldlM (init := []) fun acc (tag, p, v) => do
    if !isLanguageTag tag then
      warnValue p "titles" place .dropped s!"{tag.quote} is not a language tag"
      return acc
    match v with
    | .str _ s => return acc ++ [s]
    | .arr _ xs => return acc ++ (← stringItems "titles" place xs)
    | v =>
      warnValue v.pos "titles" place .dropped (mustBe "a string or an array" v)
      return acc
  | x => pure (.error (mustBe "a string, an array, or an object" x))

def isVarName (name : String) : Bool :=
  !name.isEmpty && name.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '%'

def nameOf : Reader String := fun _ x => pure <| match x with
  | .str _ s =>
    if s.startsWith "_" then .error s!"{s.quote} starts with \"_\", which CSVW reserves"
    else if isVarName s then .ok s
    else .error s!"{s.quote} is not a URI template variable name"
  | x => .error (mustBe "a string" x)

def parsedTemplate (pos : Nat) (s : String) : Parse Template :=
  match parseTemplate s.toList "" #[] with
  | .ok t => pure t
  | .error e => invalidAt pos s!"invalid URI template \"{s}\": {e}"

def templateOf : Reader Template := fun _ x => match x with
  | .str p s => .ok <$> parsedTemplate p s
  | x => pure (.error (mustBe "a string" x))

def builtInOf : Reader (String × String) := fun _ x => pure <| match x with
  | .str _ n => match datatypeIri n with
    | some iri => .ok (iri, n)
    | none => .error s!"{n.quote} is not a built-in datatype"
  | x => .error (mustBe "a string" x)

def datatypeIdOf : Reader String := fun _ x => match x with
  | .str _ iri =>
    if hasScheme iri then pure (.ok iri)
    else invalidAt x.pos "the @id of a datatype must be an absolute IRI"
  | x => pure (.error (mustBe "a string" x))

def stringDatatype : String × String := ((xsd "string").val, "string")

def constraints : List (String × String) :=
  ("format", "leanonia reads each cell in the standard form of its datatype") ::
    (["length", "minLength", "maxLength", "minimum", "maximum", "minInclusive", "maxInclusive",
      "minExclusive", "maxExclusive"].map (·, "leanonia does not check datatype constraints"))

def unappliedTransformations : List (String × String) :=
  [("transformations", "leanonia does not apply transformations")]

def checkKeys (fs : Fields) (allowed : List String) (unapplied : List (String × String))
    (what : String) : Parse Unit := do
  for (k, p, _) in fs do
    match unapplied.lookup k with
    | some reason => warnValue p k what .absent reason
    | none =>
      unless allowed.contains k || inheritedKeys.contains k || k.contains ':' do
        ignoreAt p k what

def datatypeOf : Reader (String × String) := fun place v => match v with
  | .str _ _ => builtInOf place v
  | .obj _ fs => do
    for (k, p, _) in fs do
      match constraints.lookup k with
      | some reason => warnValue p k "a datatype" .absent reason
      | none =>
        unless ["@id", "@type", "base"].contains k || k.contains ':' do
          ignoreAt p k "a datatype"
    let here := [{ place := "a datatype", fields := fs : Level }]
    let (baseIri, base) ← valueOr here "base" stringDatatype "\"string\"" builtInOf
    let id ← valueOrAbsent here "@id" datatypeIdOf
    return .ok (id.getD baseIri, base)
  | x => pure (.error (mustBe "a string or an object" x))

inductive DialectValue where
  | read (d : Dialect)
  | invalid (default expected : String)
  | unsupported (message : String)
  | undefined

def isWholeNumber : Json → Bool
  | .num _ n => n.toNat?.isSome
  | _ => false

def isLineTerminators : Json → Bool
  | .str _ _ => true
  | .arr _ xs => xs.all fun x => (x matches .str _ _)
  | _ => false

def dialectValue (d : Dialect) (k : String) (x : Json) : DialectValue :=
  let other := DialectValue.unsupported s!"this value of the dialect property \"{k}\""
  match k, x with
  | "@id", _ | "@type", _ => .read d
  | "commentPrefix", .str _ s => .read { d with commentPrefix := s }
  | "commentPrefix", _ => .invalid "\"#\"" "a string"
  | "delimiter", .str _ s =>
    if s.utf8ByteSize == 1 then .read { d with delimiter := s.toUTF8.get! 0 } else other
  | "delimiter", _ => .invalid "\",\"" "a string"
  | "doubleQuote", .bool _ true => .read d
  | "doubleQuote", .bool _ false => other
  | "doubleQuote", _ => .invalid "true" "true or false"
  | "encoding", .str _ e =>
    if e.toLower == "utf-8" then .read d
    else .unsupported s!"the encoding \"{e}\"; leanonia reads utf-8"
  | "encoding", _ => .invalid "\"utf-8\"" "a string"
  | "header", .bool _ b => .read { d with header := b }
  | "header", _ => .invalid "true" "true or false"
  | "headerRowCount", .num _ "0" => .read { d with header := false }
  | "headerRowCount", .num _ "1" => .read { d with header := true }
  | "headerRowCount", x => if isWholeNumber x then other else .invalid "1" "a whole number"
  | "lineTerminators", .arr _ #[.str _ "\r\n", .str _ "\n"] => .read d
  | "lineTerminators", x =>
    if isLineTerminators x then other
    else .invalid "[\"\\r\\n\", \"\\n\"]" "a string or an array of strings"
  | "quoteChar", .str _ "\"" => .read d
  | "quoteChar", .str _ _ | "quoteChar", .null _ => other
  | "quoteChar", _ => .invalid "\"\\\"\"" "a string or null"
  | "skipBlankRows", .bool _ _ => .read d
  | "skipBlankRows", _ => .invalid "false" "true or false"
  | "skipColumns", .num _ "0" => .read d
  | "skipColumns", x => if isWholeNumber x then other else .invalid "0" "a whole number"
  | "skipInitialSpace", .bool _ false => .read d
  | "skipInitialSpace", .bool _ true => other
  | "skipInitialSpace", _ => .invalid "false" "true or false"
  | "skipRows", .num _ n => match n.toNat? with
    | some k => .read { d with skipRows := k }
    | none => .invalid "0" "a whole number"
  | "skipRows", _ => .invalid "0" "a whole number"
  | "trim", .bool _ b => .read { d with trim := b }
  | "trim", .str _ "true" => .read { d with trim := true }
  | "trim", .str _ "false" => .read { d with trim := false }
  | "trim", .str _ "start" | "trim", .str _ "end" => other
  | "trim", _ => .invalid "true" "true, false, \"true\", \"false\", \"start\", or \"end\""
  | _, _ => .undefined

def dialectOf : Reader Dialect := fun _ v => match v with
  | .str p _ => unsupportedAt p "a dialect given by URL; write the dialect inline"
  | .obj _ fs => do
    discard <| valueOrAbsent [{ place := "a dialect", fields := fs }] "@id" textOf
    let mut d : Dialect := {}
    for (k, p, x) in fs do
      match dialectValue d k x with
      | .read next => d := next
      | .invalid default expected =>
        warnValue x.pos k "a dialect" (.replaced default) (mustBe expected x)
      | .unsupported message => unsupportedAt x.pos message
      | .undefined => ignoreAt p k "a dialect"
    return .ok d
  | x => pure (.error (mustBe "an object" x))

def schemaOf : Reader Fields := fun _ x => match x with
  | .obj _ fs => pure (.ok fs)
  | .str p _ => unsupportedAt p "a tableSchema given by URL; write the schema inline"
  | x => pure (.error (mustBe "an object" x))

def arrayOf : Reader (Array Json) := fun _ x => pure <| match x with
  | .arr _ xs => .ok xs
  | x => .error (mustBe "an array" x)

def columnRefsOf (names : List String) : Reader (List String) := fun _ x =>
  let refs : Option (List String) := match x with
    | .str _ s => some [s]
    | .arr _ xs => xs.toList.mapM fun y => match y with
      | .str _ s => some s
      | _ => none
    | _ => none
  pure <| match refs with
    | none => .error (mustBe "a column name or an array of column names" x)
    | some rs => match rs.find? (!names.contains ·) with
      | some r => .error s!"{r.quote} is not the name of a column"
      | none => .ok rs

def unitShape : String := "write the unit as {\"@id\": \"<unit IRI or URI template>\"}"

def column (outer : List Level) (number : Nat) (fs : Fields) : Parse Column := do
  checkKeys fs ["@id", "@type", "name", "titles", "virtual", "suppressOutput"] [] "a column"
  let here := [{ place := "a column", fields := fs : Level }]
  let all := here ++ outer
  discard <| valueOrAbsent here "@id" textOf
  let titles ← valueOr here "titles" [] "[]" titlesOf
  let given ← valueOrAbsent here "name" nameOf
  let (datatype, base) := (← valueOrAbsent all "datatype" datatypeOf).getD stringDatatype
  let unit ← (Json.get? fs unitKey).mapM fun x => match x with
    | .obj _ u => match Json.get? u "@id" with
      | some (.str p s) => parsedTemplate p s
      | some t => invalidAt t.pos s!"a URI template must be a string, found {t.kind}"
      | none => invalidAt x.pos unitShape
    | _ => invalidAt x.pos unitShape
  discard <| valueOr all "required" false "false" flagOf
  discard <| valueOr all "textDirection" "inherit" "\"inherit\""
    (oneOf ["ltr", "rtl", "auto", "inherit"])
  return {
    number, titles, datatype, base, unit
    name := given.getD (match titles with
      | t :: _ => pctEncode false t
      | [] => s!"_col.{number}")
    anyHeader := given.isNone && titles.isEmpty
    virtual := ← valueOr here "virtual" false "false" flagOf
    suppress := ← valueOr here "suppressOutput" false "false" flagOf
    lang := ← valueOr all "lang" none "\"und\"" langOf
    nulls := ← valueOr all "null" [""] "\"\"" nullsOf
    defaultValue := ← valueOr all "default" "" "\"\"" textOf
    separator := ← valueOr all "separator" none "null" separatorOf
    ordered := ← valueOr all "ordered" false "false" flagOf
    aboutUrl := ← valueOrEmpty all "aboutUrl" [] "\"\"" templateOf
    propertyUrl := ← valueOrEmpty all "propertyUrl" [] "\"\"" templateOf
    valueUrl := ← valueOrEmpty all "valueUrl" [] "\"\"" templateOf }

def tableOf (csvIri : String) (group fs : Fields) (pos : Nat) : Parse Table := do
  let groupLevel : Level := { place := "a table group", fields := group }
  let tableLevel : Level := { place := "a table", fields := fs }
  for l in [tableLevel, groupLevel] do
    discard <| valueOrAbsent [l] "@id" textOf
    discard <| valueOrEmpty [l] "notes" #[] "[]" arrayOf
  discard <| valueOr [tableLevel, groupLevel] "tableDirection" "auto" "\"auto\""
    (oneOf ["rtl", "ltr", "auto"])
  let some schema ← valueOrEmpty [tableLevel, groupLevel] "tableSchema" #[] "{}" schemaOf
    | invalidAt pos "the table has no tableSchema"
  checkKeys schema ["@id", "@type", "columns", "primaryKey", "rowTitles"]
    [("foreignKeys", "leanonia does not check foreign keys")] "a table schema"
  let schemaLevel : Level := { place := "a table schema", fields := schema }
  discard <| valueOrAbsent [schemaLevel] "@id" textOf
  let dialect ← valueOr [tableLevel, groupLevel] "dialect" {} "{}" dialectOf
  let items := (← valueOrEmpty [schemaLevel] "columns" #[] "[]" arrayOf).getD #[]
  let mut columns : Array Column := #[]
  for c in items do
    match c with
    | .obj _ cfs =>
      let col ← column [schemaLevel, tableLevel, groupLevel] (columns.size + 1) cfs
      if !col.virtual && columns.any (·.virtual) then
        invalidAt c.pos "a column that is not virtual must come before the virtual columns"
      columns := columns.push col
    | c => warnValue c.pos "columns" "a table schema" .dropped (mustBe "an object" c)
  if columns.isEmpty then invalidAt pos "the table schema has no columns"
  let names := columns.toList.map (·.name)
  for key in ["primaryKey", "rowTitles"] do
    discard <| valueOrAbsent [schemaLevel] key (columnRefsOf names)
  let suppress ← valueOr [tableLevel] "suppressOutput" false "false" flagOf
  return { url := csvIri, columns, dialect, suppress }

def describe (metaIri csvIri : String) (metadata : Json) : Parse (Option Table) := do
  let .obj _ top := metadata | invalidAt metadata.pos "CSVW metadata must be a JSON object"
  let base ← metadataBase metaIri top
  let tableKeys := ["@id", "@type", "url", "tableSchema", "dialect", "notes", "suppressOutput",
    "tableDirection"]
  let (group, tables) ← match Json.get? top "tables" with
    | some (.arr _ ts) =>
      checkKeys top ["@context", "@id", "@type", "tables", "tableSchema", "dialect", "notes",
        "tableDirection"] unappliedTransformations "a table group"
      pure (top, ts)
    | some x => invalidAt x.pos "tables must be an array"
    | none => pure (#[], #[metadata])
  for t in tables do
    match t with
    | .obj _ fs =>
      let url ← (Json.get? fs "url").mapM (Json.stringOf · "url")
      if url.any (resolveIri base · != csvIri) then continue
      checkKeys fs (if group.isEmpty then "@context" :: tableKeys else tableKeys)
        unappliedTransformations "a table"
      if url.isNone then invalidAt t.pos "the table has no url"
      return some (← tableOf csvIri group fs t.pos)
    | t => warnValue t.pos "tables" "a table group" .dropped (mustBe "an object" t)
  return none

def tableFor (csvIri metaPath metaIri : String) (metadata : ByteArray) :
    Warned (Except SyntaxError (Option Table)) :=
  match Json.parse metaPath metadata with
  | .error e => { result := .error e }
  | .ok json =>
    runParse (describe metaIri csvIri json)
      { src := metadata, path := metaPath, file := 0, base := metaIri, graphs := false }

end Leanonia.Csvw.M12

namespace LeanoniaTest.CsvwM12
open Leanonia

def convert (csv metadata : String) : List String :=
  let described := Csvw.M12.tableFor "http://example.org/t.csv" "t.csv-metadata.json"
    "http://example.org/t.csv-metadata.json" metadata.toUTF8
  (Rdf.byPosition described.warnings).toList.map Rdf.Warning.show ++
    match described.result with
    | .error e => [e.show]
    | .ok none => ["the metadata does not describe t.csv"]
    | .ok (some table) =>
      let r := Csvw.quads 1 "t.csv" "http://example.org/t.csv" csv.toUTF8 table
      r.warnings.toList.map Rdf.Warning.show ++ match r.result with
        | .ok qs => qs.toList.map Rdf.Quad.nquads
        | .error e => [e.show]

def failure (place label message : String) : List String := [s!"{place}: {label}: {message}"]
def ignored (place key what : String) : String :=
  s!"{place}: warning: ignored the property \"{key}\" in {what}: CSVW does not define it there"
def notValid (place cell base column : String) : String :=
  s!"{place}: warning: read the cell \"{cell}\" as a string: it is not a valid {base} " ++
    s!"(column \"{column}\")"
def ex (s : String) : String := s!"<http://example.org/{s}>"
def lit (s : String) : String := s!"\"{s}\""
def typed (lexical datatype : String) : String :=
  s!"\"{lexical}\"^^<http://www.w3.org/2001/XMLSchema#{datatype}>"
def quad (s p o : String) : String := s!"{s} {p} {o} ."
def idLine : String := quad "_:f1-0" (ex "t.csv#id") (lit "1")
def textLine (id value : String) : String := quad (ex id) (ex "text") (lit value)

def replaced (place key what shown reason : String) : String :=
  s!"{place}: warning: read the property \"{key}\" in {what} as {shown}: {reason}"
def absent (place key what reason : String) : String :=
  s!"{place}: warning: ignored the property \"{key}\" in {what}: {reason}"
def dropped (place key what reason : String) : String :=
  s!"{place}: warning: ignored an item of the property \"{key}\" in {what}: {reason}"
def notBool (found : String) : String := s!"it must be true or false, found {found}"
def m (at_ : String) : String := s!"t.csv-metadata.json:{at_}"

#guard convert "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp", "datatype": "decimals"}]}}"# == [
  absent (m "2:76") "datatype" "a column" "\"decimals\" is not a built-in datatype",
  quad "_:f1-0" (ex "t.csv#id") (lit "a1"), quad "_:f1-0" (ex "t.csv#temp") (lit "85.0")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "required": "yes"}]}}"# ==
  [replaced (m "2:58") "required" "a column" "false" (notBool "\"yes\""), idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "transformations": [], "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  absent (m "2:3") "transformations" "a table" "leanonia does not apply transformations", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}], "foreignKeys": []}}"# == [
  absent (m "2:48") "foreignKeys" "a table schema" "leanonia does not check foreign keys", idLine]
#guard convert "n\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "n", "datatype": {"base": "integer", "minimum": 0}}]}}"# == [
  absent (m "2:77") "minimum" "a datatype" "leanonia does not check datatype constraints",
  quad "_:f1-0" (ex "t.csv#n") (typed "1" "integer")]

#guard convert "id,a\n1,x\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": "foo"},
    {"name": "a", "virtual": "foo", "propertyUrl": "http://example.org/a"}]}}"# == [
  replaced (m "3:38") "suppressOutput" "a column" "false" (notBool "\"foo\""),
  replaced (m "4:30") "virtual" "a column" "false" (notBool "\"foo\""),
  quad (ex "1") (ex "t.csv#id") (lit "1"), quad (ex "1") (ex "a") (lit "x")]

#guard convert "id,a,b,c,d\n1,w,x,y,z\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "url": "t.csv", "tableSchema": {"aboutUrl": "http://example.org/{id}", "lang": "en",
  "columns": [{"name": "id", "suppressOutput": true},
    {"name": "a", "lang": 1, "propertyUrl": "http://example.org/a"},
    {"name": "b", "lang": "UND", "propertyUrl": "http://example.org/b"},
    {"name": "c", "propertyUrl": "http://example.org/c"},
    {"name": "d", "lang": "x-plant", "propertyUrl": "http://example.org/d"}]}}"# == [
  replaced (m "4:27") "lang" "a column" "\"und\"" "it must be a string, found 1",
  quad (ex "1") (ex "a") (lit "w"), quad (ex "1") (ex "b") (lit "x"),
  quad (ex "1") (ex "c") "\"y\"@en", quad (ex "1") (ex "d") "\"z\"@x-plant"]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "lang": "notavalidlanguagetag", "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  replaced (m "2:11") "lang" "a table" "\"und\""
    "\"notavalidlanguagetag\" is not a language tag", idLine]

#guard convert "id,a,b\n1,5,6\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "datatype": "integer", "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "datatype": "string", "suppressOutput": true},
    {"name": "a", "datatype": "foo", "propertyUrl": "http://example.org/a"},
    {"name": "b", "datatype": 1, "propertyUrl": "http://example.org/b"}]}}"# == [
  absent (m "4:31") "datatype" "a column" "\"foo\" is not a built-in datatype",
  quad (ex "1") (ex "a") (typed "5" "integer"), quad (ex "1") (ex "b") (typed "6" "integer")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "datatype": "anySimpleType", "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  absent (m "2:15") "datatype" "a table" "\"anySimpleType\" is not a built-in datatype", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "datatype": "http://example.org/datatype"}]}}"# == [
  absent (m "2:58") "datatype" "a column"
    "\"http://example.org/datatype\" is not a built-in datatype", idLine]

#guard convert "a,b\n1,2\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "a", "datatype": {"base": "foo"}},
    {"name": "b", "datatype": {"base": "integer", "@id": 1}}]}}"# == [
  replaced (m "2:66") "base" "a datatype" "\"string\"" "\"foo\" is not a built-in datatype",
  absent (m "3:58") "@id" "a datatype" "it must be a string, found 1",
  quad "_:f1-0" (ex "t.csv#a") (lit "1"), quad "_:f1-0" (ex "t.csv#b") (typed "2" "integer")]

#guard convert "id,a,b\n1,-,-\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "null": ["-", 0], "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "a", "propertyUrl": "http://example.org/a"},
    {"name": "b", "null": true, "propertyUrl": "http://example.org/b"}]}}"# == [
  dropped (m "2:72") "null" "a table schema" "it must be a string, found 0",
  replaced (m "5:27") "null" "a column" "\"\"" "it must be a string or an array, found true",
  quad (ex "1") (ex "b") (lit "-")]

#guard convert "id,a\n1,\n2,x y\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "a", "default": ["this", "that"], "separator": 1, "ordered": "yes",
     "propertyUrl": "http://example.org/a"}]}}"# == [
  replaced (m "4:30") "default" "a column" "\"\"" "it must be a string, found an array",
  replaced (m "4:61") "separator" "a column" "null" "it must be a string or null, found 1",
  replaced (m "4:75") "ordered" "a column" "false" (notBool "\"yes\""),
  quad (ex "2") (ex "a") (lit "x y")]

#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": true, "propertyUrl": true, "valueUrl": true,
    "columns": [{"name": "id"}]}}"# == [
  replaced (m "2:31") "aboutUrl" "a table schema" "\"\"" "it must be a string, found true",
  replaced (m "2:52") "propertyUrl" "a table schema" "\"\"" "it must be a string, found true",
  replaced (m "2:70") "valueUrl" "a table schema" "\"\"" "it must be a string, found true",
  quad (ex "t.csv") (ex "t.csv") (ex "t.csv")]

#guard convert "Inventory Date,GID,G I D\n1,2,3\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "url": "t.csv", "tableSchema": {"aboutUrl": "http://example.org/x", "columns": [
    {"name": 1, "titles": "Inventory Date"},
    {"name": "_GID", "titles": "GID"},
    {"name": "G I D", "titles": "G I D"}]}}"# == [
  absent (m "3:14") "name" "a column" "it must be a string, found 1",
  quad (ex "x") (ex "t.csv#Inventory%20Date") (lit "1"),
  quad (ex "x") (ex "t.csv#GID") (lit "2"), quad (ex "x") (ex "t.csv#G%20I%20D") (lit "3")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "_id", "titles": "id"}]}}"# == [
  absent (m "2:40") "name" "a column" "\"_id\" starts with \"_\", which CSVW reserves", idLine]
#guard convert "온도,b\n1,2\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/x", "columns": [
    {"name": "온도", "titles": "온도"}, {"name": "b"}]}}"# == [
  absent (m "3:14") "name" "a column" "\"온도\" is not a URI template variable name",
  quad (ex "x") (ex "t.csv#%EC%98%A8%EB%8F%84") (lit "1"), quad (ex "x") (ex "t.csv#b") (lit "2")]

#guard convert "anything\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"titles": 1, "propertyUrl": "http://example.org/a"}]}}"# == [
  replaced (m "2:42") "titles" "a column" "[]"
    "it must be a string, an array, or an object, found 1",
  quad "_:f1-0" (ex "a") (lit "1")]
#guard convert "GID\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [
    {"name": "id", "titles": {"a-bad-language": "GID", "en": ["ID", 1]}}]}}"# ==
  dropped (m "3:31") "titles" "a column" "\"a-bad-language\" is not a language tag" ::
    failure "t.csv:1:1" "error"
      "the header cell \"GID\" does not match column 1 (\"id\") of the metadata"

#guard convert "a\nx\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [1, {}]}}"# == [
  dropped (m "2:31") "columns" "a table schema" "it must be an object, found 1",
  quad "_:f1-0" (ex "t.csv#_col.1") (lit "x")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "tables": [1,
  {"url": "t.csv", "tableSchema": {"columns": [{"name": "id"}]}}]}"# == [
  dropped (m "1:54") "tables" "a table group" "it must be an object, found 1", idLine]

#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": 1}"# == [
  replaced (m "2:18") "tableSchema" "a table" "{}" "it must be an object, found 1",
  "t.csv-metadata.json:1:1: error: the table schema has no columns"]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": {"name": "id"}}}"# == [
  replaced (m "2:30") "columns" "a table schema" "[]" "it must be an array, found an object",
  "t.csv-metadata.json:1:1: error: the table schema has no columns"]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": []}}"# ==
  failure (m "1:1") "error" "the table schema has no columns"

#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "@id": 1, "notes": {}, "tableDirection": "up", "textDirection": "forwards",
  "tableSchema": {"@id": true, "primaryKey": "GID", "rowTitles": ["id", 2],
    "columns": [{"name": "id", "@id": 5}]}}"# == [
  absent (m "2:10") "@id" "a table" "it must be a string, found 1",
  replaced (m "2:22") "notes" "a table" "[]" "it must be an array, found an object",
  replaced (m "2:44") "tableDirection" "a table" "\"auto\""
    "it must be \"rtl\", \"ltr\", or \"auto\", found \"up\"",
  replaced (m "2:67") "textDirection" "a table" "\"inherit\""
    "it must be \"ltr\", \"rtl\", \"auto\", or \"inherit\", found \"forwards\"",
  absent (m "3:26") "@id" "a table schema" "it must be a string, found true",
  absent (m "3:46") "primaryKey" "a table schema" "\"GID\" is not the name of a column",
  absent (m "3:66") "rowTitles" "a table schema"
    "it must be a column name or an array of column names, found an array",
  absent (m "4:39") "@id" "a column" "it must be a string, found 5",
  idLine]

#guard convert "id,a,b\n1,x,y\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "ordered": "yes", "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true, "required": 1},
    {"name": "a", "required": "no", "propertyUrl": "http://example.org/a"},
    {"name": "b", "lang": 2, "propertyUrl": "http://example.org/b"}]}}"# == [
  replaced (m "2:14") "ordered" "a table" "false" (notBool "\"yes\""),
  replaced (m "3:56") "required" "a column" "false" (notBool "1"),
  replaced (m "5:27") "lang" "a column" "\"und\"" "it must be a string, found 2",
  quad (ex "1") (ex "a") (lit "x"), quad (ex "1") (ex "b") (lit "y")]

#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv", "dialect": 1,
  "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  replaced (m "1:70") "dialect" "a table" "{}" "it must be an object, found 1", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv", "dialect": {
  "commentPrefix": 1, "delimiter": 1, "doubleQuote": "'", "encoding": 1, "header": "1",
  "headerRowCount": "0", "lineTerminators": true, "quoteChar": true, "skipBlankRows": 1,
  "skipColumns": true, "skipInitialSpace": 1, "skipRows": -1, "trim": 1, "@id": 3},
  "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  replaced (m "2:20") "commentPrefix" "a dialect" "\"#\"" "it must be a string, found 1",
  replaced (m "2:36") "delimiter" "a dialect" "\",\"" "it must be a string, found 1",
  replaced (m "2:54") "doubleQuote" "a dialect" "true" (notBool "\"'\""),
  replaced (m "2:71") "encoding" "a dialect" "\"utf-8\"" "it must be a string, found 1",
  replaced (m "2:84") "header" "a dialect" "true" (notBool "\"1\""),
  replaced (m "3:21") "headerRowCount" "a dialect" "1" "it must be a whole number, found \"0\"",
  replaced (m "3:45") "lineTerminators" "a dialect" "[\"\\r\\n\", \"\\n\"]"
    "it must be a string or an array of strings, found true",
  replaced (m "3:64") "quoteChar" "a dialect" "\"\\\"\"" "it must be a string or null, found true",
  replaced (m "3:87") "skipBlankRows" "a dialect" "false" (notBool "1"),
  replaced (m "4:18") "skipColumns" "a dialect" "0" "it must be a whole number, found true",
  replaced (m "4:44") "skipInitialSpace" "a dialect" "false" (notBool "1"),
  replaced (m "4:59") "skipRows" "a dialect" "0" "it must be a whole number, found -1",
  replaced (m "4:71") "trim" "a dialect" "true"
    "it must be true, false, \"true\", \"false\", \"start\", or \"end\", found 1",
  absent (m "4:81") "@id" "a dialect" "it must be a string, found 3",
  idLine]
#guard convert "id,text\n1,  a  \n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"skipColumns": 0, "skipInitialSpace": false, "doubleQuote": true,
    "lineTerminators": ["\r\n", "\n"], "quoteChar": "\"", "encoding": "UTF-8", "trim": "false",
    "skipBlankRows": false, "headerRowCount": 1},
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "text", "propertyUrl": "http://example.org/text"}]}}"# == [textLine "1" "  a  "]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"trim": "start"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:23") "not supported" "this value of the dialect property \"trim\""
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"delimiter": "||"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:28") "not supported" "this value of the dialect property \"delimiter\""
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"lineTerminators": "\n"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:34") "not supported" "this value of the dialect property \"lineTerminators\""
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"skipColumns": 1}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:30") "not supported" "this value of the dialect property \"skipColumns\""
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"encoding": "foo"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:27") "not supported" "the encoding \"foo\"; leanonia reads utf-8"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": "dialect.json", "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:14") "not supported" "a dialect given by URL; write the dialect inline"

#guard convert "a,b\n-1,5\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [
    {"name": "a", "datatype": {"base": "integer", "minimum": 0, "format": "0"}},
    {"name": "b", "datatype": {"base": "integer", "minimum": 0, "maximum": 4}}]}}"# == [
  absent (m "3:51") "minimum" "a datatype" "leanonia does not check datatype constraints",
  absent (m "3:65") "format" "a datatype"
    "leanonia reads each cell in the standard form of its datatype",
  absent (m "4:65") "maximum" "a datatype" "leanonia does not check datatype constraints",
  quad "_:f1-0" (ex "t.csv#a") (typed "-1" "integer"),
  quad "_:f1-0" (ex "t.csv#b") (typed "5" "integer")]
#guard convert "id,ok\n1,Y\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "ok", "datatype": {"base": "boolean", "format": "Y|N"},
     "propertyUrl": "http://example.org/ok"}]}}"# == [
  absent (m "4:52") "format" "a datatype"
    "leanonia reads each cell in the standard form of its datatype",
  notValid "t.csv:2:3" "Y" "boolean" "ok", quad (ex "1") (ex "ok") (lit "Y")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "transformations": [],
  "tables": [{"url": "t.csv", "transformations": 1,
    "tableSchema": {"columns": [{"name": "id", "transformations": []}]}}]}"# == [
  absent (m "1:43") "transformations" "a table group" "leanonia does not apply transformations",
  absent (m "2:31") "transformations" "a table" "leanonia does not apply transformations",
  ignored (m "3:48") "transformations" "a column", idLine]

end LeanoniaTest.CsvwM12
