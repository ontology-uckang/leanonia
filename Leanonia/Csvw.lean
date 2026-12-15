import Leanonia.JsonLd
import Leanonia.Lexical

namespace Leanonia.Csvw
open Rdf

structure Dialect where
  delimiter : UInt8 := ','.toUInt8
  header : Bool := true
  skipRows : Nat := 0
  commentPrefix : String := "#"
  trim : Bool := true

structure Cell where
  text : String
  pos : Nat
  deriving Inhabited

structure Row where
  source : Nat
  pos : Nat
  cells : Array Cell

def lineEndAt (src : ByteArray) (i : Nat) : Bool :=
  i ≥ src.size || is (byteAt src i) '\n' ||
    (is (byteAt src i) '\r' && is (byteAt src (i + 1)) '\n')

def skipLineEnd : Parse Unit := do
  let (src, pos) ← cursor
  if is (byteAt src pos) '\r' && is (byteAt src (pos + 1)) '\n' then skipBytes 2
  else if is (byteAt src pos) '\n' then skipBytes 1

def startsWithAt (src : ByteArray) (i : Nat) (s : String) : Bool :=
  let bytes := s.toUTF8
  (List.range bytes.size).all fun k => byteAt src (i + k) == bytes.get! k

partial def quoted (start : Nat) (out : ByteArray) : Parse ByteArray := do
  let (src, pos) ← cursor
  let stop := scanWhile (fun b => !is b '"') src pos
  let out := out ++ src.extract pos stop
  if stop ≥ src.size then
    failAt start "unterminated quoted cell: the quote that opens here is never closed"
  if is (byteAt src (stop + 1)) '"' then
    rewind (stop + 2)
    quoted start (out.push '"'.toUInt8)
  else
    rewind (stop + 1)
    return out

def cell (d : Dialect) : Parse Cell := do
  let (src, start) ← cursor
  if is (byteAt src start) '"' then
    skipBytes 1
    let bytes ← quoted start ByteArray.empty
    let (src, pos) ← cursor
    unless lineEndAt src pos || byteAt src pos == d.delimiter do
      failFound
        s!"expected '{Char.ofNat d.delimiter.toNat}' or the end of the line after a quoted cell"
    return { text := ← text bytes, pos := start }
  let stop := scanWhile (fun b => b != d.delimiter && !is b '\n') src start
  let stop := if stop > start && is (byteAt src (stop - 1)) '\r' && is (byteAt src stop) '\n'
    then stop - 1 else stop
  rewind stop
  let t ← text (src.extract start stop)
  return { text := if d.trim then t.trimAscii.toString else t, pos := start }

partial def rows (d : Dialect) : Parse (Array Row) := do
  let mut out : Array Row := #[]
  let mut source := 0
  repeat
    let (src, pos) ← cursor
    if pos ≥ src.size then break
    source := source + 1
    if source ≤ d.skipRows || lineEndAt src pos ||
        (!d.commentPrefix.isEmpty && startsWithAt src pos d.commentPrefix) then
      rewind (scanWhile (fun b => !is b '\n') src pos)
      skipLineEnd
      continue
    let mut cells : Array Cell := #[]
    repeat
      cells := cells.push (← cell d)
      let (src, pos) ← cursor
      if pos < src.size && byteAt src pos == d.delimiter then skipBytes 1 else break
    skipLineEnd
    out := out.push { source, pos, cells }
  return out

structure VarSpec where
  name : String
  prefixLength : Option Nat := none
  explode : Bool := false

inductive Part where
  | literal (s : String)
  | expression (op : Char) (vars : List VarSpec)

abbrev Template := List Part

inductive Val where
  | str (s : String)
  | list (items : List String)

def isVarchars : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => a.isHexDigit && b.isHexDigit && isVarchars rest
  | c :: rest => (c.isAlphanum || c == '_') && isVarchars rest

def isVarName (name : String) : Bool :=
  (name.splitOn ".").all fun part => !part.isEmpty && isVarchars part.toList

def parseVar (spec : String) : Except String VarSpec := do
  let cs := spec.toList
  let (cs, explode) := if cs.getLast? == some '*' then (cs.dropLast, true) else (cs, false)
  let (name, prefixLength) ← match (String.ofList cs).splitOn ":" with
    | [n] => pure (n, none)
    | [n, len] => match len.toNat? with
      | some k =>
        if 0 < k && k < 10000 then pure (n, some k) else throw s!"bad prefix length in {spec}"
      | none => throw s!"bad prefix length in {spec}"
    | _ => throw s!"bad variable {spec}"
  if !isVarName name then
    throw s!"bad variable name \"{name}\""
  return { name, prefixLength, explode }

partial def parseTemplate (cs : List Char) (lit : String) (acc : Array Part) :
    Except String Template :=
  let flush (acc : Array Part) : Array Part := if lit.isEmpty then acc else acc.push (.literal lit)
  match cs with
  | [] => .ok (flush acc).toList
  | '{' :: rest =>
    match rest.dropWhile (· != '}') with
    | [] => .error "a '{' is never closed"
    | _ :: after => do
      let inside := rest.takeWhile (· != '}')
      let (op, body) := match inside with
        | c :: r => if "+#./;?&".contains c then (c, r) else (' ', inside)
        | [] => (' ', [])
      let vars ← ((String.ofList body).splitOn ",").mapM parseVar
      parseTemplate after "" ((flush acc).push (.expression op vars))
  | '}' :: _ => .error "a '}' has no '{'"
  | c :: rest => parseTemplate rest (lit.push c) acc

def isUnreserved (c : Char) : Bool := (c.isAlphanum && c.toNat < 128) || "-._~".contains c
def isReserved (c : Char) : Bool := ":/?#[]@!$&'()*+,;=%".contains c

def pctEncode (allowReserved : Bool) (s : String) : String :=
  s.foldl (fun acc c =>
    if isUnreserved c || (allowReserved && isReserved c) then acc.push c
    else c.toString.toUTF8.foldl (fun a b =>
      a ++ "%" ++ ((Util.hex4 b.toNat).drop 2).toString.toUpper) acc) ""

def operator (op : Char) : String × String × Bool × String × Bool :=
  match op with
  | '+' => ("", ",", false, "", true)
  | '#' => ("#", ",", false, "", true)
  | '.' => (".", ".", false, "", false)
  | '/' => ("/", "/", false, "", false)
  | ';' => (";", ";", true, "", false)
  | '?' => ("?", "&", true, "=", false)
  | '&' => ("&", "&", true, "=", false)
  | _ => ("", ",", false, "", false)

def expandExpression (op : Char) (vars : List VarSpec) (lookup : String → Option Val) : String :=
  let (first, sep, named, ifEmpty, allowReserved) := operator op
  let pair (name value : String) : String :=
    if named then name ++ (if value.isEmpty then ifEmpty else "=" ++ value) else value
  let parts := vars.filterMap fun v =>
    match lookup v.name with
    | none | some (.list []) => none
    | some (.str s) =>
      let s := match v.prefixLength with
        | some n => String.ofList (s.toList.take n)
        | none => s
      some (pair v.name (pctEncode allowReserved s))
    | some (.list items) =>
      if v.explode then
        some (sep.intercalate (items.map (pair v.name <| pctEncode allowReserved ·)))
      else some (pair v.name (",".intercalate (items.map (pctEncode allowReserved))))
  if parts.isEmpty then "" else first ++ sep.intercalate parts

def expand (t : Template) (lookup : String → Option Val) : String :=
  t.foldl (fun acc p => match p with
    | .literal s => acc ++ s
    | .expression op vars => acc ++ expandExpression op vars lookup) ""

def nameProperty : Template := [.expression '#' [{ name := "_name" }]]

def prefixes : List (String × String) := [
  ("as", "https://www.w3.org/ns/activitystreams#"), ("cc", "http://creativecommons.org/ns#"),
  ("csvw", "http://www.w3.org/ns/csvw#"), ("ctag", "http://commontag.org/ns#"),
  ("dc", "http://purl.org/dc/terms/"), ("dc11", "http://purl.org/dc/elements/1.1/"),
  ("dcat", "http://www.w3.org/ns/dcat#"), ("dcterms", "http://purl.org/dc/terms/"),
  ("dqv", "http://www.w3.org/ns/dqv#"), ("duv", "https://www.w3.org/ns/duv#"),
  ("foaf", "http://xmlns.com/foaf/0.1/"), ("gr", "http://purl.org/goodrelations/v1#"),
  ("grddl", "http://www.w3.org/2003/g/data-view#"),
  ("ical", "http://www.w3.org/2002/12/cal/icaltzd#"),
  ("jsonld", "http://www.w3.org/ns/json-ld#"), ("ldp", "http://www.w3.org/ns/ldp#"),
  ("ma", "http://www.w3.org/ns/ma-ont#"), ("oa", "http://www.w3.org/ns/oa#"),
  ("odrl", "http://www.w3.org/ns/odrl/2/"), ("og", "http://ogp.me/ns#"),
  ("org", "http://www.w3.org/ns/org#"), ("owl", "http://www.w3.org/2002/07/owl#"),
  ("prov", "http://www.w3.org/ns/prov#"), ("qb", "http://purl.org/linked-data/cube#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"), ("rdfa", "http://www.w3.org/ns/rdfa#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"), ("rev", "http://purl.org/stuff/rev#"),
  ("rif", "http://www.w3.org/2007/rif#"), ("rr", "http://www.w3.org/ns/r2rml#"),
  ("schema", "http://schema.org/"), ("sd", "http://www.w3.org/ns/sparql-service-description#"),
  ("sioc", "http://rdfs.org/sioc/ns#"), ("skos", "http://www.w3.org/2004/02/skos/core#"),
  ("skosxl", "http://www.w3.org/2008/05/skos-xl#"), ("sosa", "http://www.w3.org/ns/sosa/"),
  ("ssn", "http://www.w3.org/ns/ssn/"), ("time", "http://www.w3.org/2006/time#"),
  ("v", "http://rdf.data-vocabulary.org/#"), ("vcard", "http://www.w3.org/2006/vcard/ns#"),
  ("void", "http://rdfs.org/ns/void#"), ("wdr", "http://www.w3.org/2007/05/powder#"),
  ("wrds", "http://www.w3.org/2007/05/powder-s#"), ("xhv", "http://www.w3.org/1999/xhtml/vocab#"),
  ("xml", "http://www.w3.org/XML/1998/namespace"), ("xsd", "http://www.w3.org/2001/XMLSchema#")]

def toIri (tableUrl expanded : String) : String :=
  let expanded := match expanded.splitOn ":" with
    | pre :: rest@(_ :: _) =>
      let name := ":".intercalate rest
      match prefixes.lookup pre with
      | some ns => if name.startsWith "//" then expanded else ns ++ name
      | none => expanded
    | _ => expanded
  resolveIri tableUrl expanded

def xsdNames : List String :=
  ("anyAtomicType anyURI base64Binary boolean byte date dateTime dateTimeStamp dayTimeDuration " ++
   "decimal double duration float gDay gMonth gMonthDay gYear gYearMonth hexBinary int integer " ++
   "language long Name negativeInteger NMTOKEN nonNegativeInteger nonPositiveInteger " ++
   "normalizedString positiveInteger QName short string time token unsignedByte unsignedInt " ++
   "unsignedLong unsignedShort yearMonthDuration").splitOn " "

def datatypeIri : String → Option String
  | "number" => some (xsd "double").val
  | "binary" => some (xsd "base64Binary").val
  | "datetime" => some (xsd "dateTime").val
  | "any" => some (xsd "anyAtomicType").val
  | "xml" => some (rdf "XMLLiteral").val
  | "html" => some (rdf "HTML").val
  | "json" => some "http://www.w3.org/ns/csvw#JSON"
  | n => if xsdNames.contains n then some (xsd n).val else none

def stringLike (base : String) : Bool :=
  ["string", "normalizedString", "token", "language", "Name", "NMTOKEN", "anyURI", "QName",
   "xml", "html", "json", "any", "anyAtomicType"].contains base

structure Column where
  number : Nat
  name : String
  titles : List String
  anyHeader : Bool
  virtual : Bool
  suppress : Bool
  datatype : String
  base : String
  lang : Option String
  nulls : List String
  defaultValue : String
  separator : Option String
  ordered : Bool
  aboutUrl : Option Template
  propertyUrl : Option Template
  valueUrl : Option Template
  unit : Option Template

structure Table where
  url : String
  columns : Array Column
  dialect : Dialect
  suppress : Bool

abbrev Fields := Array (String × Nat × Json)

def inheritedKeys : List String :=
  ["aboutUrl", "datatype", "default", "lang", "null", "ordered", "propertyUrl", "required",
   "separator", "textDirection", "valueUrl"]

def ignoreAt (pos : Nat) (key what : String) : Parse Unit :=
  warnAt pos key s!"ignored the property \"{key}\" in {what}: CSVW does not define it there"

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

-- ANCHOR: csvw-lookup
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
-- ANCHOR_END: csvw-lookup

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
    | some [] => .error "an empty array names no column"
    | some rs => match rs.find? (!names.contains ·) with
      | some r => .error s!"{r.quote} is not the name of a column"
      | none => .ok rs

def unitKey : String := "http://qudt.org/schema/qudt/unit"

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

inductive DialectValue where
  | read (d : Dialect)
  | invalid (d : Dialect) (default expected : String)
  | unsupported (message : String)
  | undefined

def isWholeNumber : Json → Bool
  | .num _ n => n.toNat?.isSome
  | _ => false

def isLineTerminators : Json → Bool
  | .str _ _ => true
  | .arr _ xs => xs.all fun x => (x matches .str _ _)
  | _ => false

def utf8Labels : List String :=
  ["unicode-1-1-utf-8", "unicode11utf8", "unicode20utf8", "utf-8", "utf8", "x-unicode20utf8"]

def dialectValue (provided : String → Bool) (d : Dialect) (k : String) (x : Json) :
    DialectValue :=
  let other := DialectValue.unsupported s!"this value of the dialect property \"{k}\""
  match k, x with
  | "@id", _ | "@type", _ => .read d
  | "commentPrefix", .str _ s => .read { d with commentPrefix := s }
  | "commentPrefix", _ => .invalid d "\"#\"" "a string"
  | "delimiter", .str _ s =>
    if s.utf8ByteSize == 1 then .read { d with delimiter := s.toUTF8.get! 0 } else other
  | "delimiter", _ => .invalid d "\",\"" "a string"
  | "doubleQuote", .bool _ true => .read d
  | "doubleQuote", .bool _ false => other
  | "doubleQuote", _ => .invalid d "true" "true or false"
  | "encoding", .str _ e =>
    let space (c : Char) := "\t\n\x0c\r ".contains c
    if utf8Labels.contains ((e.dropWhile space).dropEndWhile space).toString.toLower then .read d
    else .unsupported s!"the encoding \"{e}\"; leanonia reads utf-8"
  | "encoding", _ => .invalid d "\"utf-8\"" "a string"
  | "header", .bool _ b =>
    if provided "headerRowCount" then .read d else .read { d with header := b }
  | "header", _ => .invalid d "true" "true or false"
  | "headerRowCount", .num _ "0" => .read { d with header := false }
  | "headerRowCount", .num _ "1" => .read { d with header := true }
  | "headerRowCount", x => if isWholeNumber x then other else .invalid d "1" "a whole number"
  | "lineTerminators", .arr _ #[.str _ "\r\n", .str _ "\n"] => .read d
  | "lineTerminators", x =>
    if isLineTerminators x then other
    else .invalid d "[\"\\r\\n\", \"\\n\"]" "a string or an array of strings"
  | "quoteChar", .str _ "\"" => .read d
  | "quoteChar", .str _ _ | "quoteChar", .null _ => other
  | "quoteChar", _ => .invalid d "\"\\\"\"" "a string or null"
  | "skipBlankRows", .bool _ _ => .read d
  | "skipBlankRows", _ => .invalid d "false" "true or false"
  | "skipColumns", .num _ "0" => .read d
  | "skipColumns", x => if isWholeNumber x then other else .invalid d "0" "a whole number"
  | "skipInitialSpace", .bool _ b =>
    if provided "trim" then .read d else if b then other else .read { d with trim := false }
  | "skipInitialSpace", _ =>
    .invalid (if provided "trim" then d else { d with trim := false }) "false" "true or false"
  | "skipRows", .num _ n => match n.toNat? with
    | some k => .read { d with skipRows := k }
    | none => .invalid d "0" "a whole number"
  | "skipRows", _ => .invalid d "0" "a whole number"
  | "trim", .bool _ b => .read { d with trim := b }
  | "trim", .str _ "true" => .read { d with trim := true }
  | "trim", .str _ "false" => .read { d with trim := false }
  | "trim", .str _ "start" | "trim", .str _ "end" => other
  | "trim", _ => .invalid d "true" "true, false, \"true\", \"false\", \"start\", or \"end\""
  | _, _ => .undefined

def dialectOf : Reader Dialect := fun _ v => match v with
  | .str p _ => unsupportedAt p "a dialect given by URL; write the dialect inline"
  | .obj _ fs => do
    discard <| valueOrAbsent [{ place := "a dialect", fields := fs }] "@id" textOf
    let mut d : Dialect := {}
    for (k, p, x) in fs do
      match dialectValue (fun key => (Json.get? fs key).isSome) d k x with
      | .read next => d := next
      | .invalid next default expected =>
        d := next
        warnValue x.pos k "a dialect" (.replaced default) (mustBe expected x)
      | .unsupported message => unsupportedAt x.pos message
      | .undefined => ignoreAt p k "a dialect"
    return .ok d
  | x => pure (.error (mustBe "an object" x))

def csvwContext : String := "http://www.w3.org/ns/csvw"

def metadataBase (metaIri : String) (top : Fields) : Parse String := do
  let some c := Json.get? top "@context" |
    invalidAt 0 s!"CSVW metadata needs \"@context\": \"{csvwContext}\""
  match c with
  | .str _ s =>
    if s == csvwContext then pure metaIri
    else invalidAt c.pos s!"the @context must be \"{csvwContext}\""
  | .arr _ xs =>
    match xs.toList with
    | [.str _ s, .obj _ fs] =>
      if s != csvwContext then invalidAt c.pos s!"the @context must start with \"{csvwContext}\""
      for (k, p, _) in fs do
        unless k == "@base" || k == "@language" do
          invalidAt p s!"\"{k}\" is not allowed in the @context of CSVW metadata"
      match Json.get? fs "@base" with
      | some b => return resolveIri metaIri (← Json.stringOf b "@base")
      | none => return metaIri
    | _ =>
      invalidAt c.pos
        s!"the @context must be \"{csvwContext}\" or [\"{csvwContext}\", {"{...}"}]"
  | x => invalidAt x.pos s!"the @context must be \"{csvwContext}\""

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

def marker (s : String) : Parse (Option Rdf.Term) := do
  let names (state : String) : Bool := s == "hrdf:" ++ state || s == (hrdf state).val
  if names "Absent" then return some (.node (.iri (hrdf "Absent")))
  if names "Unknown" then
    let b ← freshBlank
    emit b (rdf "type") (.node (.iri (hrdf "Unknown")))
    return some (.node b)
  return none

def item (col : Column) (iriOf : Template → Node) (pos : Nat) (s : String) : Parse Rdf.Term := do
  if let some m := ← marker s then return m
  let valid := (datatypeIri col.base).all fun iri => Lexical.wellFormed ⟨iri⟩ s
  unless valid do
    warnAt pos col.name
      s!"read the cell \"{s}\" as a string: it is not a valid {col.base} (column \"{col.name}\")"
  let lit : Rdf.Term := match valid, col.lang with
    | false, _ => .typed s (xsd "string")
    | true, some l =>
      if col.datatype == (xsd "string").val then .lang s l else .typed s ⟨col.datatype⟩
    | true, none => .typed s ⟨col.datatype⟩
  match col.unit with
  | some u =>
    let v ← freshBlank
    emit v (qudt "numericValue") lit
    emit v (qudt "unit") (.node (iriOf u))
    return .node v
  | none => return lit

def cellValue (col : Column) (raw : String) : Option Val :=
  let raw := if stringLike col.base then raw else raw.trimAscii.toString
  let raw := if raw.isEmpty then col.defaultValue else raw
  if col.nulls.contains raw then none
  else match col.separator with
    | some sep => some (.list (((raw.splitOn sep).map (·.trimAscii.toString)).filter
        (!col.nulls.contains ·)))
    | none => some (.str raw)

def checkHeader (t : Table) (header : Row) : Parse Unit := do
  let real := t.columns.filter (!·.virtual)
  if header.cells.size != real.size then
    invalidAt header.pos (s!"the header has {Util.plural header.cells.size "cell" "cells"}, " ++
      s!"the metadata describes {Util.plural real.size "column" "columns"}")
  for (c, col) in header.cells.zip real do
    unless col.anyHeader || col.titles.contains c.text || c.text == col.name do
      invalidAt c.pos (s!"the header cell \"{c.text}\" does not match column {col.number} " ++
        s!"(\"{col.name}\") of the metadata")

def emitRows (t : Table) (data : Array Row) : Parse Unit := do
  let byName : Std.HashMap String Nat :=
    t.columns.foldl (fun m c => m.insert c.name (c.number - 1)) {}
  let width := (t.columns.filter (!·.virtual)).size
  for (row, k) in data.toList.zipIdx do
    if row.cells.size != width then
      invalidAt row.pos (s!"this row has {Util.plural row.cells.size "cell" "cells"}, " ++
        s!"the metadata describes {Util.plural width "column" "columns"}")
    let values : Array (Option Val) := t.columns.map fun c =>
      if c.virtual then none else cellValue c row.cells[c.number - 1]!.text
    let mut rowSubject : Option Node := none
    for c in t.columns do
      if t.suppress || c.suppress then continue
      let lookup (name : String) : Option Val := match name with
        | "_row" => some (.str (toString (k + 1)))
        | "_sourceRow" => some (.str (toString row.source))
        | "_column" => some (.str (toString c.number))
        | "_sourceColumn" => if c.virtual then none else some (.str (toString c.number))
        | "_name" => some (.str (JsonLd.percentDecode c.name))
        | n => (byName.get? n).bind (values[·]!)
      let iriOf (template : Template) : Node := .iri ⟨toIri t.url (expand template lookup)⟩
      let subject ← match c.aboutUrl, rowSubject with
        | some a, _ => pure (iriOf a)
        | none, some s => pure s
        | none, none => freshBlank
      if c.aboutUrl.isNone then rowSubject := some subject
      let predicate : IRI := ⟨toIri t.url (expand (c.propertyUrl.getD nameProperty) lookup)⟩
      let objects : Array Rdf.Term ← match c.virtual, values[c.number - 1]!, c.valueUrl with
        | true, _, some v => pure #[.node (iriOf v)]
        | true, _, none | false, none, _ => pure #[]
        | false, some (.str s), some v => do
          match ← marker s with
          | some m => pure #[m]
          | none => pure #[.node (iriOf v)]
        | false, some (.str s), none => do pure #[← item c iriOf row.cells[c.number - 1]!.pos s]
        | false, some (.list _), some v => pure #[.node (iriOf v)]
        | false, some (.list items), none => do
          let terms ← items.toArray.mapM (item c iriOf row.cells[c.number - 1]!.pos)
          if c.ordered then pure #[.node (← collectionList terms)] else pure terms
      for o in objects do emit subject predicate o

def tableFor (csvIri metaPath metaIri : String) (metadata : ByteArray) :
    Warned (Except SyntaxError (Option Table)) :=
  match Json.parse metaPath metadata with
  | .error e => { result := .error e }
  | .ok json =>
    runParse (describe metaIri csvIri json)
      { src := metadata, path := metaPath, file := 0, base := metaIri, graphs := false }

def quads (file : Nat) (csvPath csvIri : String) (csv : ByteArray) (table : Table) :
    Warned (Except SyntaxError (Array Quad)) :=
  let act : Parse Unit := do
    let all ← rows table.dialect
    let (header, data) :=
      if table.dialect.header then (all[0]?, all.extract 1 all.size) else (none, all)
    if let some h := header then checkHeader table h
    emitRows table data
  runReader act false file csvPath csvIri csv

end Leanonia.Csvw
