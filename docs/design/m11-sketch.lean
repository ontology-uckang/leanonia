import Leanonia

namespace M11Sketch
open Leanonia Rdf

def acrossFiles : List String :=
  let doc := "{\n  \"a\": 1,\n  \"b\": 2\n}".toUTF8
  let context := "{\n\n  \"@vocub\": 1\n}".toUTF8
  let act : Parse Unit := do
    warnAt 4 "a" "first"
    within "context.jsonld" context (warnAt 5 "@vocub" "in the context")
    warnAt 14 "b" "second"
    warnAt 14 "a" "repeated"
  let r := runParse act { src := doc, path := "doc.jsonld", file := 1, base := "", graphs := true }
  (byPosition r.warnings).toList.map Warning.show

#guard acrossFiles == [
  "doc.jsonld:2:3: warning: first",
  "doc.jsonld:3:3: warning: second",
  "context.jsonld:3:3: warning: in the context"]

def withoutZone (s : String) : String :=
  if s.endsWith "Z" then (s.dropEnd 1).toString
  else match (s.takeEnd 6).toString.toList with
    | [sign, h1, h2, ':', m1, m2] =>
      match Lexical.natOf [h1, h2], Lexical.natOf [m1, m2] with
      | some h, some m =>
        if (sign == '+' || sign == '-') && (h < 14 && m < 60 || h == 14 && m == 0) then
          (s.dropEnd 6).toString
        else s
      | _, _ => s
    | _ => s

def isDouble (s : String) : Bool :=
  ["INF", "+INF", "-INF", "NaN"].contains s ||
    match s.splitOn "e", s.splitOn "E" with
    | [m, e], [_] | [_], [m, e] =>
      (Lexical.parseDecimal m).isSome && (Lexical.parseInteger e).isSome
    | [m], [_] => (Lexical.parseDecimal m).isSome
    | _, _ => false

def wellFormed (datatype : IRI) (s : String) : Bool :=
  if datatype == xsd "double" || datatype == xsd "float" then isDouble s
  else if datatype == xsd "date" then
    ((Lexical.parseDate (withoutZone s)).filter Date.valid).isSome
  else match Lexical.datatypes.find? (fun (name, _) => xsd name == datatype) with
    | some (_, read) => (read s).isSome
    | none => true

#guard wellFormed (xsd "integer") "+3" && !wellFormed (xsd "integer") "twelve"
#guard !wellFormed (xsd "integer") "1.0" && wellFormed (xsd "decimal") ".5"
#guard !wellFormed (xsd "decimal") "." && !wellFormed (xsd "boolean") "TRUE"
#guard wellFormed (xsd "double") "INF" && wellFormed (xsd "double") "+INF"
#guard wellFormed (xsd "double") "NaN" && wellFormed (xsd "double") "1.5E3"
#guard wellFormed (xsd "double") "1E1001" && wellFormed (xsd "float") ".5e-2"
#guard !wellFormed (xsd "double") "e5" && !wellFormed (xsd "double") "abc"
#guard !wellFormed (xsd "double") "1e5E3" && !wellFormed (xsd "double") "1,5"
#guard wellFormed (xsd "date") "2026-01-01" && wellFormed (xsd "date") "2026-01-01Z"
#guard wellFormed (xsd "date") "2026-01-01+09:00" && wellFormed (xsd "date") "2026-01-01-14:00"
#guard !wellFormed (xsd "date") "2026-01-01+15:00" && !wellFormed (xsd "date") "2026-02-30"
#guard wellFormed (xsd "dateTime") "garbage" && wellFormed (xsd "string") "anything"

def cellTerm (datatype base : IRI) (lang : Option String) (s : String) : Term :=
  if !wellFormed base s then .typed s (xsd "string")
  else match lang with
    | some l => if datatype == xsd "string" then .lang s l else .typed s datatype
    | none => .typed s datatype

#guard (cellTerm (xsd "integer") (xsd "integer") none "twelve").nquads == "\"twelve\""
#guard (cellTerm (xsd "integer") (xsd "integer") (some "en") "twelve").nquads == "\"twelve\""
#guard (cellTerm (xsd "integer") (xsd "integer") none "7").nquads ==
  "\"7\"^^<http://www.w3.org/2001/XMLSchema#integer>"
#guard (cellTerm ⟨"http://example.org/Count"⟩ (xsd "integer") none "5").nquads ==
  "\"5\"^^<http://example.org/Count>"
#guard (cellTerm (xsd "string") (xsd "string") (some "en") "seal leak").nquads ==
  "\"seal leak\"@en"

inductive Key where
  | keyword (k : String)
  | property (iri : String) (d : JsonLd.Definition)
  | nullTerm
  | dropped (reason : String)

def expandKey (ctx : JsonLd.Context) (key : String) : Key :=
  match JsonLd.expandIri ctx key true false, ctx.terms.get? key with
  | none, some _ => .nullTerm
  | none, none => .dropped s!"it has the form of a keyword, and JSON-LD has no keyword {key}"
  | some i, d =>
    if JsonLd.isKeyword i then .keyword i
    else if i.contains ':' then .property i (d.getD { iri := some i })
    else .dropped "it does not expand to an IRI (define it in the context or set @vocab)"

def emitsTriples : Key → Bool
  | .property i _ => hasScheme i
  | _ => false

def Key.label : Key → String
  | .keyword k => s!"keyword {k}"
  | .property i _ => s!"property {i}"
  | .nullTerm => "null term"
  | .dropped reason => s!"dropped: {reason}"

def contextOf (terms : List (String × Option String)) (vocab : Option String := none) :
    JsonLd.Context :=
  { terms := terms.foldl (fun m (k, i) => m.insert k { iri := i }) {}, vocab }

#guard (expandKey (contextOf []) "@id").label == "keyword @id"
#guard (expandKey (contextOf [("type", some "@type")]) "type").label == "keyword @type"
#guard (expandKey (contextOf [("comment", none)]) "comment").label == "null term"
#guard (expandKey (contextOf []) "@comment").label ==
  "dropped: it has the form of a keyword, and JSON-LD has no keyword @comment"
#guard (expandKey (contextOf []) "temprature").label ==
  "dropped: it does not expand to an IRI (define it in the context or set @vocab)"
#guard (expandKey (contextOf [] (some "http://example.org/v#")) "p").label ==
  "property http://example.org/v#p"
#guard (expandKey (contextOf []) "exx:p").label == "property exx:p"
#guard emitsTriples (expandKey (contextOf []) "exx:p")
#guard (expandKey (contextOf [] (some "_:v")) "p").label == "property _:vp"
#guard !emitsTriples (expandKey (contextOf [] (some "_:v")) "p")
#guard (expandKey (contextOf [("p", some "_:b")]) "p").label == "property _:b"
#guard (expandKey (contextOf []) "a/b:c").label == "property a/b:c"
#guard !emitsTriples (expandKey (contextOf []) "a/b:c")
#guard !emitsTriples (expandKey (contextOf [("p", some "_:b")]) "p")

def checkKeys (fs : Csvw.Fields) (allowed unsupported : List String) (what : String) :
    Parse Unit := do
  for (k, p, _) in fs do
    if unsupported.contains k then unsupportedAt p s!"the property \"{k}\" in {what}"
    unless allowed.contains k || Csvw.inheritedKeys.contains k || k.contains ':' do
      warnAt p k s!"ignored the property \"{k}\" in {what}: CSVW does not define it there"

def tableKeys : List String :=
  ["@context", "@id", "@type", "url", "tableSchema", "dialect", "notes", "suppressOutput",
   "tableDirection"]

def schemaKeys : List String := ["@id", "@type", "columns", "primaryKey", "rowTitles"]

def columnKeys : List String := ["@id", "@type", "name", "titles", "virtual", "suppressOutput"]

def metadata : String := r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "note": "x", "dc:title": "T",
  "tableSchema": {"columns": [{"name": "a", "titel": "a"}, {"name": "b", "titel": "b"}]}}"#

def warningsOf (act : Parse Unit) : List String :=
  let r := runParse act
    { src := metadata.toUTF8, path := "t.csv-metadata.json", file := 0, base := "",
      graphs := false }
  (byPosition r.warnings).toList.map Warning.show ++ match r.result with
    | .ok _ => []
    | .error e => [e.show]

def checkAll : Parse Unit := do
  let .ok (.obj _ top) := Json.parse "t.csv-metadata.json" metadata.toUTF8 | pure ()
  checkKeys top tableKeys ["transformations"] "a table"
  let some (.obj _ schema) := Json.get? top "tableSchema" | pure ()
  checkKeys schema schemaKeys ["foreignKeys"] "a table schema"
  let some (.arr _ cols) := Json.get? schema "columns" | pure ()
  for c in cols do
    if let .obj _ fs := c then checkKeys fs columnKeys [] "a column"

#guard warningsOf checkAll == [
  "t.csv-metadata.json:2:3: warning: ignored the property \"note\" in a table: " ++
    "CSVW does not define it there",
  "t.csv-metadata.json:3:45: warning: ignored the property \"titel\" in a column: " ++
    "CSVW does not define it there"]

#guard warningsOf (do
    let .ok (.obj _ top) := Json.parse "m" r#"{"transformations": []}"#.toUTF8 | pure ()
    checkKeys top tableKeys ["transformations"] "a table") ==
  ["t.csv-metadata.json:1:2: not supported: the property \"transformations\" in a table"]

end M11Sketch
