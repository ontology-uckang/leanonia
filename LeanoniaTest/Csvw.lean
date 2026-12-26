import Leanonia
import LeanoniaTest.Rdf

namespace LeanoniaTest.Csvw
open Leanonia

def convert (csv metadata : String) (render : Rdf.Quad → String := Rdf.Quad.nquads) :
    List String :=
  let described := Csvw.tableFor "http://example.org/t.csv" "t.csv-metadata.json"
    "http://example.org/t.csv-metadata.json" metadata.toUTF8
  (Rdf.byPosition described.warnings).toList.map Rdf.Warning.show ++ match described.result with
  | .error e => [e.show]
  | .ok none => ["the metadata does not describe t.csv"]
  | .ok (some table) =>
    let r := Csvw.quads 1 "t.csv" "http://example.org/t.csv" csv.toUTF8 table
    r.warnings.toList.map Rdf.Warning.show ++ match r.result with
      | .ok qs => qs.toList.map render
      | .error e => [e.show]

def failure (place label message : String) : List String := [s!"{place}: {label}: {message}"]

def ignored (place key what : String) : String :=
  s!"{place}: warning: ignored the property \"{key}\" in {what}: CSVW does not define it there"

def notValid (place cell base column : String) : String :=
  s!"{place}: warning: read the cell \"{cell}\" as a string: it is not a valid {base} " ++
    s!"(column \"{column}\")"

def replaced (place key what shown reason : String) : String :=
  s!"{place}: warning: read the property \"{key}\" in {what} as {shown}: {reason}"

def absent (place key what reason : String) : String :=
  s!"{place}: warning: ignored the property \"{key}\" in {what}: {reason}"

def dropped (place key what reason : String) : String :=
  s!"{place}: warning: ignored an item of the property \"{key}\" in {what}: {reason}"

def notBool (found : String) : String := s!"it must be true or false, found {found}"
def m (at_ : String) : String := s!"t.csv-metadata.json:{at_}"

def ex (s : String) : String := s!"<http://example.org/{s}>"
def lit (s : String) : String := s!"\"{s}\""
def typed (lexical datatype : String) : String :=
  s!"\"{lexical}\"^^<http://www.w3.org/2001/XMLSchema#{datatype}>"
def rdf (s : String) : String := s!"<http://www.w3.org/1999/02/22-rdf-syntax-ns#{s}>"
def hrdf (s : String) : String := s!"<http://example.org/hrdf-core#{s}>"
def qudt (s : String) : String := s!"<http://qudt.org/schema/qudt/{s}>"
def unit (s : String) : String := s!"<http://qudt.org/vocab/unit/{s}>"
def quad (s p o : String) : String := s!"{s} {p} {o} ."
def idLine : String := quad "_:f1-0" (ex "t.csv#id") (lit "1")

#guard Import.Format.ofPath "data/hazards.csv" == some .csvw
#guard Import.Format.ofPath "data/HAZARDS.CSV" == some .csvw
#guard Import.metadataPaths "examples/plant/x.csv" ==
  ["examples/plant/x.csv-metadata.json", "examples/plant/csv-metadata.json"]
#guard Import.metadataPaths "x.csv" == ["x.csv-metadata.json", "csv-metadata.json"]
#guard Import.metadataPaths "/data.csv" == ["/data.csv-metadata.json", "/csv-metadata.json"]
#guard !System.Platform.isWindows ||
  Import.metadataPaths "C:\\data.csv" == ["C:\\data.csv-metadata.json", "C:\\csv-metadata.json"]

#guard (convert "code,name,parts,note\nP 1,Press,a b c,n/a\nP 2,Pump,,hello\n" r#"{
  "@context": ["http://www.w3.org/ns/csvw", {"@language": "en"}],
  "url": "t.csv",
  "tableSchema": {
    "aboutUrl": "http://example.org/{code}",
    "columns": [
      {"name": "code", "titles": "code", "propertyUrl": "http://example.org/q{?code,_row}"},
      {"name": "name", "titles": "name", "lang": "en", "propertyUrl": "schema:name"},
      {"name": "parts", "titles": "parts", "separator": " ", "ordered": true,
       "propertyUrl": "http://example.org/parts",
       "valueUrl": "http://example.org/kit{/parts*}"},
      {"name": "note", "titles": "note", "null": "n/a"},
      {"virtual": true, "propertyUrl": "http://example.org/row{#_row}",
       "valueUrl": "http://example.org/{_name}/{+code}"}]}}"#).isPerm [
  quad (ex "P%201") (ex "q?code=P%201&_row=1") (lit "P 1"),
  quad (ex "P%201") "<http://schema.org/name>" "\"Press\"@en",
  quad (ex "P%201") (ex "parts") (ex "kit/a/b/c"),
  quad (ex "P%201") (ex "row#1") (ex "_col.5/P%201"),
  quad (ex "P%202") (ex "q?code=P%202&_row=2") (lit "P 2"),
  quad (ex "P%202") "<http://schema.org/name>" "\"Pump\"@en",
  quad (ex "P%202") (ex "t.csv#note") (lit "hello"),
  quad (ex "P%202") (ex "row#2") (ex "_col.5/P%202")]

#guard (convert "id,tags,steps\nx1,red;blue,mix;heat;cool\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "tags", "separator": ";", "propertyUrl": "http://example.org/tag"},
    {"name": "steps", "separator": ";", "ordered": true,
     "propertyUrl": "http://example.org/steps"}]}}"#).isPerm [
  quad (ex "x1") (ex "tag") (lit "red"),
  quad (ex "x1") (ex "tag") (lit "blue"),
  quad "_:f1-0" (rdf "first") (lit "mix"),
  quad "_:f1-0" (rdf "rest") "_:f1-1",
  quad "_:f1-1" (rdf "first") (lit "heat"),
  quad "_:f1-1" (rdf "rest") "_:f1-2",
  quad "_:f1-2" (rdf "first") (lit "cool"),
  quad "_:f1-2" (rdf "rest") (rdf "nil"),
  quad (ex "x1") (ex "steps") "_:f1-0"]

#guard (convert "id,tags\nx1,red; - ;blue\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "tags", "separator": ";", "null": "-",
     "propertyUrl": "http://example.org/tag"}]}}"#).isPerm [
  quad (ex "x1") (ex "tag") (lit "red"),
  quad (ex "x1") (ex "tag") (lit "blue")]

#guard (convert "id,temp\na1,85.0\na2,\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "temp", "datatype": "decimal", "aboutUrl": "http://example.org/{id}-temp",
     "propertyUrl": "http://qudt.org/schema/qudt/numericValue"},
    {"virtual": true, "aboutUrl": "http://example.org/{id}",
     "propertyUrl": "http://example.org/plant#temperature",
     "valueUrl": "http://example.org/{id}-temp"},
    {"virtual": true, "aboutUrl": "http://example.org/{id}-temp",
     "propertyUrl": "http://qudt.org/schema/qudt/unit",
     "valueUrl": "http://qudt.org/vocab/unit/DEG_C"}]}}"#).isPerm [
  quad (ex "a1-temp") (qudt "numericValue") (typed "85.0" "decimal"),
  quad (ex "a1") (ex "plant#temperature") (ex "a1-temp"),
  quad (ex "a1-temp") (qudt "unit") (unit "DEG_C"),
  quad (ex "a2") (ex "plant#temperature") (ex "a2-temp"),
  quad (ex "a2-temp") (qudt "unit") (unit "DEG_C")]

def textTable (dialect : String := "{}") : String :=
  r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv", "dialect": "# ++ dialect ++ r#",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "titles": "id", "suppressOutput": true},
    {"name": "text", "titles": "text", "propertyUrl": "http://example.org/text"}]}}"#

def textLine (id value : String) : String := quad (ex id) (ex "text") (lit value)

#guard convert "id,text\r\n1,\"a \"\"quoted\"\" word\"\r\n2,\"two\r\nlines\"\r\n3,\"x,y\"\r\n"
    textTable == [
  r#"<http://example.org/1> <http://example.org/text> "a \"quoted\" word" ."#,
  r#"<http://example.org/2> <http://example.org/text> "two\r\nlines" ."#,
  textLine "3" "x,y"]
#guard convert "id,text\n1,\"two\nlines\"\n2,\n3,last" textTable == [
  r#"<http://example.org/1> <http://example.org/text> "two\nlines" ."#,
  textLine "3" "last"]
#guard convert "id,text\r\n1,a\r\n2,\r\n" textTable == [textLine "1" "a"]
#guard convert "﻿id,text\n1,a\n" textTable == [textLine "1" "a"]
#guard convert "﻿id,txt\n1,a\n" textTable == failure "t.csv:1:4" "error"
  "the header cell \"txt\" does not match column 2 (\"text\") of the metadata"
#guard convert "id,text\n1,  padded  \n2,\"  quoted  \"\n" textTable ==
  [textLine "1" "padded", textLine "2" "  quoted  "]
#guard convert "id,text\n1,  padded  \n" (textTable r#"{"trim": false}"#) ==
  [textLine "1" "  padded  "]
#guard convert "id;text\n1;a,b\n" (textTable r#"{"delimiter": ";"}"#) == [textLine "1" "a,b"]
#guard convert "id\ttext\n1\ta b\n" (textTable r#"{"delimiter": "\t"}"#) == [textLine "1" "a b"]
#guard convert "# a note\nid,text\n# another note\n1,a\n" textTable == [textLine "1" "a"]
#guard convert "// a note\nid,text\n#1,a\n" (textTable r#"{"commentPrefix": "//"}"#) ==
  [textLine "%231" "a"]
#guard convert "exported 2026-12-14\nline 3, press 1\nid,text\n1,a\n"
  (textTable r#"{"skipRows": 2}"#) == [textLine "1" "a"]
#guard convert "1,a\n2,b\n" (textTable r#"{"headerRowCount": 0}"#) ==
  [textLine "1" "a", textLine "2" "b"]
#guard convert "id,text\n" (textTable r#"{"header": false}"#) == [textLine "id" "text"]
#guard convert "id,text\n1,\"open\n2,b\n" textTable == failure "t.csv:2:3" "syntax error"
  "unterminated quoted cell: the quote that opens here is never closed"
#guard convert "id,text\n1,\"a\"b\n" textTable == failure "t.csv:2:6" "syntax error"
  "expected ',' or the end of the line after a quoted cell, found b"
#guard convert "id,text\n1,a,extra\n" textTable ==
  failure "t.csv:2:1" "error" "this row has 3 cells, the metadata describes 2 columns"
#guard convert "id,text,more\n1,a\n" textTable ==
  failure "t.csv:1:1" "error" "the header has 3 cells, the metadata describes 2 columns"

def threeColumns : String := r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "a"}, {"name": "b"}, {"name": "c"}]}}"#

#guard convert "a,b,c\n1,2\n" threeColumns ==
  failure "t.csv:2:1" "error" "this row has 2 cells, the metadata describes 3 columns"

def oneColumn : String := r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}]}}"#

#guard convert "id,text\n1\n" textTable ==
  failure "t.csv:2:1" "error" "this row has 1 cell, the metadata describes 2 columns"
#guard convert "id\n1\n" textTable ==
  failure "t.csv:1:1" "error" "the header has 1 cell, the metadata describes 2 columns"
#guard convert "id\n1,2\n" oneColumn ==
  failure "t.csv:2:1" "error" "this row has 2 cells, the metadata describes 1 column"
#guard convert "id,text\n1\n" oneColumn ==
  failure "t.csv:1:1" "error" "the header has 2 cells, the metadata describes 1 column"

def rowTable : String := r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"virtual": true, "propertyUrl": "http://example.org/at",
     "valueUrl": "http://example.org/row/{_row}/source/{_sourceRow}"}]}}"#

#guard convert "id\n\na\n\r\nb\n\n" rowTable ==
  [quad (ex "a") (ex "at") (ex "row/1/source/3"), quad (ex "b") (ex "at") (ex "row/2/source/5")]

#guard convert "Identifier,비고\n1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "titles": ["ID", "Identifier"], "suppressOutput": true},
    {"name": "note", "titles": {"en": "Note", "ko": "비고"},
     "propertyUrl": "http://example.org/text"}]}}"# == [textLine "1" "a"]
#guard convert "id,note\n1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "titles": ["ID", "Identifier"], "suppressOutput": true},
    {"name": "note", "titles": {"en": "Note", "ko": "비고"},
     "propertyUrl": "http://example.org/text"}]}}"# == [textLine "1" "a"]
#guard convert "id,temperature\na1,85.0\n"
  r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp", "titles": "temp"}]}}"# ==
  failure "t.csv:1:4" "error"
    "the header cell \"temperature\" does not match column 2 (\"temp\") of the metadata"
#guard convert "id,anything\nx1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"propertyUrl": "http://example.org/text"}]}}"# == [textLine "x1" "a"]

#guard convert "id,text\n1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "tables": [
    {"url": "other.csv", "tableSchema": {"columns": [{"name": "x"}]}},
    {"url": "./t.csv", "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
      {"name": "id", "suppressOutput": true},
      {"name": "text", "propertyUrl": "http://example.org/text"}]}}]}"# == [textLine "1" "a"]
#guard convert "id,text\n1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "tables": [{"url": "other.csv", "tableSchema": {"columns": [{"name": "x"}]}}]}"# ==
  ["the metadata does not describe t.csv"]
#guard convert "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "other.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp"}]}}"# ==
  ["the metadata does not describe t.csv"]
#guard convert "id,text\n1,a\n" r#"{
  "@context": ["http://www.w3.org/ns/csvw", {"@base": "http://example.org/sub/"}],
  "url": "../t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "text", "propertyUrl": "http://example.org/text"}]}}"# == [textLine "1" "a"]

#guard (convert "id;a;b;c\nk1;-;2.50;2026-12-14\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "aboutUrl": "http://example.org/{id}", "null": "-", "datatype": "boolean",
  "propertyUrl": "http://example.org/group/{_name}", "dialect": {"delimiter": ";"},
  "tables": [{"url": "t.csv", "datatype": "integer", "propertyUrl": "http://example.org/{_name}",
    "tableSchema": {"datatype": "decimal", "columns": [
      {"name": "id", "suppressOutput": true},
      {"name": "a"},
      {"name": "b"},
      {"name": "c", "datatype": "date"}]}}]}"#).isPerm [
  quad (ex "k1") (ex "b") (typed "2.50" "decimal"),
  quad (ex "k1") (ex "c") (typed "2026-12-14" "date")]

#guard (convert ("n,num,when,bin,blob,code,units,label\n" ++
    "12,1.5E3,2026-12-14T08:00:00,QUJD,\"{\"\"a\"\": 1}\",A-1,\" 7 \",\" a \"\n")
  r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/x", "propertyUrl": "http://example.org/{_name}",
    "columns": [
      {"name": "n", "datatype": "integer"},
      {"name": "num", "datatype": "number"},
      {"name": "when", "datatype": "datetime"},
      {"name": "bin", "datatype": "binary"},
      {"name": "blob", "datatype": "json"},
      {"name": "code", "datatype": {"base": "string", "@id": "http://example.org/Code"}},
      {"name": "units", "datatype": {"base": "integer"}},
      {"name": "label", "datatype": {}}]}}"#).isPerm [
  quad (ex "x") (ex "n") (typed "12" "integer"),
  quad (ex "x") (ex "num") (typed "1.5E3" "double"),
  quad (ex "x") (ex "when") (typed "2026-12-14T08:00:00" "dateTime"),
  quad (ex "x") (ex "bin") (typed "QUJD" "base64Binary"),
  quad (ex "x") (ex "blob") r#""{\"a\": 1}"^^<http://www.w3.org/ns/csvw#JSON>"#,
  quad (ex "x") (ex "code") "\"A-1\"^^<http://example.org/Code>",
  quad (ex "x") (ex "units") (typed "7" "integer"),
  quad (ex "x") (ex "label") (lit " a ")]

#guard convert "id,units\na1,twelve\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "units", "datatype": "integer", "propertyUrl": "http://example.org/units"}]}}"# ==
  [notValid "t.csv:2:4" "twelve" "integer" "units", quad (ex "a1") (ex "units") (lit "twelve")]
#guard convert "id,n\na1,\"1\n2\"\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "n", "datatype": "integer", "propertyUrl": "http://example.org/n"}]}}"# ==
  [notValid "t.csv:2:4" "1\\n2" "integer" "n", quad (ex "a1") (ex "n") (lit "1\\n2")]

def valueTable (datatype : String) : String :=
  r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{_row}", "columns": [
    {"name": "v", "datatype": ""# ++ datatype ++ r#"", "propertyUrl": "http://example.org/v"}]}}"#

def readCells (datatype : String) (cells : List String)
    (render : Rdf.Quad → String := Rdf.Quad.nquads) : List String :=
  convert (String.join (("v" :: cells).map (· ++ "\n"))) (valueTable datatype) render

def inRow (k : Nat) (object : String) : String := quad (ex (toString k)) (ex "v") object

#guard readCells "boolean" ["true", "0", "TRUE", "yes"] == [
  notValid "t.csv:4:1" "TRUE" "boolean" "v",
  inRow 1 (typed "true" "boolean"), inRow 2 (typed "0" "boolean"), inRow 3 (lit "TRUE"),
  inRow 4 (lit "yes")]
#guard readCells "integer" ["+3", "-0", "007", "1.0", "twelve"] == [
  notValid "t.csv:5:1" "1.0" "integer" "v",
  inRow 1 (typed "+3" "integer"), inRow 2 (typed "-0" "integer"),
  inRow 3 (typed "007" "integer"), inRow 4 (lit "1.0"), inRow 5 (lit "twelve")]
#guard readCells "decimal" [".5", "5.", "-2.50", ".", "1e3"] == [
  notValid "t.csv:5:1" "." "decimal" "v",
  inRow 1 (typed ".5" "decimal"), inRow 2 (typed "5." "decimal"),
  inRow 3 (typed "-2.50" "decimal"), inRow 4 (lit "."), inRow 5 (lit "1e3")]
#guard readCells "date" ["2026-01-01", "2026-01-01Z", "2026-01-01+09:00", "2026-01-01-14:00",
    "2026-01-01+15:00", "2026-02-30"] == [
  notValid "t.csv:6:1" "2026-01-01+15:00" "date" "v",
  inRow 1 (typed "2026-01-01" "date"), inRow 2 (typed "2026-01-01Z" "date"),
  inRow 3 (typed "2026-01-01+09:00" "date"), inRow 4 (typed "2026-01-01-14:00" "date"),
  inRow 5 (lit "2026-01-01+15:00"), inRow 6 (lit "2026-02-30")]
#guard readCells "number"
    ["INF", "-INF", "+INF", "NaN", "1E1001", ".5e-2", "e5", "abc", "1e5E3"] == [
  notValid "t.csv:8:1" "e5" "number" "v",
  inRow 1 (typed "INF" "double"), inRow 2 (typed "-INF" "double"),
  inRow 3 (typed "+INF" "double"), inRow 4 (typed "NaN" "double"),
  inRow 5 (typed "1E1001" "double"), inRow 6 (typed ".5e-2" "double"),
  inRow 7 (lit "e5"), inRow 8 (lit "abc"), inRow 9 (lit "1e5E3")]
#guard readCells "double" ["1.5E3", "1.5F3"] == [
  notValid "t.csv:3:1" "1.5F3" "double" "v",
  inRow 1 (typed "1.5E3" "double"), inRow 2 (lit "1.5F3")]
#guard readCells "float" ["-.5e+2", "INF", "inf"] == [
  notValid "t.csv:4:1" "inf" "float" "v",
  inRow 1 (typed "-.5e+2" "float"), inRow 2 (typed "INF" "float"), inRow 3 (lit "inf")]
#guard readCells "datetime" ["2026-12-14T08:00:00", "garbage"] ==
  [notValid "t.csv:3:1" "garbage" "datetime" "v",
   inRow 1 (typed "2026-12-14T08:00:00" "dateTime"), inRow 2 (lit "garbage")]

#guard convert "id,count\na1,5\na2,five\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "url": "t.csv", "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "count", "datatype": {"base": "integer", "@id": "http://example.org/Count"},
     "propertyUrl": "http://example.org/count"}]}}"# == [
  notValid "t.csv:3:4" "five" "integer" "count",
  quad (ex "a1") (ex "count") "\"5\"^^<http://example.org/Count>",
  quad (ex "a2") (ex "count") (lit "five")]
#guard convert "id,count\na1,3\na2,twelve\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "url": "t.csv", "tableSchema": {"aboutUrl": "http://example.org/{id}", "lang": "en", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "count", "datatype": "integer", "propertyUrl": "http://example.org/count"}]}}"# == [
  notValid "t.csv:3:4" "twelve" "integer" "count",
  quad (ex "a1") (ex "count") (typed "3" "integer"),
  quad (ex "a2") (ex "count") (lit "twelve")]
#guard convert "id,sizes\na1,1 x 3\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "sizes", "datatype": "integer", "separator": " ",
     "propertyUrl": "http://example.org/size"}]}}"# == [
  notValid "t.csv:2:4" "x" "integer" "sizes",
  quad (ex "a1") (ex "size") (typed "1" "integer"),
  quad (ex "a1") (ex "size") (lit "x"),
  quad (ex "a1") (ex "size") (typed "3" "integer")]
#guard convert "id,temperature\na1,eighty\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "url": "t.csv", "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "temperature", "datatype": "decimal", "propertyUrl": "http://example.org/temperature",
     "http://qudt.org/schema/qudt/unit": {"@id": "http://qudt.org/vocab/unit/DEG_C"}}]}}"# == [
  notValid "t.csv:2:4" "eighty" "decimal" "temperature",
  quad "_:f1-0" (qudt "numericValue") (lit "eighty"),
  quad "_:f1-0" (qudt "unit") (unit "DEG_C"),
  quad (ex "a1") (ex "temperature") "_:f1-0"]
#guard convert "id,count\na1,\na2,4\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "count", "datatype": "integer", "default": "unknown",
     "propertyUrl": "http://example.org/count"}]}}"# == [
  notValid "t.csv:2:4" "unknown" "integer" "count",
  quad (ex "a1") (ex "count") (lit "unknown"),
  quad (ex "a2") (ex "count") (typed "4" "integer")]
#guard convert "id,a,b\n1,x,y\n2,z,5\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "datatype": "integer", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "a", "propertyUrl": "http://example.org/a"},
    {"name": "b", "propertyUrl": "http://example.org/b"}]}}"# == [
  notValid "t.csv:2:3" "x" "integer" "a",
  notValid "t.csv:2:5" "y" "integer" "b",
  quad (ex "1") (ex "a") (lit "x"), quad (ex "1") (ex "b") (lit "y"),
  quad (ex "2") (ex "a") (lit "z"), quad (ex "2") (ex "b") (typed "5" "integer")]
#guard convert "id,count,code,note\n1,hrdf:Unknown,x,y\n2,hrdf:Absent,-,z\n"
  r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "datatype": "integer", "null": "-",
    "columns": [
      {"name": "id", "suppressOutput": true},
      {"name": "count", "propertyUrl": "http://example.org/count"},
      {"name": "code", "propertyUrl": "http://example.org/code",
       "valueUrl": "http://example.org/code/{code}"},
      {"name": "note", "suppressOutput": true}]}}"# == [
  quad "_:f1-0" (rdf "type") (hrdf "Unknown"),
  quad (ex "1") (ex "count") "_:f1-0",
  quad (ex "1") (ex "code") (ex "code/x"),
  quad (ex "2") (ex "count") (hrdf "Absent")]

#guard (convert "id,state\n1,\n2,-\n3,n/a\n4,ok\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "state", "default": "unknown", "null": ["-", "n/a"],
     "propertyUrl": "http://example.org/state"}]}}"#).isPerm [
  quad (ex "1") (ex "state") (lit "unknown"),
  quad (ex "4") (ex "state") (lit "ok")]

#guard (convert "id,name,count\n1,프레스,3\n"
  r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "lang": "ko", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "name", "propertyUrl": "http://example.org/name"},
    {"name": "count", "datatype": "integer", "propertyUrl": "http://example.org/count"}]}}"#
  ).isPerm [
  quad (ex "1") (ex "name") "\"프레스\"@ko",
  quad (ex "1") (ex "count") (typed "3" "integer")]

#guard convert "id,text\n1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "suppressOutput": true,
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id"}, {"name": "text"}]}}"# == []

#guard convert "a,b\n1,x\n2,y\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [
    {"name": "a", "propertyUrl": "http://example.org/a"},
    {"name": "b", "propertyUrl": "http://example.org/b"}]}}"# == [
  quad "_:f1-0" (ex "a") (lit "1"), quad "_:f1-0" (ex "b") (lit "x"),
  quad "_:f1-1" (ex "a") (lit "2"), quad "_:f1-1" (ex "b") (lit "y")]

#guard (convert "id,defect type,note\n1,warping,x\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"titles": "defect type"},
    {"name": "note"}]}}"#).isPerm [
  quad (ex "1") (ex "t.csv#defect%20type") (lit "warping"),
  quad (ex "1") (ex "t.csv#note") (lit "x")]

def rfc6570 (name : String) : Option Csvw.Val :=
  match name with
  | "var" => some (.str "value")
  | "hello" => some (.str "Hello World!")
  | "path" => some (.str "/foo/bar")
  | "empty" => some (.str "")
  | "x" => some (.str "1024")
  | "y" => some (.str "768")
  | "list" => some (.list ["red", "green", "blue"])
  | "word" => some (.str "café")
  | _ => none

def expands (template : String) : String :=
  match Csvw.parseTemplate template.toList "" #[] with
  | .ok t => Csvw.expand t rfc6570
  | .error e => "error: " ++ e

#guard expands "{var}" == "value"
#guard expands "{hello}" == "Hello%20World%21"
#guard expands "{word}" == "caf%C3%A9"
#guard expands "{+hello}" == "Hello%20World!"
#guard expands "{+path}/here" == "/foo/bar/here"
#guard expands "{#var}" == "#value"
#guard expands "{#hello}" == "#Hello%20World!"
#guard expands "X{.var}" == "X.value"
#guard expands "{/var,x}/here" == "/value/1024/here"
#guard expands "{;x,y,empty}" == ";x=1024;y=768;empty"
#guard expands "{?x,y,empty}" == "?x=1024&y=768&empty="
#guard expands "?fixed=yes{&x}" == "?fixed=yes&x=1024"
#guard expands "{var:3}" == "val"
#guard expands "{var:30}" == "value"
#guard expands "{list}" == "red,green,blue"
#guard expands "{list*}" == "red,green,blue"
#guard expands "{/list*,path:4}" == "/red/green/blue/%2Ffoo"
#guard expands "{;list}" == ";list=red,green,blue"
#guard expands "{;list*}" == ";list=red;list=green;list=blue"
#guard expands "{?list*}" == "?list=red&list=green&list=blue"
#guard expands "{&list*}" == "&list=red&list=green&list=blue"
#guard expands "{.list*}" == ".red.green.blue"
#guard expands "{#list*}" == "#red,green,blue"
#guard expands "{x,undef,y}" == "1024,768"
#guard expands "{?undef}" == ""
#guard expands "{id" == "error: a '{' is never closed"
#guard expands "id}" == "error: a '}' has no '{'"
#guard expands "{var:0}" == "error: bad prefix length in var:0"
#guard expands "{a b}" == "error: bad variable name \"a b\""
#guard expands "{=x}" == "error: bad variable name \"=x\""
#guard expands "{a..b}" == "error: bad variable name \"a..b\""

#guard (convert "# comment\nid,unit price\na,9.5\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"titles": "unit price", "propertyUrl": "schema:price",
     "valueUrl": "http://example.org/{_name}/{unit%20price}/{_sourceColumn}"},
    {"virtual": true, "propertyUrl": "dcterms:source",
     "valueUrl": "http://example.org/{_row}/{_sourceRow}/{_column}/{_sourceColumn}/{_name}"},
    {"virtual": true, "propertyUrl": "rdf:type", "valueUrl": "skos:Concept"},
    {"virtual": true, "propertyUrl": "ex:p", "valueUrl": "foaf:Agent"}]}}"#).isPerm [
  quad (ex "a") "<http://schema.org/price>" (ex "unit%20price/9.5/2"),
  quad (ex "a") "<http://purl.org/dc/terms/source>" (ex "1/3/3//_col.3"),
  quad (ex "a") (rdf "type") "<http://www.w3.org/2004/02/skos/core#Concept>",
  quad (ex "a") "<ex:p>" "<http://xmlns.com/foaf/0.1/Agent>"]

#guard (convert ("id,temperature,unit,vibration,void\n" ++
    "a1,85.0,DEG_C,hrdf:Absent,\n" ++
    "a2,http://example.org/hrdf-core#Absent,DEG_F,hrdf:Unknown,reading_2\n" ++
    "a3,hrdf:Unknown,DEG_C,http://example.org/hrdf-core#Unknown,hrdf:Absent\n" ++
    "a4,,DEG_C,hrdf:Void,\n") r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "temperature", "datatype": "decimal", "propertyUrl": "http://example.org/temperature",
     "http://qudt.org/schema/qudt/unit": {"@id": "http://qudt.org/vocab/unit/{unit}"}},
    {"name": "unit", "suppressOutput": true},
    {"name": "vibration", "propertyUrl": "http://example.org/vibration"},
    {"name": "void", "propertyUrl": "http://example.org/vibration",
     "valueUrl": "http://example.org/{void}"}]}}"#).isPerm [
  quad "_:f1-0" (qudt "numericValue") (typed "85.0" "decimal"),
  quad "_:f1-0" (qudt "unit") (unit "DEG_C"),
  quad (ex "a1") (ex "temperature") "_:f1-0",
  quad (ex "a1") (ex "vibration") (hrdf "Absent"),
  quad (ex "a2") (ex "temperature") (hrdf "Absent"),
  quad "_:f1-1" (rdf "type") (hrdf "Unknown"),
  quad (ex "a2") (ex "vibration") "_:f1-1",
  quad (ex "a2") (ex "vibration") (ex "reading_2"),
  quad "_:f1-2" (rdf "type") (hrdf "Unknown"),
  quad (ex "a3") (ex "temperature") "_:f1-2",
  quad "_:f1-3" (rdf "type") (hrdf "Unknown"),
  quad (ex "a3") (ex "vibration") "_:f1-3",
  quad (ex "a3") (ex "vibration") (hrdf "Absent"),
  quad (ex "a4") (ex "vibration") (lit "hrdf:Void")]

#guard convert "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp", "datatype": "decimals"}]}}"# == [
  absent (m "2:76") "datatype" "a column" "\"decimals\" is not a built-in datatype",
  quad "_:f1-0" (ex "t.csv#id") (lit "a1"), quad "_:f1-0" (ex "t.csv#temp") (lit "85.0")]
#guard convert "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "titel": "id"}, {"name": "temp"}]}}"# == [
  ignored "t.csv-metadata.json:2:46" "titel" "a column",
  quad "_:f1-0" (ex "t.csv#id") (lit "a1"), quad "_:f1-0" (ex "t.csv#temp") (lit "85.0")]
#guard convert "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id",
    "columns": [{"name": "id"}, {"name": "temp"}]}}"# ==
  failure "t.csv-metadata.json:2:31" "error"
    "invalid URI template \"http://example.org/{id\": a '{' is never closed"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableschema": {"columns": [{"name": "id"}]}}"# ==
  ignored "t.csv-metadata.json:2:3" "tableschema" "a table" ::
    failure "t.csv-metadata.json:1:1" "error" "the table has no tableSchema"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"column": [{"name": "id"}]}}"# ==
  ignored "t.csv-metadata.json:2:19" "column" "a table schema" ::
    failure "t.csv-metadata.json:1:1" "error" "the table schema has no columns"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "comment": "x",
  "tables": [{"url": "t.csv", "tableSchema": {"columns": [{"name": "id"}]}}]}"# ==
  [ignored "t.csv-metadata.json:1:43" "comment" "a table group", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"delimeter": ";"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  [ignored "t.csv-metadata.json:2:15" "delimeter" "a dialect", idLine]

#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw",
  "title": "T", "dc:title": "T",
  "tables": [{"url": "t.csv", "tableSchema": {"columns": [{"name": "id"}]}}]}"# ==
  [ignored "t.csv-metadata.json:2:3" "title" "a table group", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "title": "T", "dc:title": "T", "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  [ignored "t.csv-metadata.json:2:3" "title" "a table", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"title": "T", "dc:title": "T", "columns": [{"name": "id"}]}}"# ==
  [ignored "t.csv-metadata.json:2:19" "title" "a table schema", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "title": "T", "dc:title": "T"}]}}"# ==
  [ignored "t.csv-metadata.json:2:46" "title" "a column", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"title": "T", "dc:title": "T"}, "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  ignored "t.csv-metadata.json:2:15" "title" "a dialect",
  ignored "t.csv-metadata.json:2:29" "dc:title" "a dialect", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [
    {"name": "id", "datatype": {"base": "integer", "title": "T", "dc:title": "T"}}]}}"# == [
  ignored "t.csv-metadata.json:3:52" "title" "a datatype",
  quad "_:f1-0" (ex "t.csv#id") (typed "1" "integer")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "transformations": []}]}}"# ==
  [ignored "t.csv-metadata.json:2:46" "transformations" "a column", idLine]
#guard convert "a,b\n1,2\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "a", "titel": "a"}, {"name": "b", "titel": "b"}]}}"# == [
  ignored "t.csv-metadata.json:2:45" "titel" "a column",
  quad "_:f1-0" (ex "t.csv#a") (lit "1"), quad "_:f1-0" (ex "t.csv#b") (lit "2")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "ur": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  ignored "t.csv-metadata.json:1:43" "ur" "a table" ::
    failure "t.csv-metadata.json:1:1" "error" "the table has no url"

#guard convert "id\n1\n" r#"{"url": "t.csv", "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure "t.csv-metadata.json:1:1" "error"
    "CSVW metadata needs \"@context\": \"http://www.w3.org/ns/csvw\""
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",}"# ==
  failure "t.csv-metadata.json:1:58" "syntax error" "expected a key in double quotes, found '}'"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"virtual": true, "valueUrl": "x"}, {"name": "id"}]}}"# ==
  failure "t.csv-metadata.json:2:67" "error"
    "a column that is not virtual must come before the virtual columns"
#guard convert "c\nx\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "c", "datatype": {"@id": "code"}}]}}"# ==
  failure "t.csv-metadata.json:2:65" "error" "the @id of a datatype must be an absolute IRI"
#guard convert "t\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "t", "http://qudt.org/schema/qudt/unit": "DEG_C"}]}}"# ==
  failure "t.csv-metadata.json:2:81" "error"
    "write the unit as {\"@id\": \"<unit IRI or URI template>\"}"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "required": "yes"}]}}"# ==
  [replaced (m "2:58") "required" "a column" "false" (notBool "\"yes\""), idLine]

#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "transformations": [], "tableSchema": {"columns": [{"name": "id"}]}}"# == [
  absent (m "2:3") "transformations" "a table" "leanonia does not apply transformations", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "tables": [
  {"url": "other.csv", "transformations": [], "title": "T",
   "tableSchema": {"columns": [{"name": "x"}]}},
  {"url": "t.csv", "tableSchema": {"columns": [{"name": "id"}]}}]}"# == [idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}], "foreignKeys": []}}"# == [
  absent (m "2:48") "foreignKeys" "a table schema" "leanonia does not check foreign keys", idLine]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": "schema.json"}"# ==
  failure "t.csv-metadata.json:2:18" "not supported"
    "a tableSchema given by URL; write the schema inline"
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"encoding": "latin1"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure "t.csv-metadata.json:2:27" "not supported" "the encoding \"latin1\"; leanonia reads utf-8"
#guard convert "n\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "n", "datatype": {"base": "integer", "minimum": 0}}]}}"# == [
  absent (m "2:77") "minimum" "a datatype" "leanonia does not check datatype constraints",
  quad "_:f1-0" (ex "t.csv#n") (typed "1" "integer")]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"quoteChar": "'"}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure "t.csv-metadata.json:2:28" "not supported"
    "this value of the dialect property \"quoteChar\""
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"headerRowCount": 2}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure "t.csv-metadata.json:2:33" "not supported"
    "this value of the dialect property \"headerRowCount\""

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
#guard [".x", "a..b", "a%zz"].all fun name =>
  convert "id\n1\n" (r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": ""# ++ name ++ r#"", "titles": "id"}]}}"#) == [
    absent (m "2:40") "name" "a column" s!"\"{name}\" is not a URI template variable name",
    idLine]
#guard convert "a.b,a%20b\n1,2\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/x", "columns": [
    {"name": "a.b"}, {"name": "a%20b"}]}}"# == [
  quad (ex "x") (ex "t.csv#a.b") (lit "1"), quad (ex "x") (ex "t.csv#a%20b") (lit "2")]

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
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"primaryKey": [], "rowTitles": [], "columns": [{"name": "id"}]}}"# == [
  absent (m "2:33") "primaryKey" "a table schema" "an empty array names no column",
  absent (m "2:50") "rowTitles" "a table schema" "an empty array names no column",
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
#guard [r#"{"headerRowCount": 1, "header": false}"#,
    r#"{"header": false, "headerRowCount": 1}"#].all fun dialect =>
  convert "id,text\n1,a\n" (textTable dialect) == [textLine "1" "a"]
#guard convert "1,a\n2,b\n" (textTable r#"{"headerRowCount": 0, "header": true}"#) ==
  [textLine "1" "a", textLine "2" "b"]
#guard convert "id,text\n1,  a  \n" (textTable r#"{"skipInitialSpace": false}"#) ==
  [textLine "1" "  a  "]
#guard convert "id,text\n1,  a  \n" (textTable r#"{"trim": true, "skipInitialSpace": false}"#) ==
  [textLine "1" "a"]
#guard convert "id,text\n1,  a  \n" (textTable r#"{"skipInitialSpace": true, "trim": true}"#) ==
  [textLine "1" "a"]
#guard convert "id,text\n1,  a  \n" (textTable r#"{"skipInitialSpace": 1}"#) == [
  replaced (m "1:91") "skipInitialSpace" "a dialect" "false" (notBool "1"),
  textLine "1" "  a  "]
#guard convert "id,text\n1,  a  \n" (textTable r#"{"skipInitialSpace": 1, "trim": true}"#) == [
  replaced (m "1:91") "skipInitialSpace" "a dialect" "false" (notBool "1"),
  textLine "1" "a"]
#guard convert "id,text\n1,  a  \n" (textTable r#"{"trim": true, "skipInitialSpace": 1}"#) == [
  replaced (m "1:105") "skipInitialSpace" "a dialect" "false" (notBool "1"),
  textLine "1" "a"]
#guard convert "id\n1\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "dialect": {"skipInitialSpace": true}, "tableSchema": {"columns": [{"name": "id"}]}}"# ==
  failure (m "2:35") "not supported" "this value of the dialect property \"skipInitialSpace\""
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
#guard [r#"{"encoding": "utf8"}"#, r#"{"encoding": " Unicode-1-1-UTF-8\t"}"#].all fun dialect =>
  convert "id,text\n1,a\n" (textTable dialect) == [textLine "1" "a"]
#guard convert "id,text\n1,a\n" (textTable r#"{"encoding": "\futf-8\f"}"#) == [textLine "1" "a"]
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

#guard convert "id,text\n1,a\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "notes": [], "dc:title": "Notes",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "primaryKey": "id", "rowTitles": "text",
    "columns": [{"name": "id", "required": true, "suppressOutput": true},
      {"name": "text", "propertyUrl": "http://example.org/text"}]}}"# == [textLine "1" "a"]

open LeanoniaTest.Rdf (DateTimeCase dateTimeCases reading)

def cellReadings (datatype : String) (cases : List DateTimeCase) : List String :=
  let warning := (cases.zipIdx.find? (·.1.normalized.isNone)).map fun (c, k) =>
    notValid s!"t.csv:{k + 2}:1" c.lexical datatype "v"
  warning.toList ++ cases.map fun c => match c.normalized with
    | some lexical => s!"{lexical} dateTime"
    | none => s!"string {c.lexical}"

def dateTimeRows : List DateTimeCase := dateTimeCases.filter (·.datatype == "dateTime")
def stampRows : List DateTimeCase := dateTimeCases.filter (·.datatype == "dateTimeStamp")

#guard readCells "dateTime" (dateTimeRows.map (·.lexical)) (reading ·.object) ==
  cellReadings "dateTime" dateTimeRows
#guard readCells "datetime" (dateTimeRows.map (·.lexical)) (reading ·.object) ==
  cellReadings "datetime" dateTimeRows
#guard readCells "dateTimeStamp" (stampRows.map (·.lexical)) (reading ·.object) ==
  cellReadings "dateTimeStamp" stampRows

def csvw (name : String) : String := "LeanoniaTest/data/csvw/" ++ name

def readLines (sources : List Import.Source) : IO (List String) := do
  let read ← Import.read sources
  return read.warnings.toList.map Rdf.Warning.show ++ match read.result with
    | .ok input => input.quads.toList.map Rdf.Quad.nquads
    | .error errors => errors.map (·.show)

def expectLines (sources : List Import.Source) (expected : List String) : IO Unit := do
  let got ← readLines sources
  unless got.isPerm expected do
    throw <| .userError s!"{sources.map (·.path)} gave {got}, expected {expected}"

#eval expectLines [{ path := csvw "lookup/own.csv" }]
  [quad (ex "a") (ex "fromOwnMetadata") (lit "1")]
#eval expectLines [{ path := csvw "lookup/fallback.csv" }]
  [quad (ex "a") (ex "fromSharedMetadata") (lit "1")]
#eval expectLines [{ path := csvw "lookup/orphan.csv" }] [
  s!"{csvw "lookup/orphan.csv"}: no CSVW metadata describes this file (looked for " ++
    s!"{csvw "lookup/orphan.csv-metadata.json"} and {csvw "lookup/csv-metadata.json"}; " ++
    s!"{csvw "lookup/csv-metadata.json"} describes other files)"]
#eval expectLines [{ path := csvw "lookup/stray.csv" }] [
  s!"{csvw "lookup/stray.csv"}: no CSVW metadata describes this file (looked for " ++
    s!"{csvw "lookup/stray.csv-metadata.json"} and {csvw "lookup/csv-metadata.json"}; " ++
    s!"{csvw "lookup/stray.csv-metadata.json"} and {csvw "lookup/csv-metadata.json"} " ++
    "describe other files)"]
#eval expectLines [{ path := csvw "shared/first.csv" }, { path := csvw "shared/second.csv" }] [
  ignored s!"{csvw "shared/csv-metadata.json"}:4:3" "title" "a table group",
  quad (ex "a") (ex "value") (lit "1"),
  quad (ex "b") (ex "value") (lit "2")]

def acquisition : String := "http://example.org/library/graph/acquisition"
def library (s : String) : String := s!"<http://example.org/library/{s}>"
def inAcquisition (s p o : String) : String := s!"{s} {p} {o} <{acquisition}> ."

#eval expectLines [{ path := csvw "orders.csv", context := some ⟨acquisition⟩ }] [
  inAcquisition (library "data#order_2") (library "acquisition#vendor") (lit "Acme"),
  inAcquisition (library "data#order_2") (rdf "type") (library "acquisition#Order"),
  inAcquisition (library "data#order_3") (library "acquisition#vendor") (hrdf "Absent"),
  inAcquisition (library "data#order_3") (rdf "type") (library "acquisition#Order"),
  inAcquisition "_:f1-0" (rdf "type") (hrdf "Unknown"),
  inAcquisition (library "data#order_4") (library "acquisition#vendor") "_:f1-0",
  inAcquisition (library "data#order_4") (rdf "type") (library "acquisition#Order")]

end LeanoniaTest.Csvw
