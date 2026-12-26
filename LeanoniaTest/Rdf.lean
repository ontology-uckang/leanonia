import Leanonia

namespace LeanoniaTest.Rdf
open Leanonia

def lines (ls : List String) : String := "\n".intercalate ls

def showParse (format : Import.RdfSyntax) (text : String) : String :=
  match (Import.parse format 1 "inline" "http://example.org/doc" text.toUTF8).result with
  | .ok qs => lines (qs.toList.map Rdf.Quad.nquads)
  | .error e => e.show

def quads (format : Import.RdfSyntax) (file : Nat) (text : String) : List Rdf.Quad :=
  match (Import.parse format file "inline" "http://example.org/doc" text.toUTF8).result with
  | .ok qs => qs.toList
  | .error _ => []

def object (term : String) : Option Rdf.Term :=
  (quads .nTriples 1 ("<http://x/s> <http://x/p> " ++ term ++ " .")).head?.map (·.object)

def plain (s : String) : Rdf.Term := .typed s (Rdf.xsd "string")

#guard showParse .nTriples (lines [
    "# comment",
    r#"<http://ex.org/s> <http://ex.org/p> "chat"@fr ."#,
    r#"_:b <http://ex.org/p> "1"^^<http://www.w3.org/2001/XMLSchema#integer> . # end"#,
    r#"<http://ex.org/s> <http://ex.org/p> "caf\u00E9 \"x\"" ."#]) ==
  lines [
    r#"<http://ex.org/s> <http://ex.org/p> "chat"@fr ."#,
    r#"_:f1.b <http://ex.org/p> "1"^^<http://www.w3.org/2001/XMLSchema#integer> ."#,
    r#"<http://ex.org/s> <http://ex.org/p> "café \"x\"" ."#]

#guard showParse .nQuads (lines [
    "<http://ex.org/s> <http://ex.org/p> <http://ex.org/o> <http://ex.org/g> .",
    "_:b <http://ex.org/p> _:c _:g ."]) ==
  lines [
    "<http://ex.org/s> <http://ex.org/p> <http://ex.org/o> <http://ex.org/g> .",
    "_:f1.b <http://ex.org/p> _:f1.c _:f1.g ."]

#guard object r#""t\t b\b n\n r\r f\f q\" a\' s\\ u\u00E9 U\U0001F600""# ==
  some (plain "t\t b\x08 n\n r\r f\x0c q\" a' s\\ ué U😀")
#guard object r#"<http://x/caf\u00E9>"# == some (.node (.iri ⟨"http://x/café"⟩))

#guard object r#""chat"@fr"# == some (.lang "chat" "fr")
#guard object r#""colour"@en-GB"# == some (.lang "colour" "en-GB")

#guard object r#""12"^^<http://www.w3.org/2001/XMLSchema#integer>"# ==
  some (.typed "12" (Rdf.xsd "integer"))
#guard object r#""x"^^<http://www.w3.org/2001/XMLSchema#string>"# == some (plain "x")
#guard object r#""R-12"^^<http://example.org/Code>"# ==
  some (.typed "R-12" ⟨"http://example.org/Code"⟩)

#guard (quads .nTriples 1 "_:b <http://x/p> _:b .").map (fun q => (q.subject, q.object)) ==
  [(.blank "f1.b", .node (.blank "f1.b"))]
#guard (quads .nTriples 2 "_:b <http://x/p> _:b .").map (·.subject) == [.blank "f2.b"]
#guard object "_:b.1" == some (.node (.blank "f1.b.1"))
#guard (quads .nTriples 1 "<http://x/s> <http://x/p> _:end.").map (·.object) ==
  [.node (.blank "f1.end")]

#guard (quads .nQuads 1 (lines [
    "<http://x/s> <http://x/p> <http://x/o> <http://x/g> .",
    "<http://x/s> <http://x/p> <http://x/o> _:g .",
    "<http://x/s> <http://x/p> <http://x/o> ."])).map (·.graph) ==
  [some (.iri ⟨"http://x/g"⟩), some (.blank "f1.g"), none]

#guard showParse .nTriples "<http://ex.org/s> ex:p <http://ex.org/o> ." ==
  "inline:1:19: syntax error: expected an IRI as the predicate, found ex:p"
#guard showParse .nTriples "<http://ex.org/s> <http://ex.org/p> <o> ." ==
  "inline:1:37: syntax error: <o> is relative; N-Triples and N-Quads need absolute IRIs"
#guard showParse .nTriples "<http://x/a> <http://x/b> 12 ." ==
  "inline:1:27: syntax error: expected an IRI, a blank node or a literal as the object, found 12"
#guard showParse .nTriples
    "<http://x/a> <http://x/b> <http://x/c> . <http://x/a> <http://x/b> <http://x/d> ." ==
  "inline:1:42: syntax error: expected the end of the line after '.', found <http://x/a>"
#guard showParse .nTriples "<http://x/a> <http://x/b> <http://x/c> <http://x/g> ." ==
  "inline:1:40: syntax error: a graph name needs an .nq file; N-Triples has three terms"

#guard showParse .nTriples (lines [r#"<http://x/a> <http://x/b> "x" ."#,
    "<http://x/한> <http://x/b>", ""]) ==
  "inline:2:26: syntax error: " ++
    "expected an IRI, a blank node or a literal as the object, found the end of the line"
#guard showParse .nQuads "<http://x/a> <http://x/b> <http://x/c>\r\n" ==
  "inline:1:39: syntax error: expected '.' at the end of the statement, found the end of the line"
#guard showParse .nQuads r#"<http://x/a> <http://x/b> "c" "g" ."# ==
  "inline:1:31: syntax error: expected '.' at the end of the statement, found a string"
#guard showParse .nTriples "_: <http://x/b> <http://x/c> ." ==
  "inline:1:3: syntax error: expected a blank node label after _:, found ' '"
#guard showParse .nTriples (lines [r#"<http://x/a> <http://x/b> "two"#, r#"lines" ."#]) ==
  "inline:1:31: syntax error: line break in a string; use \\n"
#guard showParse .nTriples r#"<http://x/a> <http://x/b> "open ."# ==
  "inline:1:27: syntax error: unterminated string"
#guard showParse .nTriples r#"<http://x/a> <http://x/b> """long""" ."# ==
  "inline:1:27: syntax error: a triple-quoted string needs a .ttl or .trig file"
#guard showParse .nTriples r#"<http://x/a> <http://x/b> "1"^^<integer> ."# ==
  "inline:1:32: syntax error: <integer> is relative; N-Triples and N-Quads need absolute IRIs"
#guard showParse .nTriples r#"<http://x/a> <http://x/b> "x"@en--ltr ."# ==
  "inline:1:33: syntax error: " ++
    "a directional language tag is RDF 1.2 syntax, which this version does not read"

def outer : Rdf.Reader :=
  { src := "line one\nline two".toUTF8, path := "outer.jsonld", file := 1, graphs := false
    base := "" }

def runOuter (act : Rdf.Parse Unit) : String :=
  match act.run outer with
  | .ok _ _ => "ok"
  | .error e _ => e.show

#guard runOuter (Rdf.failAt 9 "m") == "outer.jsonld:2:1: syntax error: m"
#guard runOuter (Rdf.invalidAt 5 "m") == "outer.jsonld:1:6: error: m"
#guard runOuter (Rdf.unsupportedAt 14 "m") == "outer.jsonld:2:6: not supported: m"
#guard runOuter (do Rdf.skipBytes 14; Rdf.fail "m") == "outer.jsonld:2:6: syntax error: m"
#guard Rdf.SyntaxError.show { file := "a.ttl", line := 3, column := 7, message := "m" } ==
  "a.ttl:3:7: syntax error: m"

#guard runOuter (Rdf.within "context.jsonld" "{\n  \"x\": 1}".toUTF8 (Rdf.invalidAt 4 "bad")) ==
  "context.jsonld:2:3: error: bad"
#guard runOuter (Rdf.within "context.jsonld" "ab\ncd".toUTF8 (do Rdf.skipBytes 4; Rdf.fail "m")) ==
  "context.jsonld:2:2: syntax error: m"
#guard runOuter (do
    Rdf.skipBytes 14
    Rdf.within "context.jsonld" "{}".toUTF8 (Rdf.skipBytes 2)
    Rdf.fail "m") ==
  "outer.jsonld:2:6: syntax error: m"
#guard runOuter (do
    let inner ← Rdf.within "context.jsonld" "abc".toUTF8 (do Rdf.skipBytes 2; Rdf.peek)
    if inner != 'c'.toUInt8 then Rdf.fail "the inner action read another file") == "ok"

def warningsOf (act : Rdf.Parse Unit) : List String :=
  let r := Rdf.runParse act outer
  r.warnings.toList.map Rdf.Warning.show ++ match r.result with
    | .ok _ => []
    | .error e => [e.show]

#guard warningsOf (do
    Rdf.warnAt 5 "a" "before"
    Rdf.within "context.jsonld" "{\n  \"x\": 1}".toUTF8 (Rdf.warnAt 4 "x" "inside")
    Rdf.warnAt 14 "b" "after") == [
  "outer.jsonld:1:6: warning: before",
  "context.jsonld:2:3: warning: inside",
  "outer.jsonld:2:6: warning: after"]
#guard warningsOf (do
    Rdf.warnAt 5 "a" "first"
    Rdf.warnAt 14 "a" "repeated"
    Rdf.within "context.jsonld" "{}".toUTF8 (Rdf.warnAt 1 "a" "same key, other file")
    Rdf.warnAt 14 "b" "same file, other key") == [
  "outer.jsonld:1:6: warning: first",
  "context.jsonld:1:2: warning: same key, other file",
  "outer.jsonld:2:6: warning: same file, other key"]
#guard warningsOf (do
    Rdf.warnAt 5 "a" "kept"
    Rdf.within "context.jsonld" "{}".toUTF8 (Rdf.warnAt 1 "x" "kept inside")
    Rdf.failAt 14 "m") == [
  "outer.jsonld:1:6: warning: kept",
  "context.jsonld:1:2: warning: kept inside",
  "outer.jsonld:2:6: syntax error: m"]
#guard (Rdf.runReader (do Rdf.warnAt 3 "k" "m"; Rdf.fail "stop") false 1 "doc.nt" ""
    "ab\ncd".toUTF8).warnings.map Rdf.Warning.show == #["doc.nt:2:1: warning: m"]

def warning (file : String) (line column : Nat) (key : String) : Rdf.Warning :=
  { file, line, column, key, message := key }

#guard (#[warning "m.json" 9 9 "note", warning "b.csv" 2 3 "n", warning "m.json" 7 1 "titel"].foldl
    Rdf.addWarning #[warning "m.json" 5 3 "note", warning "a.csv" 2 3 "n"]).map Rdf.Warning.show ==
  #["m.json:5:3: warning: note", "a.csv:2:3: warning: n", "b.csv:2:3: warning: n",
    "m.json:7:1: warning: titel"]
#guard (Rdf.byPosition #[warning "b.csv" 3 1 "p", warning "a.json" 2 5 "q",
    warning "b.csv" 1 4 "r", warning "a.json" 2 2 "s", warning "b.csv" 1 2 "t",
    warning "a.json" 1 9 "u"]).map Rdf.Warning.show ==
  #["b.csv:1:2: warning: t", "b.csv:1:4: warning: r", "b.csv:3:1: warning: p",
    "a.json:1:9: warning: u", "a.json:2:2: warning: s", "a.json:2:5: warning: q"]
#guard Rdf.Warning.show
    { file := "t.csv", line := 2, column := 4, key := "n",
      message := "read the cell \"1\r\n2\" as a string" } ==
  "t.csv:2:4: warning: read the cell \"1\\r\\n2\" as a string"

def rfcBase : String := "http://a/b/c/d;p?q"

#guard Rdf.resolveIri rfcBase "g" == "http://a/b/c/g"
#guard Rdf.resolveIri rfcBase "../g" == "http://a/b/g"
#guard Rdf.resolveIri rfcBase "../../../g" == "http://a/g"
#guard Rdf.resolveIri rfcBase "//g" == "http://g"
#guard Rdf.resolveIri rfcBase "?y" == "http://a/b/c/d;p?y"
#guard Rdf.resolveIri rfcBase "#s" == "http://a/b/c/d;p?q#s"
#guard Rdf.resolveIri rfcBase "" == "http://a/b/c/d;p?q"
#guard Rdf.resolveIri rfcBase "." == "http://a/b/c/"
#guard Rdf.resolveIri rfcBase "../.." == "http://a/"
#guard Rdf.resolveIri rfcBase "g;x=1/../y" == "http://a/b/c/y"
#guard Rdf.resolveIri rfcBase "./g/." == "http://a/b/c/g/"
#guard Rdf.resolveIri rfcBase "g?y/./x" == "http://a/b/c/g?y/./x"
#guard Rdf.resolveIri rfcBase "g#s/../x" == "http://a/b/c/g#s/../x"

#guard Import.fileIriOf "C:\\data\\line3.ttl" == "file:///C:/data/line3.ttl"
#guard Import.fileIriOf "/home/kim/line3.ttl" == "file:///home/kim/line3.ttl"
#guard Import.fileIriOf "C:/my data/line 3.ttl" == "file:///C:/my%20data/line%203.ttl"
#guard Import.fileIriOf "/data/run#2?100%.ttl" == "file:///data/run%232%3F100%25.ttl"
#guard Rdf.resolveIri (Import.fileIriOf "C:/data/run#2.ttl") "#x" ==
  "file:///C:/data/run%232.ttl#x"
#guard Import.fileIriOf "C:/data/../x.ttl" == "file:///C:/x.ttl"
#guard Import.fileIriOf "C:\\data\\.\\sub\\..\\line3.ttl" == "file:///C:/data/line3.ttl"
#guard Import.fileIriOf "/home/kim/./data/../line3.ttl" == "file:///home/kim/line3.ttl"
#guard Import.fileIriOf "C:/data/..x/.hidden.ttl" == "file:///C:/data/..x/.hidden.ttl"
#guard Rdf.resolveIri (Import.fileIriOf "C:/docs/../data/line3.jsonld") "context.jsonld" ==
  "file:///C:/data/context.jsonld"

#eval do
  let iri ← Import.fileIri "LeanoniaTest/data/sample.nt"
  unless iri.startsWith "file:///" && iri.endsWith "/LeanoniaTest/data/sample.nt" do
    throw <| IO.userError s!"unexpected file IRI {iri}"
  let dotted ← Import.fileIri "LeanoniaTest/./data/../data/sample.nt"
  unless dotted == iri do
    throw <| IO.userError s!"{dotted} is not the file IRI {iri}"

#guard Import.Format.ofPath "data/line3.NT" == some .nTriples
#guard Import.Format.ofPath "data/line3.nq" == some .nQuads
#guard Import.Format.ofPath "data/notes.txt" == none

#guard Rdf.escapeIri "http://x/a b<c>\"{d}|e^f`g\\h" ==
  r"http://x/a\u0020b\u003cc\u003e\u0022\u007bd\u007d\u007ce\u005ef\u0060g\u005ch"
#guard Rdf.escapeString "say \"hi\"\nC:\\data\r" == r#"say \"hi\"\nC:\\data\r"#
#guard Rdf.escapeString "tab\there" == "tab\there"

#guard Rdf.Quad.nquads
    { subject := .blank "f1.b", predicate := ⟨"http://x/p"⟩, object := .lang "chat" "fr"
      graph := some (.iri ⟨"http://x/g"⟩) } ==
  r#"_:f1.b <http://x/p> "chat"@fr <http://x/g> ."#
#guard Rdf.Quad.nquads
    { subject := .iri ⟨"http://x/s"⟩, predicate := ⟨"http://x/p"⟩, object := plain "x"
      graph := none } ==
  r#"<http://x/s> <http://x/p> "x" ."#

def tricky : Rdf.Quad :=
  { subject := .iri ⟨"http://x/a b<c>\"{d}|e^f`g\\h"⟩, predicate := ⟨"http://x/p"⟩
    object := .typed "q\" s\\ n\n r\r t\t b\x08 f\x0c é" ⟨"http://x/dt"⟩
    graph := some (.iri ⟨"http://x/g"⟩) }

#guard quads .nQuads 1 tricky.nquads == [tricky]

structure DateTimeCase where
  lexical : String
  datatype : String
  normalized : Option String

def utcCases : List DateTimeCase := [
  ⟨"2024-01-01T09:00:00+09:00", "dateTime", some "2024-01-01T00:00:00Z"⟩,
  ⟨"2023-12-31T19:30:00-04:30", "dateTime", some "2024-01-01T00:00:00Z"⟩,
  ⟨"2024-01-01T00:00:00Z", "dateTime", some "2024-01-01T00:00:00Z"⟩,
  ⟨"2024-01-01T00:00:00-14:00", "dateTime", some "2024-01-01T14:00:00Z"⟩]

def fractionCases : List DateTimeCase := [
  ⟨"2024-01-01T00:00:00.500Z", "dateTime", some "2024-01-01T00:00:00.5Z"⟩,
  ⟨"2024-01-01T09:00:00.000+09:00", "dateTime", some "2024-01-01T00:00:00Z"⟩,
  ⟨"2024-01-01T00:00:00.000000000000001Z", "dateTime",
    some "2024-01-01T00:00:00.000000000000001Z"⟩]

def unzonedCases : List DateTimeCase := [
  ⟨"2024-01-01T09:00:00", "dateTime", some "2024-01-01T09:00:00"⟩,
  ⟨"2024-01-01T09:00:00.10", "dateTime", some "2024-01-01T09:00:00.1"⟩]

def stampCases : List DateTimeCase := [
  ⟨"2024-01-01T09:00:00+09:00", "dateTimeStamp", some "2024-01-01T00:00:00Z"⟩,
  ⟨"2024-01-01T09:00:00.50Z", "dateTimeStamp", some "2024-01-01T09:00:00.5Z"⟩,
  ⟨"2024-01-01T09:00:00", "dateTimeStamp", none⟩]

def limitCases : List DateTimeCase := [
  ⟨"2024-02-29T00:00:00", "dateTime", some "2024-02-29T00:00:00"⟩,
  ⟨"2023-02-29T00:00:00", "dateTime", none⟩,
  ⟨"2024-01-01T24:00:00", "dateTime", none⟩,
  ⟨"2016-12-31T23:59:60Z", "dateTime", none⟩,
  ⟨"2024-01-01T00:00:00+14:30", "dateTime", none⟩,
  ⟨"0001-01-01T00:00:00Z", "dateTime", some "0001-01-01T00:00:00Z"⟩,
  ⟨"0001-01-01T00:00:00+00:01", "dateTime", none⟩,
  ⟨"9999-12-31T23:59:59Z", "dateTime", some "9999-12-31T23:59:59Z"⟩,
  ⟨"9999-12-31T23:59:59-00:01", "dateTime", none⟩]

def dateTimeCases : List DateTimeCase :=
  utcCases ++ fractionCases ++ unzonedCases ++ stampCases ++ limitCases

def DateTimeCase.expected (c : DateTimeCase) : String :=
  match c.normalized with
  | some lexical => s!"{lexical} dateTime"
  | none => s!"raw {c.lexical} {c.datatype}"

def reading (t : Rdf.Term) : String :=
  match Import.valueOf t, Import.normalized t with
  | .lit (.dateTime _), .typed lexical datatype => s!"{lexical} {datatype.localName}"
  | .lit (.raw lexical datatype), _ => s!"raw {lexical} {datatype.localName}"
  | .lit (.string s), _ => s!"string {s}"
  | _, _ => "other"

def ntLine (graph : String) (c : DateTimeCase) : String :=
  s!"<http://x/s> <http://x/p> \"{c.lexical}\"^^<{Rdf.xsd c.datatype}>{graph} ."

#guard (quads .nTriples 1 (lines (dateTimeCases.map (ntLine "")))).map (reading ·.object) ==
  dateTimeCases.map (·.expected)
#guard (quads .nQuads 1 (lines (dateTimeCases.map (ntLine " <http://x/g>")))).map
    (reading ·.object) ==
  dateTimeCases.map (·.expected)

end LeanoniaTest.Rdf
