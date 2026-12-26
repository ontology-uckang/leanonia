import Leanonia
import LeanoniaTest.Rdf

namespace LeanoniaTest.Turtle
open Leanonia

def lines (ls : List String) : String := "\n".intercalate ls

def showParse (format : Import.RdfSyntax) (text : String) (file : Nat := 1)
    (render : Rdf.Quad → String := Rdf.Quad.nquads) : String :=
  match (Import.parse format file "inline" "http://example.org/doc" text.toUTF8).result with
  | .ok qs => lines (qs.toList.map render)
  | .error e => e.show

def ttl (text : String) : String := showParse .turtle text
def trig (text : String) : String := showParse .trig text

def ex : String := "@prefix ex: <http://x/> .\n"

def objects (text : String) : List Rdf.Term :=
  match (Import.parse .turtle 1 "inline" "http://example.org/doc"
      (ex ++ "ex:s ex:p " ++ text).toUTF8).result with
  | .ok qs => qs.toList.map (·.object)
  | .error _ => []

def iri (s : String) : Rdf.Term := .node (.iri ⟨s⟩)
def typed (lexical datatype : String) : Rdf.Term := .typed lexical (Rdf.xsd datatype)

def rdfFirst : String := "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>"
def rdfRest : String := "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>"
def rdfNil : String := "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>"

#guard ttl (lines [
    "@prefix ex: <http://ex.org/> .",
    "PREFIX 한: <http://ex.org/한국어/>",
    "ex:s a ex:C ; ex:n 1, 2.5, 1.e5, -6.5E-1, true ;",
    r#"  ex:list (ex:a ex:b) ; ex:q [ ex:r """long"#,
    r#"string"""@en-US ] ;"#,
    r"  ex:names ex:b\,ex:c, ex:a%20b, 한:카페인, ex:dot.in.name ;",
    "  ex:last 7."]) ==
  lines [
    "<http://ex.org/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/C> .",
    r#"<http://ex.org/s> <http://ex.org/n> "1"^^<http://www.w3.org/2001/XMLSchema#integer> ."#,
    r#"<http://ex.org/s> <http://ex.org/n> "2.5"^^<http://www.w3.org/2001/XMLSchema#decimal> ."#,
    r#"<http://ex.org/s> <http://ex.org/n> "1.e5"^^<http://www.w3.org/2001/XMLSchema#double> ."#,
    r#"<http://ex.org/s> <http://ex.org/n> "-6.5E-1"^^"# ++
      "<http://www.w3.org/2001/XMLSchema#double> .",
    r#"<http://ex.org/s> <http://ex.org/n> "true"^^<http://www.w3.org/2001/XMLSchema#boolean> ."#,
    s!"_:f1-0 {rdfFirst} <http://ex.org/a> .",
    s!"_:f1-0 {rdfRest} _:f1-1 .",
    s!"_:f1-1 {rdfFirst} <http://ex.org/b> .",
    s!"_:f1-1 {rdfRest} {rdfNil} .",
    "<http://ex.org/s> <http://ex.org/list> _:f1-0 .",
    r#"_:f1-2 <http://ex.org/r> "long\nstring"@en-US ."#,
    "<http://ex.org/s> <http://ex.org/q> _:f1-2 .",
    "<http://ex.org/s> <http://ex.org/names> <http://ex.org/b,ex:c> .",
    "<http://ex.org/s> <http://ex.org/names> <http://ex.org/a%20b> .",
    "<http://ex.org/s> <http://ex.org/names> <http://ex.org/한국어/카페인> .",
    "<http://ex.org/s> <http://ex.org/names> <http://ex.org/dot.in.name> .",
    r#"<http://ex.org/s> <http://ex.org/last> "7"^^<http://www.w3.org/2001/XMLSchema#integer> ."#]

#guard trig (lines [
    "PREFIX ex: <http://ex.org/>",
    "ex:top ex:p 1 .",
    "GRAPH ex:g { ex:s ex:p ex:o . ex:s ex:q [ ex:r 2 ] }",
    r#"ex:h { ex:s ex:p "no keyword" }"#,
    r#"{ ex:d ex:p "default graph block" }"#,
    "[] { ex:in ex:anon ex:graph }"]) ==
  lines [
    r#"<http://ex.org/top> <http://ex.org/p> "1"^^<http://www.w3.org/2001/XMLSchema#integer> ."#,
    "<http://ex.org/s> <http://ex.org/p> <http://ex.org/o> <http://ex.org/g> .",
    r#"_:f1-0 <http://ex.org/r> "2"^^<http://www.w3.org/2001/XMLSchema#integer> "# ++
      "<http://ex.org/g> .",
    "<http://ex.org/s> <http://ex.org/q> _:f1-0 <http://ex.org/g> .",
    r#"<http://ex.org/s> <http://ex.org/p> "no keyword" <http://ex.org/h> ."#,
    r#"<http://ex.org/d> <http://ex.org/p> "default graph block" ."#,
    "<http://ex.org/in> <http://ex.org/anon> <http://ex.org/graph> _:f1-1 ."]

#guard ttl (lines [
    "@prefix a: <http://x/a#> .",
    "PREFIX b: <http://x/b#>",
    "prefix c: <http://x/c#>",
    "Prefix : <http://x/empty#>",
    "a:s b:p c:o .",
    ":s :p :o ."]) ==
  lines [
    "<http://x/a#s> <http://x/b#p> <http://x/c#o> .",
    "<http://x/empty#s> <http://x/empty#p> <http://x/empty#o> ."]

#guard ttl (lines [
    r#"<s> <p> <#o>, "1"^^<dt> ."#,
    "@base <http://x/one/> .",
    "<s> <p> <o> .",
    "BASE <two/>",
    "<s> <p> <../o> .",
    "base <http://y/>",
    "@prefix rel: <ns#> .",
    "rel:s <p> <> ."]) ==
  lines [
    "<http://example.org/s> <http://example.org/p> <http://example.org/doc#o> .",
    r#"<http://example.org/s> <http://example.org/p> "1"^^<http://example.org/dt> ."#,
    "<http://x/one/s> <http://x/one/p> <http://x/one/o> .",
    "<http://x/one/two/s> <http://x/one/two/p> <http://x/one/o> .",
    "<http://y/ns#s> <http://y/p> <http://y/> ."]

#guard ttl (lines [
    "@prefix ex: <http://x/one/> .", "ex:s ex:p ex:o .",
    "@prefix ex: <http://x/two/> .", "ex:s ex:p ex:o ."]) ==
  lines [
    "<http://x/one/s> <http://x/one/p> <http://x/one/o> .",
    "<http://x/two/s> <http://x/two/p> <http://x/two/o> ."]

#guard trig (lines [
    "PREFIX graph: <http://x/g#>",
    "PREFIX prefix: <http://x/p#>",
    "@prefix base: <http://x/b#> .",
    "graph:s prefix:p base:o ."]) ==
  "<http://x/g#s> <http://x/p#p> <http://x/b#o> ."

#guard ttl (lines [
    "@prefix ex: <http://x/> . # namespace",
    "ex:s # subject",
    "  ex:p # predicate",
    "  ex:o # object",
    "  . # end"]) ==
  "<http://x/s> <http://x/p> <http://x/o> ."

#guard ttl ("﻿" ++ ex ++ "ex:s ex:p ex:o .\r\n") == "<http://x/s> <http://x/p> <http://x/o> ."
#guard ttl ("﻿" ++ "ex:a ex:b ex:c .") == "inline:1:1: syntax error: undefined prefix 'ex:'"

#guard ttl "@PREFIX ex: <http://x/> ." ==
  "inline:1:1: syntax error: expected @prefix or @base, found @PREFIX"
#guard ttl "@Base <http://x/> ." ==
  "inline:1:1: syntax error: expected @prefix or @base, found @Base"
#guard ttl (lines ["PREFIX ex: <http://x/> .", "ex:a ex:b ex:c ."]) ==
  "inline:1:24: syntax error: expected a subject, found '.'"
#guard ttl (lines ["@prefix ex: <http://x/>", "ex:a ex:b ex:c ."]) ==
  "inline:2:1: syntax error: expected '.' after @prefix, found ex:a"
#guard ttl "@base <http://x/>" ==
  "inline:1:18: syntax error: expected '.' after @base, found the end of the file"
#guard ttl "@prefix <http://x/> ." ==
  "inline:1:9: syntax error: expected a prefix such as ex: after the directive, found <http://x/>"
#guard ttl r#"PREFIX ex: "http://x/""# ==
  "inline:1:12: syntax error: expected the namespace IRI of 'ex:', found a string"
#guard ttl r#"@base "http://x/" ."# ==
  "inline:1:7: syntax error: expected the base IRI, found a string"

#guard ttl r"@prefix ex: <http://ex.org/> . ex:s ex:p ex:b\,ex:c ." ==
  "<http://ex.org/s> <http://ex.org/p> <http://ex.org/b,ex:c> ."
#guard ttl r"@prefix ex: <http://ex.org/> . ex:s ex:p ex:a\~b\/c ." ==
  "<http://ex.org/s> <http://ex.org/p> <http://ex.org/a~b/c> ."

#guard objects "ex:a%20b ." == [iri "http://x/a%20b"]
#guard objects "ex:dot.in.name ." == [iri "http://x/dot.in.name"]
#guard objects "ex:a..b ." == [iri "http://x/a..b"]
#guard objects "ex:o." == [iri "http://x/o"]
#guard objects "ex:a.b." == [iri "http://x/a.b"]
#guard objects r"ex:a.\-b ." == [iri "http://x/a.-b"]
#guard objects "ex:a:b ." == [iri "http://x/a:b"]
#guard objects "ex:9lives, ex:_under, ex: ." ==
  [iri "http://x/9lives", iri "http://x/_under", iri "http://x/"]
#guard objects "ex:카페인 ." == [iri "http://x/카페인"]
#guard ttl (lines ["PREFIX 한: <http://x/한국어/>", "한:시료 한:농도 한:높음 ."]) ==
  "<http://x/한국어/시료> <http://x/한국어/농도> <http://x/한국어/높음> ."
#guard ttl (ex ++ "ex:s ex:p ex:a×b .") ==
  "inline:2:15: syntax error: expected '.' at the end of the triples, found ×b"
#guard ttl (ex ++ r"ex:s ex:p ex:a\b .") ==
  r"inline:2:15: syntax error: expected '.' at the end of the triples, found \b"
#guard ttl (ex ++ "ex:s ex:p ex:a%2g .") ==
  "inline:2:15: syntax error: expected two hexadecimal digits after '%'"

#guard objects "1.e5 ." == [typed "1.e5" "double"]
#guard objects "1.E-2 ." == [typed "1.E-2" "double"]
#guard objects "7.\nex:t ex:p ex:o ." == [typed "7" "integer", iri "http://x/o"]
#guard objects "+3, 007, -0, .5, +.5, 2.50, 1e3, -6.5E-1 ." ==
  [typed "+3" "integer", typed "007" "integer", typed "-0" "integer", typed ".5" "decimal",
   typed "+.5" "decimal", typed "2.50" "decimal", typed "1e3" "double", typed "-6.5E-1" "double"]
#guard objects "true, false ." == [typed "true" "boolean", typed "false" "boolean"]
#guard ttl (ex ++ "ex:s ex:p - .") == "inline:2:11: syntax error: expected a number, found -"

#guard ttl (ex ++ "ex:s ex:p ( ex:a ( ex:b ) ( ) ) .") ==
  lines [
    s!"_:f1-0 {rdfFirst} <http://x/b> .",
    s!"_:f1-0 {rdfRest} {rdfNil} .",
    s!"_:f1-1 {rdfFirst} <http://x/a> .",
    s!"_:f1-1 {rdfRest} _:f1-2 .",
    s!"_:f1-2 {rdfFirst} _:f1-0 .",
    s!"_:f1-2 {rdfRest} _:f1-3 .",
    s!"_:f1-3 {rdfFirst} {rdfNil} .",
    s!"_:f1-3 {rdfRest} {rdfNil} .",
    "<http://x/s> <http://x/p> _:f1-1 ."]
#guard ttl (ex ++ "( ex:a ) ex:p () .") ==
  lines [
    s!"_:f1-0 {rdfFirst} <http://x/a> .",
    s!"_:f1-0 {rdfRest} {rdfNil} .",
    s!"_:f1-0 <http://x/p> {rdfNil} ."]
#guard ttl (ex ++ "() ex:p ex:o .") == s!"{rdfNil} <http://x/p> <http://x/o> ."

#guard ttl (ex ++ "ex:s ex:p [ ex:q ex:o ] .") ==
  lines ["_:f1-0 <http://x/q> <http://x/o> .", "<http://x/s> <http://x/p> _:f1-0 ."]
#guard ttl (ex ++ "[ ex:q ex:o ] ex:p ex:s .") ==
  lines ["_:f1-0 <http://x/q> <http://x/o> .", "_:f1-0 <http://x/p> <http://x/s> ."]
#guard ttl (ex ++ "[ ex:q ex:o ; ex:r [ ex:t ex:u ] ] .") ==
  lines [
    "_:f1-0 <http://x/q> <http://x/o> .",
    "_:f1-1 <http://x/t> <http://x/u> .",
    "_:f1-0 <http://x/r> _:f1-1 ."]
#guard ttl (ex ++ "[] ex:p [ ] .") == "_:f1-0 <http://x/p> _:f1-1 ."
#guard ttl (ex ++ "[] .") == "inline:2:4: syntax error: expected a predicate, found '.'"

#guard showParse .turtle (ex ++ "_:x ex:p _:x, [] .") (file := 2) ==
  lines ["_:f2.x <http://x/p> _:f2.x .", "_:f2.x <http://x/p> _:f2-0 ."]
#guard trig (ex ++ "GRAPH ex:g { _:x ex:p ex:a } ex:h { _:x ex:p ex:b }") ==
  lines [
    "_:f1.x <http://x/p> <http://x/a> <http://x/g> .",
    "_:f1.x <http://x/p> <http://x/b> <http://x/h> ."]

#guard trig (lines [
    "@prefix ex: <http://x/> .",
    "ex:s ex:p ex:o .",
    "{ ex:s ex:p ex:d1 . ex:s ex:p ex:d2 }",
    "ex:g { ex:s ex:p ex:o1 . }",
    "GRAPH ex:g { ex:s ex:p ex:o2 }",
    "graph <h> { ex:s ex:p ex:o3 }",
    "_:b { ex:s ex:p ex:o4 }",
    "[] { ex:s ex:p ex:o5 }",
    "GRAPH [ ] { ex:s ex:p ex:o6 }",
    "ex:empty { }"]) ==
  lines [
    "<http://x/s> <http://x/p> <http://x/o> .",
    "<http://x/s> <http://x/p> <http://x/d1> .",
    "<http://x/s> <http://x/p> <http://x/d2> .",
    "<http://x/s> <http://x/p> <http://x/o1> <http://x/g> .",
    "<http://x/s> <http://x/p> <http://x/o2> <http://x/g> .",
    "<http://x/s> <http://x/p> <http://x/o3> <http://example.org/h> .",
    "<http://x/s> <http://x/p> <http://x/o4> _:f1.b .",
    "<http://x/s> <http://x/p> <http://x/o5> _:f1-0 .",
    "<http://x/s> <http://x/p> <http://x/o6> _:f1-1 ."]

#guard trig (ex ++ "( ex:a ) { ex:s ex:p ex:o }") ==
  "inline:2:1: syntax error: a graph name is an IRI, a blank node label or []"
#guard trig (ex ++ "[ ex:p ex:o ] { ex:s ex:p ex:o }") ==
  "inline:2:1: syntax error: a graph name is an IRI, a blank node label or []"
#guard trig (ex ++ "GRAPH ( ex:a ) { }") ==
  "inline:2:7: syntax error: expected a graph name, found '('"
#guard trig (ex ++ "GRAPH [ ex:p ex:o ] { }") ==
  "inline:2:7: syntax error: expected a graph name, found '['"
#guard trig (ex ++ r#"GRAPH "g" { }"#) ==
  "inline:2:7: syntax error: expected a graph name, found a string"
#guard trig (ex ++ "GRAPH ex:g ex:s ex:p ex:o .") ==
  "inline:2:12: syntax error: expected '{' to open the graph, found ex:s"
#guard trig (ex ++ "{ ex:s ex:p ex:o ex:t }") ==
  "inline:2:18: syntax error: expected '.' or '}' after the triples, found ex:t"
#guard trig (ex ++ "{ ex:s ex:p ex:o") ==
  "inline:2:17: syntax error: expected '.' or '}' after the triples, found the end of the file"
#guard trig (ex ++ "{ ex:g { ex:s ex:p ex:o } }") ==
  "inline:2:8: syntax error: expected a predicate, found '{'"
#guard trig (ex ++ "ex:g { ex:s ex:p ex:o } .") ==
  "inline:2:25: syntax error: expected a subject, found '.'"
#guard trig (ex ++ "{ @prefix ex2: <http://y/> . }") ==
  "inline:2:3: syntax error: expected a subject, found @prefix"

#guard ttl (ex ++ "GRAPH ex:g { ex:s ex:p ex:o }") ==
  "inline:2:1: syntax error: GRAPH needs a .trig file"
#guard ttl (ex ++ "{ ex:s ex:p ex:o }") ==
  "inline:2:1: syntax error: a graph block needs a .trig file"
#guard ttl (ex ++ "ex:g { ex:s ex:p ex:o }") ==
  "inline:2:6: syntax error: expected a predicate, found '{'"

#guard ttl "@prefix ex: <http://ex.org/> .\nex:a ex:b ex:c\nex:d ex:e ex:f ." ==
  "inline:3:1: syntax error: expected '.' at the end of the triples, found ex:d"
#guard ttl "@prefix ex: <http://ex.org/> .\nex:카페인 ex:농도 1 2 ." ==
  "inline:2:16: syntax error: expected '.' at the end of the triples, found 2"
#guard ttl "@prefix ex: <http://ex.org/> .\nex:s ex:p \"unterminated ." ==
  "inline:2:11: syntax error: unterminated string"
#guard ttl "@PREFIX ex: <http://ex.org/> ." ==
  "inline:1:1: syntax error: expected @prefix or @base, found @PREFIX"
#guard ttl "PREFIX ex: <http://ex.org/> .\nex:a ex:b ex:c ." ==
  "inline:1:29: syntax error: expected a subject, found '.'"
#guard ttl "@prefix ex: <http://ex.org/> .\nex:s ex:p ex:a×b ." ==
  "inline:2:15: syntax error: expected '.' at the end of the triples, found ×b"
#guard ttl "ex:a ex:b ex:c ." == "inline:1:1: syntax error: undefined prefix 'ex:'"
#guard ttl "PREFIX ex: <http://ex.org/>\nGRAPH ex:g { ex:a ex:b ex:c }" ==
  "inline:2:1: syntax error: GRAPH needs a .trig file"
#guard ttl "PREFIX ex: <http://ex.org/>\nex:a ex:b <<( ex:s ex:p ex:o )>> ." ==
  "inline:2:11: syntax error: '<<' is RDF 1.2 syntax, which this version does not read"

#guard ttl (ex ++ "<< ex:s ex:p ex:o >> ex:q ex:r .") ==
  "inline:2:1: syntax error: '<<' is RDF 1.2 syntax, which this version does not read"
#guard ttl r#"VERSION "1.2""# ==
  "inline:1:1: syntax error: VERSION is RDF 1.2 syntax, which this version does not read"
#guard ttl (ex ++ r#"ex:s ex:p "x"@en--ltr ."#) ==
  "inline:2:17: syntax error: " ++
    "a directional language tag is RDF 1.2 syntax, which this version does not read"

#guard ttl (ex ++ r#"ex:s ex:p "1"^^true ."#) ==
  "inline:2:16: syntax error: expected a datatype IRI after '^^', found true"
#guard ttl (ex ++ "ex:s ex:p a .") == "inline:2:11: syntax error: expected an object, found a"
#guard ttl (ex ++ "ex:s ex:p [ ex:q ex:o .") ==
  "inline:2:23: syntax error: expected ']' to close the blank node, found '.'"
#guard ttl (ex ++ "ex:s ex:p ( ex:a") ==
  "inline:2:17: syntax error: expected ')' to close the collection, found the end of the file"
#guard ttl (ex ++ r#"ex:s "p" ex:o ."#) ==
  "inline:2:6: syntax error: expected a predicate, found a string"
#guard ttl (ex ++ r#""s" ex:p ex:o ."#) ==
  "inline:2:1: syntax error: expected a subject, found a string"
#guard ttl (ex ++ "ex:s ex:p \"\"\"open") == "inline:2:11: syntax error: unterminated string"
#guard ttl (ex ++ "ex:s ex:p \"two\nlines\" .") ==
  "inline:2:15: syntax error: line break in a string; use \\n or a triple-quoted string"

#guard Import.Format.ofPath "data/line3.ttl" == some .turtle
#guard Import.Format.ofPath "data/line3.TTL" == some .turtle
#guard Import.Format.ofPath "data/line3.trig" == some .trig
#guard Import.Format.ofPath "data/line3.TriG" == some .trig

open LeanoniaTest.Rdf (dateTimeCases reading)

def xsdPrefix : String := "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n"

def dateTimeObjects : String :=
  ", ".intercalate (dateTimeCases.map fun c => s!"\"{c.lexical}\"^^xsd:{c.datatype}")

def readDateTimes (format : Import.RdfSyntax) (body : String) : String :=
  showParse format (ex ++ xsdPrefix ++ body) (render := (reading ·.object))

#guard readDateTimes .turtle s!"ex:s ex:p {dateTimeObjects} ." ==
  lines (dateTimeCases.map (·.expected))
#guard readDateTimes .trig ("ex:g { ex:s ex:p " ++ dateTimeObjects ++ " }") ==
  lines (dateTimeCases.map (·.expected))

end LeanoniaTest.Turtle
