import Leanonia
import LeanoniaTest.Rdf

namespace LeanoniaTest.JsonLd
open Leanonia

def convert (doc : String) (file : Nat := 1) (render : Rdf.Quad → String := Rdf.Quad.nquads) :
    List String :=
  let src := doc.toUTF8
  match Json.parse "inline.jsonld" src with
  | .error e => [e.show]
  | .ok json =>
    let r := JsonLd.quads file "inline.jsonld" "http://example.org/doc" src json {}
    r.warnings.toList.map Rdf.Warning.show ++ match r.result with
      | .ok qs => qs.toList.map render
      | .error e => [e.show]

def failure (position label message : String) : List String :=
  [s!"inline.jsonld:{position}: {label}: {message}"]

def ex (s : String) : String := s!"<http://example.org/{s}>"
def typed (lexical datatype : String) : String :=
  s!"\"{lexical}\"^^<http://www.w3.org/2001/XMLSchema#{datatype}>"
def rdf (s : String) : String := s!"<http://www.w3.org/1999/02/22-rdf-syntax-ns#{s}>"

def warning (position message : String) : String :=
  s!"inline.jsonld:{position}: warning: {message}"

def undefinedKey (key : String) : String :=
  s!"ignored the key \"{key}\": it does not expand to an IRI " ++
    "(define it in the context or set @vocab)"

def keywordKey (key : String) : String :=
  s!"ignored the key \"{key}\": it has the form of a keyword, and JSON-LD has no keyword {key}"

def noTriple (key iri : String) : String :=
  s!"the key \"{key}\" expands to {iri}, which is not an absolute IRI: it gives no triple, " ++
    "and the nodes in its value are kept"

def languageOnly : String := "ignored a map whose only entry is @language: it has no @value"

def ignoredKeyword (k : String) : String :=
  s!"ignored the keyword {k} in a node object: JSON-LD 1.1 ignores it there"

def withList (body : String) : String :=
  r#"{"@context": {"ex": "http://example.org/",
    "lst": {"@id": "http://example.org/lst", "@container": "@list"}},
  "@id": "http://example.org/s","# ++ "\n  " ++ body ++ "}"

def notNodes (position found : String) : List String :=
  failure position "error"
    s!"invalid reverse property value: a reverse property needs nodes, not {found}"

def badIndex (position : String) : List String :=
  failure position "error" "invalid @index value: @index must be a string"

#guard Import.Format.ofPath "data/line3.jsonld" == some .jsonLd
#guard Import.Format.ofPath "data/Line3.JSON" == some .jsonLd

#guard (convert r#"{
  "@context": {"ex": "http://example.org/", "@vocab": "http://example.org/v#", "@language": "en",
    "id": "@id", "type": "@type",
    "knows": {"@id": "ex:knows", "@type": "@id"},
    "status": {"@id": "ex:status", "@type": "@vocab"}, "Active": "ex:Active",
    "age": {"@id": "ex:age", "@type": "http://www.w3.org/2001/XMLSchema#integer"},
    "code": {"@id": "ex:code", "@language": null}},
  "id": "ex:alice", "type": "Person", "name": "Alice", "knows": "ex:bob",
  "status": "Active", "age": "42", "code": "A-1"
}"#).isPerm [
  s!"{ex "alice"} {rdf "type"} {ex "v#Person"} .",
  s!"{ex "alice"} {ex "v#name"} \"Alice\"@en .",
  s!"{ex "alice"} {ex "knows"} {ex "bob"} .",
  s!"{ex "alice"} {ex "status"} {ex "Active"} .",
  s!"{ex "alice"} {ex "age"} {typed "42" "integer"} .",
  s!"{ex "alice"} {ex "code"} \"A-1\" ."]

#guard (convert r#"{"@context": {"@vocab": "http://example.org/v#",
    "see": {"@id": "http://example.org/see", "@type": "@id"},
    "kind": {"@id": "http://example.org/kind", "@type": "@vocab"}},
  "@id": "http://example.org/a", "see": "b", "kind": "Big"}"#).isPerm [
  s!"{ex "a"} {ex "see"} {ex "b"} .",
  s!"{ex "a"} {ex "kind"} {ex "v#Big"} ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/",
    "see": {"@id": "ex:see", "@type": "@id"}, "whole": "http://example.org/whole",
    "part": {"@id": "http://example.org/part#", "@prefix": false},
    "forced": {"@id": "http://example.org/forced", "@prefix": true}},
  "@id": "ex:a", "see": ["ex:b", "whole:x", "forced:x", "part:x"]}"#).isPerm [
  s!"{ex "a"} {ex "see"} {ex "b"} .",
  s!"{ex "a"} {ex "see"} <whole:x> .",
  s!"{ex "a"} {ex "see"} {ex "forcedx"} .",
  s!"{ex "a"} {ex "see"} <part:x> ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/", "value": "@value",
    "lang": "@language", "graph": "@graph", "list": "@list"},
  "graph": [{"@id": "ex:a", "ex:p": {"value": "x", "lang": "en"}, "ex:q": {"list": ["y"]}}]}"#
  ).isPerm [
  s!"{ex "a"} {ex "p"} \"x\"@en .",
  s!"_:f1-0 {rdf "first"} \"y\" .",
  s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "a"} {ex "q"} _:f1-0 ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/", "comment": null},
  "@id": "ex:a", "comment": "dropped", "@foo": 1, "ex:p": 2}"#) ==
  [warning "2:40" (keywordKey "@foo"), s!"{ex "a"} {ex "p"} {typed "2" "integer"} ."]

#guard (convert r#"{
  "@context": {"@vocab": "http://example.org/v#", "xsd": "http://www.w3.org/2001/XMLSchema#",
    "dec": {"@id": "http://example.org/v#dec", "@type": "xsd:decimal"}},
  "@id": "http://example.org/n",
  "int": 12, "whole": 85.0, "frac": 1.5, "small": 0.1, "big": 1e21, "neg": -0.0, "yes": true,
  "dec": [85.0, 79.9, 2.5e-1], "decText": {"@value": "85.0", "@type": "xsd:decimal"},
  "nick": {"@value": "Ali", "@language": "fr"},
  "date": {"@value": "2026-03-01", "@type": "xsd:date"}
}"#).isPerm [
  s!"{ex "n"} {ex "v#int"} {typed "12" "integer"} .",
  s!"{ex "n"} {ex "v#whole"} {typed "85" "integer"} .",
  s!"{ex "n"} {ex "v#frac"} {typed "1.5E0" "double"} .",
  s!"{ex "n"} {ex "v#small"} {typed "1.0E-1" "double"} .",
  s!"{ex "n"} {ex "v#big"} {typed "1.0E21" "double"} .",
  s!"{ex "n"} {ex "v#neg"} {typed "0" "integer"} .",
  s!"{ex "n"} {ex "v#yes"} {typed "true" "boolean"} .",
  s!"{ex "n"} {ex "v#dec"} {typed "85.0" "decimal"} .",
  s!"{ex "n"} {ex "v#dec"} {typed "79.9" "decimal"} .",
  s!"{ex "n"} {ex "v#dec"} {typed "2.5E-1" "decimal"} .",
  s!"{ex "n"} {ex "v#decText"} {typed "85.0" "decimal"} .",
  s!"{ex "n"} {ex "v#nick"} \"Ali\"@fr .",
  s!"{ex "n"} {ex "v#date"} {typed "2026-03-01" "date"} ."]

#guard (convert r#"{"@context": {"@vocab": "http://example.org/v#",
    "xsd": "http://www.w3.org/2001/XMLSchema#", "dbl": {"@type": "xsd:double"},
    "int": {"@type": "xsd:integer"}, "dec": {"@type": "xsd:decimal"}},
  "@id": "http://example.org/n",
  "n": [-12, 1.0e2, 1E+3, 2.5e-3, 12345678901234567890, 123456789012345678901234, false],
  "dbl": [3, 0.5, 0], "int": [7, 1.5], "dec": [-0.5, 12]}"#).isPerm [
  s!"{ex "n"} {ex "v#n"} {typed "-12" "integer"} .",
  s!"{ex "n"} {ex "v#n"} {typed "100" "integer"} .",
  s!"{ex "n"} {ex "v#n"} {typed "1000" "integer"} .",
  s!"{ex "n"} {ex "v#n"} {typed "2.5E-3" "double"} .",
  s!"{ex "n"} {ex "v#n"} {typed "12345678901234567890" "integer"} .",
  s!"{ex "n"} {ex "v#n"} {typed "1.23456789012345678901234E23" "double"} .",
  s!"{ex "n"} {ex "v#n"} {typed "false" "boolean"} .",
  s!"{ex "n"} {ex "v#dbl"} {typed "3.0E0" "double"} .",
  s!"{ex "n"} {ex "v#dbl"} {typed "5.0E-1" "double"} .",
  s!"{ex "n"} {ex "v#dbl"} {typed "0.0E0" "double"} .",
  s!"{ex "n"} {ex "v#int"} {typed "7" "integer"} .",
  s!"{ex "n"} {ex "v#int"} {typed "1.5E0" "integer"} .",
  s!"{ex "n"} {ex "v#dec"} {typed "-0.5" "decimal"} .",
  s!"{ex "n"} {ex "v#dec"} {typed "12" "decimal"} ."]

#guard (convert r#"{
  "@context": {"ex": "http://example.org/"},
  "@graph": [
    {"@id": "ex:a", "ex:p": "in the default graph"},
    {"@id": "ex:g", "ex:about": "a triple about the graph, in the default graph",
     "@graph": [{"@id": "ex:b", "ex:p": "in graph g"}]},
    {"@graph": {"@id": "ex:c", "ex:p": "in a graph named by a blank node"}}]
}"#).isPerm [
  s!"{ex "a"} {ex "p"} \"in the default graph\" .",
  s!"{ex "b"} {ex "p"} \"in graph g\" {ex "g"} .",
  s!"{ex "g"} {ex "about"} \"a triple about the graph, in the default graph\" .",
  s!"{ex "c"} {ex "p"} \"in a graph named by a blank node\" _:f1-0 ."]

#guard (convert r#"{
  "@context": {"ex": "http://example.org/", "steps": {"@id": "ex:steps", "@container": "@list"}},
  "@id": "ex:recipe",
  "steps": ["mix", ["heat", "stir"], []],
  "ex:tags": {"@set": ["a", "b"]},
  "ex:empty": {"@list": []}
}"#).isPerm [
  s!"_:f1-0 {rdf "first"} \"heat\" .",
  s!"_:f1-0 {rdf "rest"} _:f1-1 .",
  s!"_:f1-1 {rdf "first"} \"stir\" .",
  s!"_:f1-1 {rdf "rest"} {rdf "nil"} .",
  s!"_:f1-2 {rdf "first"} \"mix\" .",
  s!"_:f1-2 {rdf "rest"} _:f1-3 .",
  s!"_:f1-3 {rdf "first"} _:f1-0 .",
  s!"_:f1-3 {rdf "rest"} _:f1-4 .",
  s!"_:f1-4 {rdf "first"} {rdf "nil"} .",
  s!"_:f1-4 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "recipe"} {ex "steps"} _:f1-2 .",
  s!"{ex "recipe"} {ex "tags"} \"a\" .",
  s!"{ex "recipe"} {ex "tags"} \"b\" .",
  s!"{ex "recipe"} {ex "empty"} {rdf "nil"} ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/",
    "xs": {"@id": "ex:xs", "@container": "@list", "@type": "@id"}},
  "@id": "ex:a", "xs": ["b", null, "c"], "ex:one": {"@list": "solo"},
  "ex:vals": {"@list": [{"@value": 1}, {"@value": "x", "@language": "en"}]}}"#).isPerm [
  s!"_:f1-0 {rdf "first"} {ex "b"} .",
  s!"_:f1-0 {rdf "rest"} _:f1-1 .",
  s!"_:f1-1 {rdf "first"} {ex "c"} .",
  s!"_:f1-1 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "a"} {ex "xs"} _:f1-0 .",
  s!"_:f1-2 {rdf "first"} \"solo\" .",
  s!"_:f1-2 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "a"} {ex "one"} _:f1-2 .",
  s!"_:f1-3 {rdf "first"} {typed "1" "integer"} .",
  s!"_:f1-3 {rdf "rest"} _:f1-4 .",
  s!"_:f1-4 {rdf "first"} \"x\"@en .",
  s!"_:f1-4 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "a"} {ex "vals"} _:f1-3 ."]

#guard (convert r#"{
  "@context": {"ex": "http://example.org/", "parent": {"@reverse": "ex:child"}},
  "@id": "ex:kid",
  "parent": [{"@id": "ex:mom"}, {"@id": "ex:dad", "ex:name": "Dad"}],
  "@reverse": {"ex:owns": {"@id": "ex:owner"}}
}"#).isPerm [
  s!"{ex "owner"} {ex "owns"} {ex "kid"} .",
  s!"{ex "dad"} {ex "name"} \"Dad\" .",
  s!"{ex "mom"} {ex "child"} {ex "kid"} .",
  s!"{ex "dad"} {ex "child"} {ex "kid"} ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/",
    "parent": {"@reverse": "ex:child", "@type": "@id"}},
  "@id": "ex:kid", "@reverse": {"parent": "ex:grandkid"}}"#) ==
  [s!"{ex "kid"} {ex "child"} {ex "grandkid"} ."]

#guard (convert r#"{
  "@context": {"ex": "http://example.org/", "@base": "http://example.org/base/",
    "label": {"@id": "ex:label", "@container": "@language"},
    "byYear": {"@id": "ex:reading", "@container": "@index"},
    "meta": "@nest",
    "owner": {"@id": "ex:owner", "@context": {"name": "ex:ownerName"}}},
  "@id": "item/1",
  "label": {"en": "Press", "ko": ["프레스", "압착기"]},
  "byYear": {"2025": {"@id": "_:r1"}, "2026": "high"},
  "meta": {"ex:checked": true},
  "owner": {"@id": "_:r1", "name": "Kim"}
}"#).isPerm [
  s!"{ex "base/item/1"} {ex "checked"} {typed "true" "boolean"} .",
  s!"{ex "base/item/1"} {ex "label"} \"Press\"@en .",
  s!"{ex "base/item/1"} {ex "label"} \"프레스\"@ko .",
  s!"{ex "base/item/1"} {ex "label"} \"압착기\"@ko .",
  s!"{ex "base/item/1"} {ex "reading"} _:f1.r1 .",
  s!"{ex "base/item/1"} {ex "reading"} \"high\" .",
  s!"_:f1.r1 {ex "ownerName"} \"Kim\" .",
  s!"{ex "base/item/1"} {ex "owner"} _:f1.r1 ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/",
    "label": {"@id": "ex:label", "@container": "@language"}, "meta": "@nest", "more": "@nest"},
  "@id": "ex:a",
  "label": {"en": ["Press", null], "@none": "P-1"},
  "meta": {"ex:p": 1, "more": {"ex:q": 2}}}"#).isPerm [
  s!"{ex "a"} {ex "label"} \"Press\"@en .",
  s!"{ex "a"} {ex "label"} \"P-1\" .",
  s!"{ex "a"} {ex "p"} {typed "1" "integer"} .",
  s!"{ex "a"} {ex "q"} {typed "2" "integer"} ."]

#guard convert r#"{"@context": {"@vocab": "http://example.org/v#",
  "meta": {"@id": "@nest", "@context": {"q": "http://example.org/q2"}}},
  "@id": "http://example.org/a", "q": 3}"# ==
  [s!"{ex "a"} {ex "v#q"} {typed "3" "integer"} ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@value": "abc", "@language": "ar", "@direction": "rtl"}}"#) ==
  [s!"{ex "a"} {ex "p"} \"abc\"@ar ."]

#guard convert r#"{"@context": {"@base": "sub/", "ex": "http://example.org/"},
  "@id": "x", "ex:p": "v"}"# == [s!"{ex "sub/x"} {ex "p"} \"v\" ."]

#guard convert r#"{
  "@context": [{"ex": "http://example.org/", "name": "ex:first"}, null,
               {"@vocab": "http://example.org/second#"}],
  "@id": "http://example.org/x", "name": "now from @vocab"
}"# == [s!"{ex "x"} {ex "second#name"} \"now from @vocab\" ."]

#guard convert r#"{"@context": [{"@base": "http://example.org/other/"}, null,
    {"ex": "http://example.org/"}],
  "@id": "x", "ex:p": "v"}"# == [s!"{ex "x"} {ex "p"} \"v\" ."]

#guard convert r#"{"@context": [{"@protected": true, "name": "http://example.org/name"},
    {"name": "http://example.org/name"}],
  "@id": "http://example.org/a", "name": "x"}"# == [s!"{ex "a"} {ex "name"} \"x\" ."]

#guard (convert r#"{"@context": {"@protected": true, "ex": "http://example.org/", "name": "ex:name",
    "owner": {"@id": "ex:owner", "@context": {"name": "ex:ownerName"}}},
  "@id": "ex:a", "name": "A", "owner": {"@id": "ex:kim", "name": "Kim"}}"#).isPerm [
  s!"{ex "a"} {ex "name"} \"A\" .",
  s!"{ex "kim"} {ex "ownerName"} \"Kim\" .",
  s!"{ex "a"} {ex "owner"} {ex "kim"} ."]

#guard convert r#"{"@context": [{"@version": 1.1}, {"@version": 1.10},
    {"@version": 11e-1, "ex": "http://example.org/"}],
  "@id": "ex:a", "ex:p": true}"# == [s!"{ex "a"} {ex "p"} {typed "true" "boolean"} ."]

def blankLabels : String := r#"{"@context": {"ex": "http://example.org/"},
  "@id": "_:b0", "ex:p": {"@id": "_:a.b"}, "ex:q": {"ex:r": 1}}"#

#guard (convert blankLabels 1).isPerm [
  s!"_:f1.b0 {ex "p"} _:f1.a_46_b .",
  s!"_:f1-0 {ex "r"} {typed "1" "integer"} .",
  s!"_:f1.b0 {ex "q"} _:f1-0 ."]
#guard (convert blankLabels 2).isPerm [
  s!"_:f2.b0 {ex "p"} _:f2.a_46_b .",
  s!"_:f2-0 {ex "r"} {typed "1" "integer"} .",
  s!"_:f2.b0 {ex "q"} _:f2-0 ."]

#guard convert r#"{
  "@context": [{"@protected": true, "name": "http://example.org/name"},
               {"name": "http://example.org/other"}],
  "name": "x"
}"# ==
  failure "3:17" "error" "protected term redefinition: \"name\" is protected"
#guard convert r#"{"@context": [{"@protected": true, "name": "http://example.org/name"},
  {"name": "http://example.org/name"}, {"name": "http://example.org/other"}],
  "@id": "http://example.org/a", "name": "x"}"# ==
  failure "2:41" "error" "protected term redefinition: \"name\" is protected"
#guard convert r#"{"@context": [{"@protected": true, "ex": "http://example.org/"}, null],
  "@id": "http://example.org/a"}"# ==
  failure "1:66" "error" "invalid context nullification: the active context has protected terms"
#guard convert r#"{"@context": {"@version": 1.0}, "@id": "http://example.org/a"}"# ==
  failure "1:27" "error" "invalid @version value: only 1.1 is allowed"
#guard convert r#"{"@context": {"@version": "1.1"}, "@id": "http://example.org/a"}"# ==
  failure "1:27" "error" "invalid @version value: only 1.1 is allowed"
#guard convert r#"{"@context": {"@base": null, "ex": "http://example.org/"},
  "@id": "x", "ex:p": "v"}"# ==
  failure "2:10" "error" "\"x\" is a relative IRI and there is no base to resolve it against"
#guard convert r#"{"@context": {"ctx": "@context"}, "@id": "http://example.org/a"}"# ==
  failure "1:22" "error" "invalid keyword alias: @context cannot be aliased"
#guard convert r#"{"@context": {"id": "@id"},
  "id": "http://example.org/a", "@id": "http://example.org/b"}"# ==
  failure "2:33" "error" "colliding keywords: @id is given twice"
#guard convert r#"{"@context": {"ex": "http://example.org/", "parent": {"@reverse": "ex:child"}},
  "@id": "ex:kid", "parent": "Mom"}"# ==
  failure "2:30" "error"
    "invalid reverse property value: a reverse property needs nodes, not literals"
#guard convert r#"{"@context": {"ex": "http://example.org/", "child": {"@reverse": "ex:parent"}},
  "@id": "ex:kid", "child": {"@list": [{"@id": "ex:mom"}]}}"# == notNodes "2:29" "lists"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:kid", "@reverse": {"ex:parent": {"@list": [{"@id": "ex:mom"}]}}}"# ==
  notNodes "2:46" "lists"
#guard convert r#"{"@context": {"ex": "http://example.org/", "child": {"@reverse": "ex:parent"}},
  "@id": "ex:kid", "child": [{"@id": "ex:dad"}, {"@list": []}]}"# == notNodes "2:49" "lists"
#guard convert r#"{"@context": {"ex": "http://example.org/",
    "kids": {"@id": "ex:parent", "@container": "@list"}},
  "@id": "ex:kid", "@reverse": {"kids": [{"@id": "ex:mom"}]}}"# == notNodes "3:41" "lists"
#guard convert r#"{"@context": {"ex": "http://example.org/", "child": {"@reverse": "ex:parent"}},
  "@id": "ex:kid", "@reverse": {"child": "Mom"}}"# == notNodes "2:42" "literals"
#guard convert r#"{"@context": {"ex": "http://example.org/", "child": {"@reverse": "ex:parent"}},
  "@id": "ex:kid", "@reverse": {"child": {"@list": [{"@id": "ex:mom"}]}}}"# ==
  notNodes "2:42" "lists"
#guard convert r#"{"@context": {"ex": "http://example.org/", "child": {"@reverse": "ex:parent"}},
  "@id": "ex:kid", "@reverse": {"child": {"@id": "ex:mom"}}}"# ==
  [s!"{ex "kid"} {ex "parent"} {ex "mom"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/", "child": "ex:parent"},
  "@id": "ex:kid", "child": {"@list": [{"@id": "ex:mom"}]}}"#).isPerm [
  s!"_:f1-0 {rdf "first"} {ex "mom"} .",
  s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "kid"} {ex "parent"} _:f1-0 ."]
#guard convert r#"{"@context": {"ex": "http://example.org/",
    "kids": {"@id": "ex:kids", "@container": "@list"}},
  "@id": "ex:a", "kids": {"@value": null}}"# == []
#guard convert r#"{"@context": {"ex": "http://example.org/",
    "kids": {"@id": "ex:kids", "@container": "@list"}},
  "@id": "ex:a", "kids": [{"@value": null}]}"# == [s!"{ex "a"} {ex "kids"} {rdf "nil"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/",
    "kids": {"@id": "ex:kids", "@container": "@list"}},
  "@id": "ex:a", "@reverse": {"kids": {"@value": null}}}"# == []
#guard convert r#"{"@context": {"ex": "http://example.org/",
    "kids": {"@id": "ex:kids", "@container": "@list"}},
  "@id": "ex:a", "@reverse": {"kids": {"@value": "x"}}}"# == notNodes "3:39" "lists"
#guard convert r#"{"@context": {"ex": "http://example.org/", "meta": "@nest"},
  "@id": "ex:a", "meta": {"@id": "ex:b"}}"# ==
  failure "2:27" "not supported" "@id inside a nested object (the value of a @nest key)"
#guard convert r#"{"@context": {"ex": "http://example.org/", "meta": "@nest"},
  "@id": "ex:a", "meta": "text"}"# ==
  failure "2:26" "error" "invalid @nest value: expected an object"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:q": {"@value": "x", "@direction": "up"}}"# ==
  failure "2:56" "error" "invalid base direction: expected \"ltr\", \"rtl\" or null"
#guard convert r#"{"@context": {"@direction": "up", "ex": "http://example.org/"},
  "@id": "ex:a"}"# ==
  failure "1:29" "error" "invalid base direction: expected \"ltr\", \"rtl\" or null"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "p": {"@id": "ex:p", "@direction": "up"}}, "@id": "ex:a", "p": "x"}"# ==
  failure "2:38" "error" "invalid base direction: expected \"ltr\", \"rtl\" or null"
#guard convert r#"{"@context": {"@vocab": "http://example.org/v#"}, "@id": "http://example.org/a",
  "p": {"@context": {"@vocab": null}, "q": 1}}"# ==
  [warning "2:39" (undefinedKey "q"), s!"{ex "a"} {ex "v#p"} _:f1-0 ."]
#guard convert
    r#"{"@context": {"ex": "http://example.org/"}, "@id": "ex:a", "ex:p": 1, "temprature": 85}"# ==
  [warning "1:71" (undefinedKey "temprature"), s!"{ex "a"} {ex "p"} {typed "1" "integer"} ."]

#guard convert r#"{"@context": {"id": "@id"}, "id": "http://example.org/a",
  "@type": "http://example.org/K"}"# == [s!"{ex "a"} {rdf "type"} {ex "K"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/", "note": null},
  "@id": "ex:a", "note": {"@id": "ex:b", "ex:p": 1}, "ex:q": 2}"# ==
  [s!"{ex "a"} {ex "q"} {typed "2" "integer"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "@comment": {"@id": "ex:b", "ex:p": 1}, "ex:q": 2}"# ==
  [warning "2:18" (keywordKey "@comment"), s!"{ex "a"} {ex "q"} {typed "2" "integer"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "temprature": {"@id": "ex:b", "ex:p": 1}, "ex:q": 2}"# ==
  [warning "2:18" (undefinedKey "temprature"), s!"{ex "a"} {ex "q"} {typed "2" "integer"} ."]
#guard convert r#"{"@context": {"@vocab": "_:", "ex": "http://example.org/"},
  "@id": "ex:a", "p": {"@id": "ex:b", "ex:q": 1}}"# ==
  [warning "2:18" (noTriple "p" "_:p"), s!"{ex "b"} {ex "q"} {typed "1" "integer"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/", "p": "_:b"},
  "@id": "ex:a", "p": {"@id": "ex:c", "ex:q": 1}}"# ==
  [warning "2:18" (noTriple "p" "_:b"), s!"{ex "c"} {ex "q"} {typed "1" "integer"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "_:p": [{"@id": "ex:c", "ex:q": 1}, "text"]}"# ==
  [warning "2:18" (noTriple "_:p" "_:p"), s!"{ex "c"} {ex "q"} {typed "1" "integer"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/",
    "parent": {"@reverse": "_:b"}, "p": "_:b"},
  "@id": "ex:kid", "parent": {"@id": "ex:mom", "ex:name": "Mom"},
  "@reverse": {"p": {"@id": "ex:dad", "ex:name": "Dad"}}}"#).isPerm [
  warning "3:20" (noTriple "parent" "_:b"),
  warning "4:16" (noTriple "p" "_:b"),
  s!"{ex "mom"} {ex "name"} \"Mom\" .",
  s!"{ex "dad"} {ex "name"} \"Dad\" ."]
#guard convert r#"{"@context": {"parent": {"@reverse": "_:b"}},
  "@id": "http://example.org/kid", "parent": "Mom"}"# ==
  warning "2:36" (noTriple "parent" "_:b") :: failure "2:46" "error"
    "invalid reverse property value: a reverse property needs nodes, not literals"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "a/b:c": {"@id": "ex:c", "ex:q": 1}}"# ==
  [warning "2:18" (noTriple "a/b:c" "a/b:c"), s!"{ex "c"} {ex "q"} {typed "1" "integer"} ."]
#guard (convert r#"{"@context": {"@vocab": "http://example.org/v#", "ex": "http://example.org/",
    "name": "ex:name"},
  "@id": "ex:a", "name": "A", "ex:p": 1, "q": 2, "exx:r": 3}"#).isPerm [
  s!"{ex "a"} {ex "name"} \"A\" .",
  s!"{ex "a"} {ex "p"} {typed "1" "integer"} .",
  s!"{ex "a"} {ex "v#q"} {typed "2" "integer"} .",
  s!"{ex "a"} <exx:r> {typed "3" "integer"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/"}, "@graph": [
  {"@id": "ex:a", "temprature": 1, "ex:p": 1},
  {"@id": "ex:b", "temprature": 2, "ex:p": 2}]}"#).isPerm [
  warning "2:19" (undefinedKey "temprature"),
  s!"{ex "a"} {ex "p"} {typed "1" "integer"} .",
  s!"{ex "b"} {ex "p"} {typed "2" "integer"} ."]

#guard convert r#"{"@context": {"ex": "http://example.org/"}, "@id": "ex:a",
  "_:p": {"@list": [1, {"@id": "ex:n", "ex:q": 2}]}}"# ==
  [warning "2:3" (noTriple "_:p" "_:p"), s!"{ex "n"} {ex "q"} {typed "2" "integer"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/",
    "p": {"@id": "_:p", "@container": "@list"}},
  "@graph": [{"@id": "ex:a", "p": [1, {"@id": "ex:n", "ex:q": 2}]},
    {"@id": "ex:b", "p": {"@id": "ex:m", "ex:q": 3}}, {"@id": "ex:c", "p": 4}]}"#).isPerm [
  warning "3:30" (noTriple "p" "_:p"),
  s!"{ex "n"} {ex "q"} {typed "2" "integer"} .",
  s!"{ex "m"} {ex "q"} {typed "3" "integer"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/"}, "@id": "ex:a",
  "_:p": {"@list": [{"@id": "ex:n", "ex:l": {"@list": [1]}}]}}"#).isPerm [
  warning "2:3" (noTriple "_:p" "_:p"),
  s!"_:f1-0 {rdf "first"} {typed "1" "integer"} .",
  s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "n"} {ex "l"} _:f1-0 ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/"}, "@id": "ex:a",
  "_:p": {"@list": [1]}, "ex:p": {"@list": [1]}}"#).isPerm [
  warning "2:3" (noTriple "_:p" "_:p"),
  s!"_:f1-0 {rdf "first"} {typed "1" "integer"} .",
  s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "a"} {ex "p"} _:f1-0 ."]

#guard (convert r#"{"@context": {"ex": "http://example.org/vocab#"},
 "@id": "http://example.org/test",
 "ex:test": {"@value": "test", "@language": "en"},
 "ex:drop-lang-only": {"@language": "en"},
 "ex:keep-full-value": {"@value": "only value"}}"#).isPerm [
  warning "4:24" languageOnly,
  s!"{ex "test"} {ex "vocab#test"} \"test\"@en .",
  s!"{ex "test"} {ex "vocab#keep-full-value"} \"only value\" ."]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:s", "ex:p": [{"@language": "en"}, "z"]}"# ==
  [warning "2:28" languageOnly, s!"{ex "s"} {ex "p"} \"z\" ."]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@list": [{"@language": "en"}]}}"# ==
  [warning "2:38" languageOnly, s!"{ex "a"} {ex "p"} {rdf "nil"} ."]
#guard convert r#"{"@context": {"ex": "http://example.org/", "parent": {"@reverse": "ex:child"}},
  "@id": "ex:kid", "parent": {"@language": "en"}}"# == [warning "2:31" languageOnly]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:kid", "@reverse": {"ex:child": {"@language": "en"}}}"# ==
  [warning "2:46" languageOnly]
#guard convert r#"[{"@language": "en"},
  {"@id": "http://example.org/a", "http://example.org/p": "v"}]"# ==
  [warning "1:3" languageOnly, s!"{ex "a"} {ex "p"} \"v\" ."]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@language": 5}}"# ==
  failure "2:40" "error" "invalid language-tagged string: @language must be a string"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@language": "en", "@id": "http://example.org/x"}}"# ==
  [warning "2:27" (ignoredKeyword "@language"), s!"{ex "a"} {ex "p"} {ex "x"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@language": "en", "http://example.org/p": "v"}}"#).isPerm [
  warning "2:27" (ignoredKeyword "@language"),
  s!"_:f1-0 {ex "p"} \"v\" .", s!"{ex "a"} {ex "p"} _:f1-0 ."]
#guard convert r#"{"@context": {"myproperty": "http://example.com/myproperty"},
  "myproperty": {"@value": null}}"# == []
#guard convert r#"{"@context": {"ex": "http://example.org/"}, "@language": "en"}"# ==
  [warning "1:45" languageOnly]
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@graph": [{"@language": "en"}, {"@id": "ex:a", "ex:p": "v"}]}"# ==
  [warning "2:15" languageOnly, s!"{ex "a"} {ex "p"} \"v\" ."]
#guard convert r#"{"@set": [{"@language": "en"},
  {"@id": "http://example.org/a", "http://example.org/p": "v"}]}"# ==
  [warning "1:12" languageOnly, s!"{ex "a"} {ex "p"} \"v\" ."]
#guard convert r#"{"@context": {"ex": "http://example.org/", "lang": "@language"},
  "@id": "ex:a", "ex:p": {"lang": "en"}, "ex:q": {"@language": "fr"}}"# ==
  [warning "2:27" languageOnly]
#guard (convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@language": "en", "temprature": 1}}"#).isPerm [
  warning "2:46" (undefinedKey "temprature"), warning "2:27" languageOnly]

#guard convert (withList r#""ex:p": {"@language": "en", "@id": "http://example.org/x"}"#) ==
  [warning "4:12" (ignoredKeyword "@language"), s!"{ex "s"} {ex "p"} {ex "x"} ."]
#guard (convert (withList r#""ex:p": {"@language": "en", "ex:q": "v"}"#)).isPerm [
  warning "4:12" (ignoredKeyword "@language"),
  s!"_:f1-0 {ex "q"} \"v\" .", s!"{ex "s"} {ex "p"} _:f1-0 ."]
#guard (convert (withList r#""ex:p": {"@language": "en", "@type": "ex:T"}"#)).isPerm [
  warning "4:12" (ignoredKeyword "@language"),
  s!"_:f1-0 {rdf "type"} {ex "T"} .", s!"{ex "s"} {ex "p"} _:f1-0 ."]
#guard convert (withList r#""ex:p": {"@language": "en", "@index": "i"}"#) ==
  [warning "4:12" (ignoredKeyword "@language"), s!"{ex "s"} {ex "p"} _:f1-0 ."]
#guard convert (withList r#""ex:p": {"@direction": "ltr", "@id": "http://example.org/x"}"#) ==
  [warning "4:12" (ignoredKeyword "@direction"), s!"{ex "s"} {ex "p"} {ex "x"} ."]
#guard convert (withList r#""ex:p": {"@direction": "up", "@id": "http://example.org/x"}"#) ==
  failure "4:26" "error" "invalid base direction: @direction must be \"ltr\" or \"rtl\""
#guard convert (withList r#""ex:p": {"@language": 5, "@id": "http://example.org/x"}"#) ==
  failure "4:25" "error" "invalid language-tagged string: @language must be a string"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "http://example.org/a", "@language": "en", "ex:p": "v"}"# ==
  [warning "2:34" (ignoredKeyword "@language"), s!"{ex "a"} {ex "p"} \"v\" ."]
#guard (convert (withList r#""@vocab": "http://example.org/v#", "ex:p": "v", "q": "w""#)).isPerm [
  warning "4:3" (ignoredKeyword "@vocab"), warning "4:51" (undefinedKey "q"),
  s!"{ex "s"} {ex "p"} \"v\" ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/"}, "@graph": [
  {"@id": "http://example.org/a", "@language": "en", "ex:p": "v"},
  {"@id": "http://example.org/b", "@language": "fr", "ex:p": "w"}]}"#).isPerm [
  warning "2:35" (ignoredKeyword "@language"),
  s!"{ex "a"} {ex "p"} \"v\" .", s!"{ex "b"} {ex "p"} \"w\" ."]
#guard convert (withList r#""ex:p": [{"@language": "en"},
  {"@language": "en", "@id": "http://example.org/x"}]"#) ==
  [warning "4:13" languageOnly, warning "5:4" (ignoredKeyword "@language"),
   s!"{ex "s"} {ex "p"} {ex "x"} ."]

#guard convert (withList r#""ex:p": "v", "@nest": {"@language": "en"}"#) ==
  [warning "4:26" (ignoredKeyword "@language"), s!"{ex "s"} {ex "p"} \"v\" ."]
#guard convert (withList r#""@nest": {"@type": "ex:T"}"#) == [s!"{ex "s"} {rdf "type"} {ex "T"} ."]
#guard convert (withList r#""@nest": {"@index": "i", "ex:q": "v"}"#) ==
  [s!"{ex "s"} {ex "q"} \"v\" ."]
#guard convert (withList r#""@nest": {"@id": "http://example.org/x"}"#) ==
  failure "4:13" "not supported" "@id inside a nested object (the value of a @nest key)"
#guard convert (withList r#""@nest": {"@value": "x"}"#) ==
  failure "4:13" "error" "invalid @nest value: @value cannot be used in a nested object"
#guard convert (withList r#""@nest": {"@direction": "up"}"#) ==
  failure "4:27" "error" "invalid base direction: @direction must be \"ltr\" or \"rtl\""
#guard convert (withList r#""@nest": {"@reverse": {"ex:q": {"@id": "http://example.org/x"}}}"#) ==
  failure "4:13" "not supported" "@reverse inside a nested object (the value of a @nest key)"
#guard convert (withList r#""@nest": {"@graph": [{"@id": "http://example.org/x"}]}"#) ==
  failure "4:13" "not supported" "@graph inside a nested object (the value of a @nest key)"
#guard convert (withList r#""@nest": {"@included": [{"@id": "http://example.org/x"}]}"#) ==
  failure "4:13" "not supported" "@included inside a nested object (the value of a @nest key)"
#guard convert (withList r#""@nest": {"@list": ["a"]}"#) ==
  failure "4:13" "error" "invalid @nest value: @list cannot be used in a nested object"
#guard convert (withList r#""@nest": {"@set": ["a"]}"#) ==
  failure "4:13" "error" "invalid @nest value: @set cannot be used in a nested object"
#guard convert (withList r#""@nest": null"#) ==
  failure "4:12" "error" "invalid @nest value: expected an object"
#guard convert (withList r#""@nest": {"@type": null}"#) ==
  failure "4:22" "error" "invalid type value: expected a string"
#guard convert (withList r#""@nest": {"@index": 5}"#) == badIndex "4:23"

#guard (convert (withList r#""ex:p": {"@list": [["b"]]}"#)).isPerm [
  s!"_:f1-0 {rdf "first"} \"b\" .", s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "s"} {ex "p"} _:f1-0 ."]
#guard (convert (withList r#""ex:p": {"@list": [["a", ["b"]], "c"]}"#)).isPerm [
  s!"_:f1-0 {rdf "first"} \"a\" .", s!"_:f1-0 {rdf "rest"} _:f1-1 .",
  s!"_:f1-1 {rdf "first"} \"b\" .", s!"_:f1-1 {rdf "rest"} _:f1-2 .",
  s!"_:f1-2 {rdf "first"} \"c\" .", s!"_:f1-2 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "s"} {ex "p"} _:f1-0 ."]
#guard (convert (withList r#""lst": [["b"]]"#)).isPerm [
  s!"_:f1-0 {rdf "first"} \"b\" .", s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"_:f1-1 {rdf "first"} _:f1-0 .", s!"_:f1-1 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "s"} {ex "lst"} _:f1-1 ."]
#guard (convert (withList r#""lst": {"@list": [["b"]]}"#)).isPerm [
  s!"_:f1-0 {rdf "first"} \"b\" .", s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"_:f1-1 {rdf "first"} _:f1-0 .", s!"_:f1-1 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "s"} {ex "lst"} _:f1-1 ."]
#guard (convert (withList r#""lst": [{"@list": [["b"]]}]"#)).isPerm [
  s!"_:f1-0 {rdf "first"} \"b\" .", s!"_:f1-0 {rdf "rest"} {rdf "nil"} .",
  s!"_:f1-1 {rdf "first"} _:f1-0 .", s!"_:f1-1 {rdf "rest"} {rdf "nil"} .",
  s!"_:f1-2 {rdf "first"} _:f1-1 .", s!"_:f1-2 {rdf "rest"} {rdf "nil"} .",
  s!"{ex "s"} {ex "lst"} _:f1-2 ."]

#guard convert r#"{"@id": "http://example.org/s", "@list": [1], "http://example.org/p": 2}"# ==
  [warning "1:33" (ignoredKeyword "@list"), s!"{ex "s"} {ex "p"} {typed "2" "integer"} ."]
#guard convert r#"{"@graph": [
  {"@id": "http://example.org/s", "@list": [1], "http://example.org/p": 2}]}"# ==
  [warning "2:35" (ignoredKeyword "@list"), s!"{ex "s"} {ex "p"} {typed "2" "integer"} ."]
#guard convert r#"{"@list": ["a"]}"# == []
#guard convert r#"{"@list": ["a"], "@index": "i"}"# == []
#guard convert r#"{"@list": ["a"], "@language": "en"}"# ==
  [warning "1:2" (ignoredKeyword "@list"), warning "1:18" (ignoredKeyword "@language")]
#guard convert r#"{"@value": "x", "@language": "en"}"# == []
#guard convert r#"{"@value": "x", "http://example.org/p": "v"}"# ==
  failure "1:17" "error" "invalid value object: properties cannot be used here"
#guard convert r#"{"@set": [{"@id": "http://example.org/a", "http://example.org/p": "v"}],
  "@index": "i"}"# == [s!"{ex "a"} {ex "p"} \"v\" ."]
#guard convert r#"{"@set": [{"@id": "http://example.org/a"}], "http://example.org/q": "w"}"# ==
  failure "1:45" "error" "invalid set object: properties cannot be used here"
#guard convert r#"{"@set": [{"@id": "http://example.org/a"}], "@language": "en"}"# ==
  failure "1:45" "error" "invalid set object: @language cannot be used here"

#guard convert (withList r#""@index": 5"#) == badIndex "4:13"
#guard convert (withList r#""ex:p": {"@value": "x", "@index": 5}"#) == badIndex "4:37"
#guard convert (withList r#""ex:p": {"@list": ["a"], "@index": 5}"#) == badIndex "4:38"
#guard convert (withList r#""ex:p": {"@set": ["a"], "@index": 5}"#) == badIndex "4:37"
#guard convert (withList r#""@type": null"#) ==
  failure "4:12" "error" "invalid type value: expected a string"
#guard (convert r#"{"@context": {"name": "http://example.org/outer"},
  "@id": "http://example.org/a", "name": "A",
  "@reverse": {"@context": {"kid": "http://example.org/kid", "name": "http://example.org/inner"},
    "kid": {"@id": "http://example.org/b", "name": "B"}}}"#).isPerm [
  s!"{ex "a"} {ex "outer"} \"A\" .",
  s!"{ex "b"} {ex "inner"} \"B\" .",
  s!"{ex "b"} {ex "kid"} {ex "a"} ."]
#guard (convert r#"{"@context": {"ex": "http://example.org/", "lang": "@language"}, "@graph": [
  {"@id": "http://example.org/a", "lang": "en", "ex:p": "v"},
  {"@id": "http://example.org/b", "@language": "fr", "ex:p": "w"}]}"#).isPerm [
  warning "2:35" (ignoredKeyword "@language"),
  s!"{ex "a"} {ex "p"} \"v\" .", s!"{ex "b"} {ex "p"} \"w\" ."]

#guard convert r#"{"@context": {"ex": "http://example.org/", "@label": "ex:label"},
  "@id": "ex:a", "ex:p": 1}"# ==
  [warning "1:44" "ignored the term \"@label\": it has the form of a keyword",
   s!"{ex "a"} {ex "p"} {typed "1" "integer"} ."]
#guard (convert r#"{"@context": {"@vocab": "http://example.org/v#", "ex": "http://example.org/",
    "p": "@foo", "q": {"@id": "@bar"}, "parent": {"@reverse": "@baz"}},
  "@id": "ex:a", "p": "x", "q": "y", "parent": {"@id": "ex:b"}}"#).isPerm [
  warning "2:10" "ignored the term \"p\": its @id \"@foo\" has the form of a keyword",
  warning "2:31" "ignored the term \"q\": its @id \"@bar\" has the form of a keyword",
  warning "2:63" "ignored the term \"parent\": its @reverse \"@baz\" has the form of a keyword",
  s!"{ex "a"} {ex "v#p"} \"x\" .",
  s!"{ex "a"} {ex "v#q"} \"y\" .",
  s!"{ex "a"} {ex "v#parent"} {ex "b"} ."]
#guard convert r#"{"@context": [{"p": "http://example.org/p"}, {"p": "@foo"}],
  "@id": "http://example.org/a", "p": 1}"# ==
  [warning "1:52" "ignored the term \"p\": its @id \"@foo\" has the form of a keyword"]
#guard convert r#"{"@context": [{"@vocab": "http://example.org/v#", "p": "http://example.org/p"},
  {"p": "@foo"}], "@id": "http://example.org/a", "p": 1}"# ==
  [warning "2:9" "ignored the term \"p\": its @id \"@foo\" has the form of a keyword",
   s!"{ex "a"} {ex "v#p"} {typed "1" "integer"} ."]
#guard convert r#"{"@context": [{"p": {"@reverse": "http://example.org/p"}},
    {"p": {"@reverse": "@foo"}}],
  "@id": "http://example.org/a", "p": {"@id": "http://example.org/b"}}"# ==
  [warning "2:24" "ignored the term \"p\": its @reverse \"@foo\" has the form of a keyword"]
#guard convert r#"{"@context": [{"@vocab": "http://example.org/v#",
    "p": {"@reverse": "http://example.org/p"}}, {"p": {"@reverse": "@foo"}}],
  "@id": "http://example.org/a", "p": {"@id": "http://example.org/b"}}"# ==
  [warning "2:68" "ignored the term \"p\": its @reverse \"@foo\" has the form of a keyword",
   s!"{ex "a"} {ex "v#p"} {ex "b"} ."]
#guard convert r#"{"@context": {"p": "a/b:c"}, "@id": "http://example.org/a"}"# ==
  failure "1:20" "error" "invalid IRI mapping: \"a/b:c\" is not an IRI"
#guard convert r#"{"@context": {"p": {"@reverse": "a/b:c"}}, "@id": "http://example.org/a"}"# ==
  failure "1:33" "error" "invalid IRI mapping: \"a/b:c\" is not an IRI"
#guard convert r#"{"@context": {"p": {"@reverse": "@type"}}, "@id": "http://example.org/a"}"# ==
  failure "1:33" "error" "invalid IRI mapping: \"@type\" is not an IRI"
#guard convert r#"{"@context": "http://www.w3.org/ns/csvw", "url": "readings.csv"}"# ==
  failure "1:14" "error" ("the context http://www.w3.org/ns/csvw marks CSVW metadata; " ++
    "pass the CSV file it describes instead")

#guard convert r#"{"@context": "https://schema.org/", "name": "Press 1"}"# ==
  failure "1:14" "not supported" ("the remote context <https://schema.org/>; leanonia reads " ++
    "no network, so save the context next to the document and refer to it by a relative path")
#guard convert r#"{"@context": {"@import": "base.jsonld"}, "@id": "http://example.org/a"}"# ==
  failure "1:26" "not supported" "@import; copy the terms of the imported context into this one"
#guard convert r#"{"@context": {"@propagate": false}, "@id": "http://example.org/a"}"# ==
  failure "1:29" "not supported" "@propagate: false"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "byId": {"@id": "ex:member", "@container": "@id"}},
  "@id": "ex:team", "byId": {"ex:kim": {"ex:name": "Kim"}}}"# ==
  failure "3:29" "not supported" "@container @id"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "byType": {"@id": "ex:m", "@container": "@type"}},
  "@id": "ex:t", "byType": {"ex:K": {"@id": "ex:k"}}}"# ==
  failure "3:28" "not supported" "@container @type"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "inGraph": {"@id": "ex:m", "@container": "@graph"}},
  "@id": "ex:t", "inGraph": {"@id": "ex:k"}}"# ==
  failure "3:29" "not supported" "@container @graph"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "byLang": {"@id": "ex:m", "@container": "@index", "@index": "ex:lang"}},
  "@id": "ex:t", "byLang": {"en": {"@id": "ex:k"}}}"# ==
  failure "3:28" "not supported" "@index in a term definition (a property-valued index)"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "data": {"@id": "ex:data", "@type": "@json"}},
  "@id": "ex:a", "data": {"any": "json"}}"# ==
  failure "3:26" "not supported" "@json literals"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "ex:p": {"@value": {"x": 1}, "@type": "@json"}}"# ==
  failure "2:56" "not supported" "@json literals"
#guard convert r#"{"@context": {"ex": "http://example.org/",
  "Press": {"@id": "ex:Press", "@context": {"size": "ex:pressSize"}}},
  "@id": "ex:p1", "@type": "Press", "size": 3}"# ==
  failure "3:28" "not supported" "a type-scoped context (the type \"Press\" has its own @context)"
#guard convert r#"{"@context": {"ex": "http://example.org/", "more": "@nest"},
  "@id": "ex:a", "more": {"@context": {"q": "ex:q2"}, "q": 3}}"# ==
  failure "2:27" "not supported" "@context inside a nested object (the value of a @nest key)"
#guard convert r#"{"@context": {"@vocab": "http://example.org/v#",
  "meta": {"@id": "@nest", "@context": {"q": "http://example.org/q2"}}},
  "@id": "http://example.org/a", "meta": {"q": 3}}"# ==
  failure "3:34" "not supported" "a scoped context on the term \"meta\", which stands for @nest"
#guard convert r#"{"@context": {"@vocab": "http://example.org/v#", "nest": "@nest",
  "meta": {"@id": "nest", "@context": {"q": "http://example.org/q2"}}},
  "@id": "http://example.org/a", "meta": {"q": 3}}"# ==
  failure "3:34" "not supported" "a scoped context on the term \"meta\", which stands for @nest"
#guard convert r#"{"@context": {"ex": "http://example.org/"},
  "@id": "ex:a", "@included": [{"@id": "ex:b"}]}"# ==
  failure "2:18" "not supported" "@included"

#guard convert r#"{"@context": {"ex": "http://example.org/"},
 "@id": "ex:a",
 "ex:p": [1, 2,]}"# ==
  failure "3:16" "syntax error" "expected a JSON value, found ']'"

def jsonld (name : String) : String := "LeanoniaTest/data/jsonld/" ++ name

def readLines (path : String) : IO (List String) := do
  let read ← Import.read [{ path }]
  let warnings := read.warnings.toList.map (·.show)
  match read.result with
  | .ok input => pure (warnings ++ input.quads.toList.map Rdf.Quad.nquads)
  | .error errors => pure (warnings ++ errors.map (·.show))

def expectLines (path : String) (expected : List String) : IO Unit := do
  let got ← readLines path
  unless got.isPerm expected do
    throw <| .userError s!"{path} gave {got}, expected {expected}"

#eval do
  let doc ← Import.fileIri (jsonld "chain.jsonld")
  expectLines (jsonld "chain.jsonld") [
    s!"<{doc}#press> {ex "name"} \"Press 1\" .",
    s!"{ex "kim"} {ex "ownerName"} \"Kim\" .",
    s!"<{doc}#press> {ex "owner"} {ex "kim"} ."]
#eval expectLines (jsonld "plain.json") [s!"{ex "plain"} {ex "format"} \"json\" ."]
#eval expectLines (jsonld "warned.jsonld") [
  s!"{jsonld "context/warned.jsonld"}:4:5: warning: " ++
    "ignored the term \"@note\": it has the form of a keyword",
  s!"{jsonld "warned.jsonld"}:5:3: warning: {undefinedKey "temprature"}",
  s!"{ex "a"} {ex "label"} \"A\" ."]

#eval expectLines (jsonld "uses-bad.jsonld")
  [s!"{jsonld "context/bad.jsonld"}:4:47: error: " ++
    "invalid language mapping: expected a string or null"]
#eval expectLines (jsonld "scoped-error.jsonld")
  [s!"{jsonld "context/scoped.jsonld"}:4:85: error: invalid container mapping: [@sets]"]
#eval expectLines (jsonld "uses-broken.jsonld")
  [s!"{jsonld "context/broken.jsonld"}:4:3: syntax error: " ++
    "expected a key in double quotes, found '}'"]
#eval expectLines (jsonld "cycle.jsonld")
  [s!"{jsonld "context/cycle-b.jsonld"}:1:14: error: " ++
    "recursive context inclusion: cycle-a.jsonld includes itself"]
#eval do
  let got ← readLines (jsonld "missing.jsonld")
  let cause := s!"{jsonld "missing.jsonld"}:1:14: error: " ++
    "cannot read the context file context/nowhere.jsonld: "
  unless got.length == 1 && got.all (·.startsWith cause) do
    throw <| IO.userError s!"a missing context file gave {got}"

open LeanoniaTest.Rdf (dateTimeCases reading)

def dateTimeValues : String :=
  ", ".intercalate (dateTimeCases.map fun c =>
    "{\"@value\": \"" ++ c.lexical ++ "\", \"@type\": \"xsd:" ++ c.datatype ++ "\"}")

#guard convert (r#"{"@context": {"xsd": "http://www.w3.org/2001/XMLSchema#"},
  "@id": "http://example.org/s", "http://example.org/p": ["# ++ dateTimeValues ++ "]}")
    (render := (reading ·.object)) ==
  dateTimeCases.map (·.expected)

#guard (convert r#"{"@context": {"xsd": "http://www.w3.org/2001/XMLSchema#",
    "at": {"@id": "http://example.org/at", "@type": "xsd:dateTimeStamp"}},
  "@id": "http://example.org/s", "at": "2024-01-01T09:00:00+09:00",
  "http://example.org/plain": "2024-01-01T09:00:00+09:00"}"# (render := (reading ·.object))).isPerm
  ["2024-01-01T00:00:00Z dateTime", "string 2024-01-01T09:00:00+09:00"]

end LeanoniaTest.JsonLd
