import Leanonia
import Library
import Plant
import Caffeine

namespace LeanoniaTest.Cli
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def acq (s : String) : IRI := ⟨"http://example.org/library/acquisition#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

namespace Base

inductive Class where
  | member | item
  deriving DecidableEq, Repr

inductive Property where
  | name
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes/default#"
  Class := Class
  Property := Property
  classes := [.member, .item]
  properties := [.name]
  classIri
    | .member => lib "Member"
    | .item => lib "Item"
  propertyIri | .name => lib "name"
  range | .name => .string

end Base

namespace Acquisition

inductive Class where
  | order
  deriving DecidableEq, Repr

inductive Property where
  | vendor
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "acquisition"
  shapeNamespace := "http://example.org/library/shapes/acquisition#"
  Class := Class
  Property := Property
  classes := [.order]
  properties := [.vendor]
  classIri | .order => acq "Order"
  propertyIri | .vendor => acq "vendor"
  range | .vendor => .string

end Acquisition

inductive Aspect where
  | acquisition
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "library"
  base := Base.schema
  Aspect := Aspect
  aspects := [.acquisition]
  schema | .acquisition => Acquisition.schema
  graphIri | .acquisition => ⟨"http://example.org/library/graph/acquisition"⟩
  prefixes := [("ex", "http://example.org/library/data#")]

namespace Broken

inductive Class where
  | book | volume
  deriving DecidableEq, Repr

inductive Property where
  | title
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.book, .volume]
  properties := [.title]
  classIri | .book | .volume => lib "Book"
  propertyIri | .title => lib "title"
  range | .title => .string

end Broken

abbrev broken : Ontology := .single "broken" Broken.schema

structure Output where
  stdout : String
  stderr : String
  code : UInt32
  deriving BEq, Repr

def capture (act : IO UInt32) : IO Output := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let code ← IO.withStdout (.ofBuffer out) <| IO.withStderr (.ofBuffer err) act
  let text (b : IO.FS.Stream.Buffer) := String.fromUTF8! b.data
  return { stdout := text (← out.get), stderr := text (← err.get), code }

def expect (act : IO UInt32) (expected : Output) : IO Unit := do
  let actual ← capture act
  unless actual == expected do
    throw <| .userError s!"expected {repr expected}, got {repr actual}"

#eval expect (cli ontology {} ["vocab"])
  { stdout :=
      "default\tclass\thttp://example.org/library#Member\n" ++
      "default\tclass\thttp://example.org/library#Item\n" ++
      "default\tproperty\thttp://example.org/library#name\n" ++
      "acquisition\tclass\thttp://example.org/library/acquisition#Order\n" ++
      "acquisition\tproperty\thttp://example.org/library/acquisition#vendor\n"
    stderr := ""
    code := 0 }

def usageLine : String :=
  "usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] " ++
    "[--strict-vocabulary] | <exe> classify [<file> [--context <graph IRI>]]... [--json] | " ++
    "<exe> query [<query name or number> [<file> [--context <graph IRI>]]...] | " ++
    "<exe> quads (<file> [--context <graph IRI>])... | " ++
    "<exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...] | " ++
    "<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], " ++
    "where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>\n"

def usageOutput : Output := { stdout := "", stderr := usageLine, code := 2 }

def argumentError (message : String) : Output :=
  { stdout := "", stderr := message ++ "\n" ++ usageLine, code := 2 }

#eval expect (cli ontology {} []) usageOutput
#eval expect (cli ontology {} ["nope"]) usageOutput
#eval expect (cli ontology {} ["vocab", "--json"]) usageOutput
#eval expect (cli ontology {} ["check", "--yaml"]) (argumentError "unknown option --yaml")
#eval expect (cli ontology {} ["check", "x.ttl", "--yaml"]) (argumentError "unknown option --yaml")
#eval expect (cli ontology {} ["--json"]) usageOutput
#eval expect (cli ontology {} ["check", "--json", "--json"]) (argumentError "--json is given twice")
#eval expect (cli ontology {} ["check", "--json", "x.ttl", "--json"])
  (argumentError "--json is given twice")

def acquisition : String := "http://example.org/library/graph/acquisition"
def noFileBefore : String :=
  "--context names the graph of the file before it, and no file comes before it"

#eval expect (cli ontology {} ["check", "--context", acquisition, "x.csv"])
  (argumentError noFileBefore)
#eval expect (cli ontology {} ["check", "--json", "--context", acquisition])
  (argumentError noFileBefore)
#eval expect (cli ontology {} ["check", "x.csv", "--context"])
  (argumentError "--context after x.csv needs a graph IRI")
#eval expect (cli ontology {} ["quads", "x.csv", "--context"])
  (argumentError "--context after x.csv needs a graph IRI")
#eval expect (cli ontology {} ["check", "x.csv", "--context", "acquisition"])
  (argumentError "--context needs an absolute graph IRI, not \"acquisition\"")
#eval expect
    (cli ontology {} ["check", "x.csv", "--context", acquisition, "--context", acquisition])
  (argumentError "x.csv has two --context options")
#eval expect (cli ontology {} ["check", "--verbose", "--context"])
  (argumentError "unknown option --verbose")
#eval expect (cli ontology {} ["check", "--verbose", "--context", acquisition])
  (argumentError "unknown option --verbose")

def brokenOutput : Output where
  stdout := ""
  stderr :=
    "default: duplicate class IRI http://example.org/library#Book\n" ++
    "default: duplicate class name Book\n"
  code := 2

#eval expect (cli broken {} ["vocab"]) brokenOutput
#eval expect (cli broken {} []) brokenOutput
#eval expect (cli broken {} ["check"]) brokenOutput
#eval expect (cli broken {} ["check", "--json"]) brokenOutput

def flagged : Records ontology where
  base := [
    node (ex "ann") [.member] [has .name "Ann"],
    node (ex "bob") [.member] [.raw .name (.filled (.node (ex "carol")))],
    node (ex "book_1") [.item] [void .name (ex "v_name")] ]
  aspects | .acquisition => [node (ex "order_1") [.order] [has .vendor "Acme", absent .vendor]]

def flaggedTable : String :=
  "checked: 4 entities in 2 contexts (default, acquisition)\n" ++
  "violations: 2\n" ++
  "  context      entity      rule                detail\n" ++
  "  default      ex:bob      range(name)         value ex:carol fails range string\n" ++
  "  acquisition  ex:order_1  consistent(vendor)  absent together with \"Acme\"\n" ++
  "pending: 1\n" ++
  "  context  entity     void       detail\n" ++
  "  default  ex:book_1  ex:v_name  waiting for an event to fill name\n"

#eval expect (cli ontology { data := flagged } ["check"])
  { stdout := flaggedTable, stderr := "", code := 1 }

#eval expect (cli ontology { data := flagged } ["check", "--json"])
  { stdout :=
      "{\n" ++
      "  \"contexts\": [\"default\", \"acquisition\"],\n" ++
      "  \"entities\": 4,\n" ++
      "  \"violations\": [\n" ++
      "    {\"context\": \"default\", \"entity\": \"http://example.org/library/data#bob\", " ++
        "\"rule\": \"range(name)\", \"detail\": \"value ex:carol fails range string\"},\n" ++
      "    {\"context\": \"acquisition\", " ++
        "\"entity\": \"http://example.org/library/data#order_1\", " ++
        "\"rule\": \"consistent(vendor)\", \"detail\": \"absent together with \\\"Acme\\\"\"}\n" ++
      "  ],\n" ++
      "  \"pending\": [\n" ++
      "    {\"context\": \"default\", \"entity\": \"http://example.org/library/data#book_1\", " ++
        "\"void\": \"http://example.org/library/data#v_name\", " ++
        "\"property\": \"http://example.org/library#name\"}\n" ++
      "  ]\n" ++
      "}\n"
    stderr := ""
    code := 1 }

def waiting : Records ontology where
  base := [node (ex "book_1") [.item] [void .name (ex "v_name")]]

#eval expect (cli ontology { data := waiting } ["check"])
  { stdout :=
      "checked: 1 entity in 2 contexts (default, acquisition)\n" ++
      "violations: 0\n" ++
      "pending: 1\n" ++
      "  context  entity     void       detail\n" ++
      "  default  ex:book_1  ex:v_name  waiting for an event to fill name\n"
    stderr := ""
    code := 0 }

def clean : Records ontology where
  base := [node (ex "ann") [.member] [has .name "Ann"]]
  aspects | .acquisition => [node (ex "order_1") [.order] [has .vendor "Acme"]]

#eval expect (cli ontology { data := clean } ["check"])
  { stdout :=
      "checked: 2 entities in 2 contexts (default, acquisition)\n" ++
      "violations: 0\n" ++
      "pending: 0\n"
    stderr := ""
    code := 0 }

#eval expect (cli ontology { data := clean } ["check", "--json"])
  { stdout :=
      "{\n" ++
      "  \"contexts\": [\"default\", \"acquisition\"],\n" ++
      "  \"entities\": 2,\n" ++
      "  \"violations\": [],\n" ++
      "  \"pending\": []\n" ++
      "}\n"
    stderr := ""
    code := 0 }

def data (name : String) : String := "LeanoniaTest/data/" ++ name

#eval expect (cli ontology {} ["quads", data "sample.nt", data "sample.nq"])
  { stdout :=
      "<http://example.org/s> <http://example.org/p> \"o\" .\n" ++
      "_:f1.b <http://example.org/p> \"café\"@fr .\n" ++
      "_:f2.b <http://example.org/p> \"in a graph\" <http://example.org/g> .\n"
    stderr := ""
    code := 0 }

#eval expect (cli ontology {} ["quads", data "sample.ttl", data "sample.trig"])
  { stdout :=
      "<http://example.org/s> <http://example.org/p> \"o\" .\n" ++
      "_:f1.b <http://example.org/p> \"café\"@fr .\n" ++
      "_:f2.b <http://example.org/p> \"in a graph\" <http://example.org/g> .\n"
    stderr := ""
    code := 0 }

#eval expect (cli ontology {} ["quads", data "notes.txt"])
  { stdout := ""
    stderr := "LeanoniaTest/data/notes.txt: unknown format " ++
      "(use .nt, .nq, .ttl, .trig, .jsonld, .json, .csv)\n"
    code := 2 }

def outsideCsv (path : String) : String :=
  s!"{path}: --context applies to CSV files; " ++
    "name the graph inside a TriG, N-Quads or JSON-LD file\n"

#eval expect (cli ontology {} ["check", data "members.ttl", "--context", acquisition])
  { stdout := "", stderr := outsideCsv (data "members.ttl"), code := 2 }
#eval expect (cli ontology {} ["check", data "members.ttl", "--context", acquisition,
    data "orders.trig", "--json"])
  { stdout := "", stderr := outsideCsv (data "members.ttl"), code := 2 }
#eval expect
    (cli ontology {} ["quads", data "sample.nt", data "sample.nq", "--context", acquisition])
  { stdout := "", stderr := outsideCsv (data "sample.nq"), code := 2 }

#eval expect (cli ontology {} ["check", data "members.ttl", "--context",
    "http://example.org/library/graph/finance"])
  { stdout := ""
    stderr := "--context http://example.org/library/graph/finance names no context of library; " ++
      s!"use one of: {acquisition}\n"
    code := 2 }

def orders : String := data "csvw/orders.csv"

def inAcquisition (subject predicate object : String) : String :=
  s!"<http://example.org/library/data#{subject}> {predicate} {object} <{acquisition}> .\n"

def vendor : String := "<http://example.org/library/acquisition#vendor>"
def isOrder (subject : String) : String :=
  inAcquisition subject "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>"
    "<http://example.org/library/acquisition#Order>"

#eval expect (cli ontology {} ["quads", orders, "--context", acquisition])
  { stdout :=
      inAcquisition "order_2" vendor "\"Acme\"" ++ isOrder "order_2" ++
      inAcquisition "order_3" vendor "<http://example.org/hrdf-core#Absent>" ++
      isOrder "order_3" ++
      s!"_:f1-0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> " ++
        s!"<http://example.org/hrdf-core#Unknown> <{acquisition}> .\n" ++
      inAcquisition "order_4" vendor "_:f1-0" ++ isOrder "order_4"
    stderr := ""
    code := 0 }

#eval expect (cli ontology {} ["check", orders, "--context", acquisition])
  { stdout :=
      "read: 7 quads, 1 context (acquisition)\n" ++
      "checked: 3 entities in 2 contexts (default, acquisition)\n" ++
      "violations: 0\n" ++
      "pending: 0\n" ++
      "unknown vocabulary: 0\n"
    stderr := ""
    code := 0 }

#eval expect (cli ontology {} ["check", orders, "--context", acquisition,
    data "members.ttl", "--context", acquisition])
  { stdout := "", stderr := outsideCsv (data "members.ttl"), code := 2 }

#eval expect (cli ontology {} ["check", data "csvw/lonely.csv"])
  { stdout := ""
    stderr := "LeanoniaTest/data/csvw/lonely.csv: no CSVW metadata describes this file " ++
      "(looked for LeanoniaTest/data/csvw/lonely.csv-metadata.json and " ++
      "LeanoniaTest/data/csvw/csv-metadata.json)\n"
    code := 2 }

#eval expect (cli ontology {} ["check", data "csvw/misspelled.csv"])
  { stdout := ""
    stderr := "LeanoniaTest/data/csvw/misspelled.csv-metadata.json:4:3: warning: " ++
      "ignored the property \"tableschema\" in a table: CSVW does not define it there\n" ++
      "LeanoniaTest/data/csvw/misspelled.csv-metadata.json:1:1: error: " ++
      "the table has no tableSchema\n"
    code := 2 }

#eval expect (cli ontology {} ["quads", data "csvw/malformed.csv"])
  { stdout :=
      "<http://example.org/a1> <http://example.org/units> \"twelve\" .\n" ++
      "<http://example.org/a2> <http://example.org/units> " ++
        "\"7\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n"
    stderr := "LeanoniaTest/data/csvw/malformed.csv:2:4: warning: read the cell \"twelve\" " ++
      "as a string: it is not a valid integer (column \"units\")\n"
    code := 0 }

abbrev solo : Ontology := .single "solo" Base.schema

#eval expect (cli solo {} ["quads", data "members.ttl", "--context", acquisition])
  { stdout := ""
    stderr := s!"--context {acquisition} names no context of solo; " ++
      "solo has only the default context\n"
    code := 2 }

def brokenNt : String :=
  "LeanoniaTest/data/broken.nt:2:47: syntax error: " ++
    "<o> is relative; N-Triples and N-Quads need absolute IRIs\n"

#eval expect (cli ontology {} ["quads", data "sample.nt", data "broken.nt"])
  { stdout := "", stderr := brokenNt, code := 2 }

#eval expect (cli ontology {} ["quads", data "broken.nt", data "broken.nq"])
  { stdout := ""
    stderr := brokenNt ++
      "LeanoniaTest/data/broken.nq:1:73: syntax error: " ++
        "expected '.' at the end of the statement, found the end of the line\n"
    code := 2 }

#eval expect (cli ontology {} ["quads"]) usageOutput
#eval expect (cli ontology {} ["quads", "--json", data "sample.nt"]) usageOutput
#eval expect (cli ontology {} ["quads", data "sample.nt", "--json"]) usageOutput

#eval expect (cli ontology {} ["check", data "members.ttl"])
  { stdout :=
      "read: 2 quads, 1 context (default)\n" ++
      "checked: 1 entity in 2 contexts (default, acquisition)\n" ++
      "violations: 0\n" ++
      "pending: 0\n" ++
      "unknown vocabulary: 0\n"
    stderr := ""
    code := 0 }

#eval expect (cli ontology {} ["check", "--json", data "members.ttl"])
  { stdout :=
      "{\n" ++
      "  \"read\": {\"quads\": 2, \"contexts\": [\"default\"], \"unknownGraphs\": 0},\n" ++
      "  \"contexts\": [\"default\", \"acquisition\"],\n" ++
      "  \"entities\": 1,\n" ++
      "  \"violations\": [],\n" ++
      "  \"pending\": [],\n" ++
      "  \"unknown\": []\n" ++
      "}\n"
    stderr := ""
    code := 0 }

#eval expect (cli ontology {} ["check", data "members.ttl", data "orders.trig"])
  { stdout :=
      "read: 10 quads, 2 contexts (default, acquisition)\n" ++ flaggedTable ++
        "unknown vocabulary: 0\n"
    stderr := ""
    code := 1 }

#eval expect (cli ontology {} ["check", data "orders.trig", "--json"])
  { stdout :=
      "{\n" ++
      "  \"read\": {\"quads\": 8, \"contexts\": [\"default\", \"acquisition\"], " ++
        "\"unknownGraphs\": 0},\n" ++
      "  \"contexts\": [\"default\", \"acquisition\"],\n" ++
      "  \"entities\": 3,\n" ++
      "  \"violations\": [\n" ++
      "    {\"context\": \"default\", \"entity\": \"http://example.org/library/data#bob\", " ++
        "\"rule\": \"range(name)\", \"detail\": \"value ex:carol fails range string\"},\n" ++
      "    {\"context\": \"acquisition\", " ++
        "\"entity\": \"http://example.org/library/data#order_1\", " ++
        "\"rule\": \"consistent(vendor)\", \"detail\": \"absent together with \\\"Acme\\\"\"}\n" ++
      "  ],\n" ++
      "  \"pending\": [\n" ++
      "    {\"context\": \"default\", \"entity\": \"http://example.org/library/data#book_1\", " ++
        "\"void\": \"http://example.org/library/data#v_name\", " ++
        "\"property\": \"http://example.org/library#name\"}\n" ++
      "  ],\n" ++
      "  \"unknown\": []\n" ++
      "}\n"
    stderr := ""
    code := 1 }

#eval expect (cli ontology {} ["check", data "events.ttl"])
  { stdout :=
      "read: 6 quads, 1 context (default)\n" ++
      "checked: 1 entity in 2 contexts (default, acquisition)\n" ++
      "violations: 1\n" ++
      "  context  entity   rule    detail\n" ++
      "  -        ex:ev_1  import  an event fills one slot with one value; " ++
        "found 1 hrdf:fills and 2 hrdf:with\n" ++
      "pending: 1\n" ++
      "  context  entity     void        detail\n" ++
      "  default  ex:book_2  ex:v_title  waiting for an event to fill name\n" ++
      "unknown vocabulary: 0\n"
    stderr := ""
    code := 1 }

def vocabularyHead : String :=
  "read: 11 quads, 2 contexts (default, acquisition), 1 unknown graph\n" ++
  "checked: 3 entities in 2 contexts (default, acquisition)\n"

#eval expect (cli ontology {} ["check", data "vocabulary.trig"])
  { stdout := vocabularyHead ++
      "violations: 1\n" ++
      "  context      entity      rule        detail\n" ++
      "  acquisition  ex:order_1  vocabulary  " ++
        "predicate http://example.org/library#name, declared in default\n" ++
      "pending: 0\n" ++
      "unknown vocabulary: 2\n" ++
      "  context  iri                                       used as    uses  first entity\n" ++
      "  default  http://example.org/library#nickname       predicate  3     ex:ann\n" ++
      "  -        http://example.org/library/graph/finance  graph      1     ex:order_1\n"
    stderr := ""
    code := 1 }

def vocabularyJsonHead : String :=
  "{\n" ++
  "  \"read\": {\"quads\": 11, \"contexts\": [\"default\", \"acquisition\"], " ++
    "\"unknownGraphs\": 1},\n" ++
  "  \"contexts\": [\"default\", \"acquisition\"],\n" ++
  "  \"entities\": 3,\n"

#eval expect (cli ontology {} ["check", data "vocabulary.trig", "--json"])
  { stdout := vocabularyJsonHead ++
      "  \"violations\": [\n" ++
      "    {\"context\": \"acquisition\", " ++
        "\"entity\": \"http://example.org/library/data#order_1\", \"rule\": \"vocabulary\", " ++
        "\"detail\": \"predicate http://example.org/library#name, declared in default\"}\n" ++
      "  ],\n" ++
      "  \"pending\": [],\n" ++
      "  \"unknown\": [\n" ++
      "    {\"context\": \"default\", \"iri\": \"http://example.org/library#nickname\", " ++
        "\"usedAs\": \"predicate\", \"uses\": 3, " ++
        "\"entity\": \"http://example.org/library/data#ann\"},\n" ++
      "    {\"context\": \"-\", \"iri\": \"http://example.org/library/graph/finance\", " ++
        "\"usedAs\": \"graph\", \"uses\": 1, " ++
        "\"entity\": \"http://example.org/library/data#order_1\"}\n" ++
      "  ]\n" ++
      "}\n"
    stderr := ""
    code := 1 }

#eval expect (cli ontology {} ["check", "--strict-vocabulary", data "vocabulary.trig"])
  { stdout := vocabularyHead ++
      "violations: 4\n" ++
      "  context      entity                                    rule        detail\n" ++
      "  default      ex:ann                                    vocabulary  " ++
        "unknown predicate http://example.org/library#nickname\n" ++
      "  default      ex:bob                                    vocabulary  " ++
        "unknown predicate http://example.org/library#nickname\n" ++
      "  acquisition  ex:order_1                                vocabulary  " ++
        "predicate http://example.org/library#name, declared in default\n" ++
      "  -            http://example.org/library/graph/finance  vocabulary  " ++
        "unknown graph, 1 quad not checked\n" ++
      "pending: 0\n"
    stderr := ""
    code := 1 }

#eval expect (cli ontology {} ["check", data "vocabulary.trig", "--json", "--strict-vocabulary"])
  { stdout := vocabularyJsonHead ++
      "  \"violations\": [\n" ++
      "    {\"context\": \"default\", \"entity\": \"http://example.org/library/data#ann\", " ++
        "\"rule\": \"vocabulary\", " ++
        "\"detail\": \"unknown predicate http://example.org/library#nickname\"},\n" ++
      "    {\"context\": \"default\", \"entity\": \"http://example.org/library/data#bob\", " ++
        "\"rule\": \"vocabulary\", " ++
        "\"detail\": \"unknown predicate http://example.org/library#nickname\"},\n" ++
      "    {\"context\": \"acquisition\", " ++
        "\"entity\": \"http://example.org/library/data#order_1\", \"rule\": \"vocabulary\", " ++
        "\"detail\": \"predicate http://example.org/library#name, declared in default\"},\n" ++
      "    {\"context\": \"-\", \"entity\": \"http://example.org/library/graph/finance\", " ++
        "\"rule\": \"vocabulary\", \"detail\": \"unknown graph, 1 quad not checked\"}\n" ++
      "  ],\n" ++
      "  \"pending\": [],\n" ++
      "  \"unknown\": []\n" ++
      "}\n"
    stderr := ""
    code := 1 }

def strictNeedsFiles : String :=
  "--strict-vocabulary needs files: the Lean data has no unknown vocabulary"

#eval expect (cli ontology {} ["check", "--strict-vocabulary"]) (argumentError strictNeedsFiles)
#eval expect (cli ontology {} ["check", "--json", "--strict-vocabulary"])
  (argumentError strictNeedsFiles)
#eval expect (cli ontology {} ["check", "--strict-vocabulary", data "vocabulary.trig",
  "--strict-vocabulary"]) (argumentError "--strict-vocabulary is given twice")

#eval expect (cli ontology {} ["check", data "members.ttl", data "broken.nt"])
  { stdout := "", stderr := brokenNt, code := 2 }

#eval expect (cli ontology {} ["check", data "notes.txt"])
  { stdout := ""
    stderr := "LeanoniaTest/data/notes.txt: unknown format " ++
      "(use .nt, .nq, .ttl, .trig, .jsonld, .json, .csv)\n"
    code := 2 }

#eval do
  let missing ← capture (cli ontology {} ["check", data "missing.ttl"])
  unless missing.code == 2 && missing.stdout.isEmpty &&
      missing.stderr.startsWith "LeanoniaTest/data/missing.ttl: cannot read the file: " do
    throw <| IO.userError s!"a missing file gave {repr missing}"

#eval expect (cli ontology {} ["classify", "--strict-vocabulary"])
  (argumentError "--strict-vocabulary belongs to check")

#eval expect (cli ontology {} ["classify", data "members.ttl", "--context",
    "http://example.org/library/graph/finance"])
  { stdout := ""
    stderr := "--context http://example.org/library/graph/finance names no context of library; " ++
      s!"use one of: {acquisition}\n"
    code := 2 }

#eval do
  let missing ← capture (cli ontology {} ["classify", data "missing.ttl"])
  unless missing.code == 2 && missing.stdout.isEmpty &&
      missing.stderr.startsWith "LeanoniaTest/data/missing.ttl: cannot read the file: " do
    throw <| IO.userError s!"a missing file gave {repr missing}"

namespace Run

def library (records : Records Library.ontology) (args : List String) : IO UInt32 :=
  cli Library.ontology { Library.app with data := records } args

def failure (lines : List String) : Output :=
  { stdout := "", stderr := String.join (lines.map (· ++ "\n")), code := 2 }

def checkout3 : List String := ["checkout", "event=ex:ev_checkout_3", "loan=ex:loan_3",
  "member=ex:alice", "item=ex:book_2", "due=2026-05-01"]

def elevenRules : String :=
  "checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), " ++
    "consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), " ++
    "range(dueDate), loan-limit, item-one-loan)\n"

def submitted3 : String :=
  "step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 " ++
    "due=2026-05-01\n" ++
  "result: accepted\n" ++ elevenRules ++
  "events: 1\n" ++
  "  event             status   fills  begins     ends\n" ++
  "  ex:ev_checkout_3  pending  -      ex:loan_3  -\n" ++
  "changes: 0\n"

def committed3 : String :=
  submitted3 ++
  "step 2: commit ex:ev_checkout_3\n" ++
  "result: accepted\n" ++ elevenRules ++
  "events: 1\n" ++
  "  event             status     fills  begins     ends\n" ++
  "  ex:ev_checkout_3  committed  -      ex:loan_3  -\n" ++
  "changes: 4\n" ++
  "  context  entity     slot      before  after\n" ++
  "  default  ex:loan_3  type      -       lib:Loan\n" ++
  "  default  ex:loan_3  item      -       ex:book_2\n" ++
  "  default  ex:loan_3  borrower  -       ex:alice\n" ++
  "  default  ex:loan_3  dueDate   -       2026-05-01\n" ++
  "run: accepted, 2 steps\n"

#eval expect
    (library Library.records ("run" :: checkout3 ++ ["--then", "commit", "ex:ev_checkout_3"]))
  { stdout := committed3, stderr := "", code := 0 }

#eval expect (library {} ("run" :: checkout3 ++
    ["--then", "commit", "ex:ev_checkout_3", "examples/library/library.ttl"]))
  { stdout := committed3, stderr := "", code := 0 }

#eval expect
    (library Library.records ("run" :: checkout3 ++ ["--then", "abort", "ex:ev_checkout_3"]))
  { stdout := submitted3 ++
      "step 2: abort ex:ev_checkout_3\n" ++
      "result: accepted\n" ++
      "checked: 0 rules\n" ++
      "events: 1\n" ++
      "  event             status   fills  begins     ends\n" ++
      "  ex:ev_checkout_3  aborted  -      ex:loan_3  -\n" ++
      "changes: 0\n" ++
      "run: accepted, 2 steps\n"
    stderr := ""
    code := 0 }

def elevenRulesJson : String :=
  "[{\"context\": \"default\", \"rule\": \"slot(item)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"consistent(item)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"range(item)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"slot(borrower)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"consistent(borrower)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"range(borrower)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"slot(dueDate)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"consistent(dueDate)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"range(dueDate)\"}, " ++
  "{\"context\": \"default\", \"rule\": \"loan-limit\"}, " ++
  "{\"context\": \"default\", \"rule\": \"item-one-loan\"}]"

def loan3Change (property after : String) : String :=
  "{\"context\": \"default\", \"entity\": \"http://example.org/library/data#loan_3\", " ++
    s!"\"property\": \"{property}\", \"before\": [], \"after\": [\"{after}\"]}"

#eval expect (library Library.records
    ("run" :: checkout3 ++ ["--then", "commit", "ex:ev_checkout_3", "--json"]))
  { stdout :=
      "{\n" ++
      "  \"steps\": [\n" ++
      "  {\n" ++
      "    \"step\": \"checkout\",\n" ++
      "    \"arguments\": [" ++
        "{\"name\": \"event\", \"value\": \"http://example.org/library/data#ev_checkout_3\"}, " ++
        "{\"name\": \"loan\", \"value\": \"http://example.org/library/data#loan_3\"}, " ++
        "{\"name\": \"member\", \"value\": \"http://example.org/library/data#alice\"}, " ++
        "{\"name\": \"item\", \"value\": \"http://example.org/library/data#book_2\"}, " ++
        "{\"name\": \"due\", \"value\": \"2026-05-01\"}],\n" ++
      "    \"result\": \"accepted\",\n" ++
      "    \"rules\": " ++ elevenRulesJson ++ ",\n" ++
      "    \"events\": [{\"event\": \"http://example.org/library/data#ev_checkout_3\", " ++
        "\"status\": \"pending\", \"fills\": [], " ++
        "\"begins\": [\"http://example.org/library/data#loan_3\"], \"ends\": []}],\n" ++
      "    \"changes\": [],\n" ++
      "    \"reasons\": []\n" ++
      "  },\n" ++
      "  {\n" ++
      "    \"step\": \"commit\",\n" ++
      "    \"arguments\": " ++
        "[{\"name\": \"event\", \"value\": \"http://example.org/library/data#ev_checkout_3\"}],\n" ++
      "    \"result\": \"accepted\",\n" ++
      "    \"rules\": " ++ elevenRulesJson ++ ",\n" ++
      "    \"events\": [{\"event\": \"http://example.org/library/data#ev_checkout_3\", " ++
        "\"status\": \"committed\", \"fills\": [], " ++
        "\"begins\": [\"http://example.org/library/data#loan_3\"], \"ends\": []}],\n" ++
      "    \"changes\": [" ++
        loan3Change "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
          "http://example.org/library#Loan" ++ ", " ++
        loan3Change "http://example.org/library#item" "http://example.org/library/data#book_2" ++
          ", " ++
        loan3Change "http://example.org/library#borrower" "http://example.org/library/data#alice" ++
          ", " ++
        loan3Change "http://example.org/library#dueDate" "2026-05-01" ++ "],\n" ++
      "    \"reasons\": []\n" ++
      "  }\n" ++
      "  ],\n" ++
      "  \"result\": \"accepted\"\n" ++
      "}\n"
    stderr := ""
    code := 0 }

def overLimit : Records Library.ontology :=
  { Library.records with
    base := Library.records.base ++ ([
      node (ex "book_6") [.item] [has .title "Persuasion"],
      node (ex "book_7") [.item] [has .title "Middlemarch"],
      node (ex "loan_6") [.loan]
        [has .item (ex "book_6"), has .borrower (ex "alice"), has .dueDate ⟨2026, 5, 10⟩],
      node (ex "loan_7") [.loan]
        [has .item (ex "book_7"), has .borrower (ex "alice"), has .dueDate ⟨2026, 5, 20⟩]] :
      List (Entry Library.schema))
    events := Library.records.events ++ [{ id := ex "ev_checkout_6", begins := [ex "loan_6"] },
      { id := ex "ev_checkout_7", begins := [ex "loan_7"] }]
    statuses := Library.records.statuses ++
      [(ex "ev_checkout_6", .committed), (ex "ev_checkout_7", .committed)] }

def checkout5 : List String := ["checkout", "event=ex:ev_checkout_5", "loan=ex:loan_5",
  "member=ex:alice", "item=ex:book_2", "due=2026-06-01"]

def rejected5 : String :=
  "step 1: checkout event=ex:ev_checkout_5 loan=ex:loan_5 member=ex:alice item=ex:book_2 " ++
    "due=2026-06-01\n" ++
  "result: rejected\n" ++ elevenRules ++
  "events: 1\n" ++
  "  event             status    fills  begins     ends\n" ++
  "  ex:ev_checkout_5  rejected  -      ex:loan_5  -\n" ++
  "reasons: 1\n" ++
  "  context  entity    rule        detail\n" ++
  "  default  ex:alice  loan-limit  " ++
    "a member may hold at most 2 loans (3 values, at most 2 allowed)\n"

#eval expect (library overLimit ("run" :: checkout5))
  { stdout := rejected5 ++ "run: rejected at step 1 of 1\n", stderr := "", code := 1 }

#eval expect (library overLimit ("run" :: checkout5 ++ ["--then", "commit", "ex:ev_checkout_5"]))
  { stdout := rejected5 ++ "run: rejected at step 1 of 2\n", stderr := "", code := 1 }

#eval expect (library overLimit ("run" :: checkout5 ++ ["--json"]))
  { stdout :=
      "{\n" ++
      "  \"steps\": [\n" ++
      "  {\n" ++
      "    \"step\": \"checkout\",\n" ++
      "    \"arguments\": [" ++
        "{\"name\": \"event\", \"value\": \"http://example.org/library/data#ev_checkout_5\"}, " ++
        "{\"name\": \"loan\", \"value\": \"http://example.org/library/data#loan_5\"}, " ++
        "{\"name\": \"member\", \"value\": \"http://example.org/library/data#alice\"}, " ++
        "{\"name\": \"item\", \"value\": \"http://example.org/library/data#book_2\"}, " ++
        "{\"name\": \"due\", \"value\": \"2026-06-01\"}],\n" ++
      "    \"result\": \"rejected\",\n" ++
      "    \"rules\": " ++ elevenRulesJson ++ ",\n" ++
      "    \"events\": [{\"event\": \"http://example.org/library/data#ev_checkout_5\", " ++
        "\"status\": \"rejected\", \"fills\": [], " ++
        "\"begins\": [\"http://example.org/library/data#loan_5\"], \"ends\": []}],\n" ++
      "    \"changes\": [],\n" ++
      "    \"reasons\": [{\"context\": \"default\", " ++
        "\"entity\": \"http://example.org/library/data#alice\", \"rule\": \"loan-limit\", " ++
        "\"detail\": \"a member may hold at most 2 loans (3 values, at most 2 allowed)\"}]\n" ++
      "  }\n" ++
      "  ],\n" ++
      "  \"result\": \"rejected\"\n" ++
      "}\n"
    stderr := ""
    code := 1 }

def fourteenRules : String :=
  "checked: 14 rules (default: slot(item), consistent(item), range(item), slot(borrower), " ++
    "consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), " ++
    "range(dueDate), slot(recipient), consistent(recipient), range(recipient), loan-limit, " ++
    "item-one-loan)\n"

#eval expect (library Library.beforeHandOver ["run", "handOver", "event=ex:ev_handover_2",
    "loan=ex:loan_2", "reservation=ex:reservation_1", "member=ex:bob", "due=2026-04-01",
    "--then", "commit", "ex:ev_handover_2"])
  { stdout :=
      "step 1: handOver event=ex:ev_handover_2 loan=ex:loan_2 reservation=ex:reservation_1 " ++
        "member=ex:bob due=2026-04-01\n" ++
      "result: accepted\n" ++ fourteenRules ++
      "events: 1\n" ++
      "  event             status   fills                     begins     ends\n" ++
      "  ex:ev_handover_2  pending  ex:next_book_1 := ex:bob  ex:loan_2  -\n" ++
      "changes: 0\n" ++
      "step 2: commit ex:ev_handover_2\n" ++
      "result: accepted\n" ++ fourteenRules ++
      "events: 1\n" ++
      "  event             status     fills                     begins     ends\n" ++
      "  ex:ev_handover_2  committed  ex:next_book_1 := ex:bob  ex:loan_2  -\n" ++
      "changes: 5\n" ++
      "  context  entity            slot       before               after\n" ++
      "  default  ex:loan_2         type       -                    lib:Loan\n" ++
      "  default  ex:loan_2         item       -                    ex:book_1\n" ++
      "  default  ex:loan_2         borrower   -                    ex:bob\n" ++
      "  default  ex:loan_2         dueDate    -                    2026-04-01\n" ++
      "  default  ex:reservation_1  recipient  void ex:next_book_1  ex:bob\n" ++
      "run: accepted, 2 steps\n"
    stderr := ""
    code := 0 }

#eval expect (library Library.records ["run", "checkout", "event=ex:ev_checkout_3",
    "loan=ex:loan_3", "member=ex:book_1", "item=ex:book_2"])
  (failure ["missing argument due",
    "argument member: http://example.org/library/data#book_1 is not a Member in the current state"])

#eval expect (library Library.records ["run", "checkout", "event=ex:ev_reserve_1",
    "loan=ex:loan_2", "member=ex:alice", "item=ex:book_2", "due=2026-05-01"])
  (failure ["checkout: event http://example.org/library/data#ev_reserve_1 already exists",
    "checkout: http://example.org/library/data#loan_2 already exists; " ++
      "an event begins only new entities"])

#eval expect (library Library.records ["run", "checkout", "event=ex:ev_checkout_3",
    "loan=ex:loan_3", "member=alice", "item=ex:book_2", "due=May"])
  (failure ["argument member: \"alice\" is not an IRI (use a declared prefix or an absolute IRI)",
    "argument due: \"May\" is not a date (YYYY-MM-DD)"])

#eval expect (library Library.records ["run", "lend", "member=ex:alice"])
  (failure ["unknown action lend; library has checkout, handOver, return"])

#eval expect (library Library.records ["run", "commit", "ex:ev_reserve_2"])
  (failure ["event http://example.org/library/data#ev_reserve_2 is already aborted"])

#eval expect
    (library Library.records ("run" :: checkout3 ++ ["--then", "commit", "ex:ev_checkout_4"]))
  (failure ["unknown event http://example.org/library/data#ev_checkout_4"])

#eval expect (library Library.records ("run" :: checkout3 ++ ["--commit"]))
  (argumentError "unknown option --commit")
#eval expect (library Library.records ["run"])
  (argumentError "run needs an action name, commit or abort")
#eval expect (library Library.records ("run" :: checkout3 ++ ["--then"]))
  (argumentError "run needs an action name, commit or abort")
#eval expect (library Library.records ["run", "commit"])
  (argumentError "commit and abort need an event IRI")
#eval expect (library Library.records ["run", "--json", "commit", "ex:ev_checkout_3"])
  (argumentError "run needs an action name, commit or abort before --json")
#eval expect (library Library.records
    ("run" :: checkout3 ++ ["data.ttl", "--then", "commit", "ex:ev_checkout_3"]))
  (argumentError "unexpected data.ttl; files and options come after the last step")
#eval expect (library Library.records
    ["run", "checkout", "event=ex:ev_checkout_3", "data.ttl", "due=2026-05-01"])
  (argumentError
    "argument due=2026-05-01 comes after the files; give arguments right after the action name")
#eval expect (library Library.records ("run" :: checkout3 ++ ["--strict-vocabulary"]))
  (argumentError "--strict-vocabulary belongs to check")

#eval expect (cli Library.ontology
    { Library.app with actions := Library.app.actions ++
        [{ Library.returnLoan with name := "commit" }, { Library.returnLoan with name := "abort" }] }
    ["vocab"])
  (failure ["action commit: commit and abort are step words of run",
    "action abort: commit and abort are step words of run"])

end Run

def backstep : Schema :=
  { Library.schema with
    rules := Library.schema.rules ++
      [{ name := "same-borrower", target := .classes [.loan],
         path := .seq (.prop .borrower) (.inv .borrower), test := .maxCount 3 }] }

def reservedNames : Schema :=
  { Library.schema with
    rules := Library.schema.rules ++
      [{ name := "vocabulary", target := .classes [.member], path := .prop .name, test := .stated },
       { name := "void(name)", target := .classes [.member], path := .prop .name,
         test := .stated }] }

def reservedIris : Schema :=
  { Library.schema with
    propertyIri := fun p => if p = .name then Shacl.rdfType else Library.schema.propertyIri p
    classIri := fun k => if k = .item then Shacl.hrdfVoid else Library.schema.classIri k }

def tagged : Schema :=
  { Plant.Safety.schema with
    rules := Plant.Safety.schema.rules ++
      [{ name := "severity-tagged", target := .classes [.hazard], path := .prop .severity,
         test := .each (.oneOf [.lit (.langString "high" "en")]) }] }

def unassignedRule : Rule Library.Class Library.Property :=
  { name := "unassigned", target := .classes [.reservation], path := .prop .recipient,
    test := .not (.minCount 1) }

def unassigned : Schema :=
  { Library.schema with rules := Library.schema.rules ++ [unassignedRule] }

def borrowerNamedRule : Rule Library.Class Library.Property :=
  { name := "borrower-named", target := .objectsOf .borrower, path := .prop .name,
    test := .minCount 1 }

def borrowerNamed : Schema :=
  { Library.schema with rules := Library.schema.rules ++ [borrowerNamedRule] }

def quantityList : Schema :=
  { Plant.Base.schema with
    rules := Plant.Base.schema.rules ++
      [{ name := "temperature-set", target := .classes [.anomaly], path := .prop .temperature,
         test := .each (.oneOf [.lit (.quantity ⟨20, Plant.degC⟩)]) }] }

#guard Shacl.problems backstep == ["rule same-borrower: an inverse step follows a step that " ++
  "may end at a marker; a SHACL path would continue from the marker"]
#guard Schema.problems backstep == []
#guard Shacl.problems reservedNames == ["rule name vocabulary is reserved for report rows",
  "rule name void(name) is reserved for report rows"]
#guard Shacl.problems reservedIris == [
  "property IRI http://www.w3.org/1999/02/22-rdf-syntax-ns#type is reserved by RDF, RDFS or QUDT",
  "class IRI http://example.org/hrdf-core#Void is reserved by H-RDF"]
#guard Shacl.problems tagged == ["rule severity-tagged: oneOf lists a language-tagged string; " ++
  "SHACL engines compare language tags without case"]
#guard Schema.problems tagged == []
#guard Shacl.problems quantityList == []
#guard Schema.problems quantityList ==
  ["rule temperature-set: oneOf lists a quantity, which RDF writes as a value node"]
#guard Shacl.problems unassigned == []

#guard Shacl.namedShape
    (Shacl.fixedPrefixes ++ [("lib", "http://example.org/library#"),
      ("shapes", "http://example.org/library/shapes#")])
    (Shacl.exportRule unassigned unassignedRule) ==
  "shapes:unassigned a sh:NodeShape ;\n" ++
  "  sh:targetClass lib:Reservation ;\n" ++
  "  sh:not [\n" ++
  "    sh:property [\n" ++
  "      sh:path lib:recipient ;\n" ++
  "      sh:qualifiedValueShape [\n" ++
  "        sh:not [\n" ++
  "          sh:or (\n" ++
  "            [ sh:hasValue hrdf:Absent ]\n" ++
  "            [ sh:class hrdf:Void ]\n" ++
  "          )\n" ++
  "        ]\n" ++
  "      ] ;\n" ++
  "      sh:qualifiedMinCount 1\n" ++
  "    ]\n" ++
  "  ] .\n"

#guard Shacl.problems borrowerNamed == []

#guard Shacl.namedShape
    (Shacl.fixedPrefixes ++ [("lib", "http://example.org/library#"),
      ("shapes", "http://example.org/library/shapes#")])
    (Shacl.exportRule borrowerNamed borrowerNamedRule) ==
  "shapes:borrower-named a sh:NodeShape ;\n" ++
  "  sh:targetObjectsOf lib:borrower ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:not [ sh:nodeKind sh:IRI ] ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [\n" ++
  "      sh:property [\n" ++
  "        sh:path lib:name ;\n" ++
  "        sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;\n" ++
  "        sh:qualifiedMinCount 1\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "  ) .\n"

namespace Pairs

def voc (s : String) : IRI := ⟨"http://example.org/pairs#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/pairs/data#" ++ s⟩

inductive Class where
  | pair | band | note
  deriving DecidableEq, Repr

inductive Property where
  | a | b | lo | hi | label | title
  deriving DecidableEq, Repr

def equalsRule : Rule Class Property :=
  { name := "a-equals-b", target := .classes [.pair], path := .prop .a, test := .equals .b }

def orderRule : Rule Class Property :=
  { name := "lo-lt-hi", target := .classes [.band], path := .prop .lo, test := .lessThan .hi }

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/pairs/shapes#"
  Class := Class
  Property := Property
  classes := [.pair, .band, .note]
  properties := [.a, .b, .lo, .hi, .label, .title]
  classIri
    | .pair => voc "Pair"
    | .band => voc "Band"
    | .note => voc "Note"
  propertyIri
    | .a => voc "a"
    | .b => voc "b"
    | .lo => voc "lo"
    | .hi => voc "hi"
    | .label => voc "label"
    | .title => voc "title"
  range
    | .a | .b => .decimal
    | .lo => .integer
    | .hi => .decimal
    | .label | .title => .text
  rules := [equalsRule, orderRule,
    { name := "label-disjoint-title", target := .classes [.note], path := .prop .label,
      test := .disjoint .title }]

abbrev ontology : Ontology := .single "pairs" schema
  [("voc", "http://example.org/pairs#"), ("ex", "http://example.org/pairs/data#")]

def records : Records ontology where
  base := [
    node (ex "p1") [.pair] [has .a ⟨10, 1⟩, has .b ⟨10, 1⟩],
    node (ex "p2") [.pair] [has .a ⟨10, 1⟩, unknown .a, has .b ⟨10, 1⟩],
    node (ex "p3") [.pair] [has .a ⟨10, 1⟩, void .b (ex "v3")],
    node (ex "b1") [.band] [has .lo 1, has .hi ⟨20, 1⟩],
    node (ex "b2") [.band] [has .lo 1, unknown .hi],
    node (ex "n1") [.note] [has .label { value := "a", lang := some "en" }],
    node (ex "n2") [.note] [has .label { value := "a", lang := some "en-GB" }] ]

def problems : List String :=
  let d := records.build
  ontology.contexts.flatMap fun c => Shacl.dataProblems (d.view.get c) d.iri

end Pairs

#guard Shacl.problems Pairs.schema == []
#guard Pairs.problems == [
  "rule a-equals-b: http://example.org/pairs/data#p2 has a value next to a mark or a void " ++
    "on one side; SHACL compares every value node",
  "rule lo-lt-hi: http://example.org/pairs/data#b2 has an unknown, void or quantity value, " ++
    "which RDF writes as a blank node; SHACL engines stop on a blank node in an order comparison",
  "rule label-disjoint-title: http://example.org/pairs/data#n2 has a language tag with " ++
    "capital letters; SHACL engines compare language tags without case"]

#guard Shacl.namedShape
    (Shacl.fixedPrefixes ++ [("voc", "http://example.org/pairs#"),
      ("shapes", "http://example.org/pairs/shapes#")])
    (Shacl.exportRule Pairs.schema Pairs.equalsRule) ==
  "shapes:a-equals-b a sh:NodeShape ;\n" ++
  "  sh:targetClass voc:Pair ;\n" ++
  "  sh:or (\n" ++
  "    [\n" ++
  "      sh:property [\n" ++
  "        sh:path voc:a ;\n" ++
  "        sh:qualifiedValueShape [\n" ++
  "          sh:not [\n" ++
  "            sh:or (\n" ++
  "              [ sh:class hrdf:Unknown ]\n" ++
  "              [ sh:hasValue hrdf:Absent ]\n" ++
  "              [ sh:class hrdf:Void ]\n" ++
  "            )\n" ++
  "          ]\n" ++
  "        ] ;\n" ++
  "        sh:qualifiedMaxCount 0\n" ++
  "      ] ;\n" ++
  "      sh:property [\n" ++
  "        sh:path voc:b ;\n" ++
  "        sh:qualifiedValueShape [\n" ++
  "          sh:not [\n" ++
  "            sh:or (\n" ++
  "              [ sh:class hrdf:Unknown ]\n" ++
  "              [ sh:hasValue hrdf:Absent ]\n" ++
  "              [ sh:class hrdf:Void ]\n" ++
  "            )\n" ++
  "          ]\n" ++
  "        ] ;\n" ++
  "        sh:qualifiedMaxCount 0\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "    [\n" ++
  "      sh:property [\n" ++
  "        sh:path voc:a ;\n" ++
  "        sh:equals voc:b\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "  ) .\n"

namespace Nested

def voc (s : String) : IRI := ⟨"http://example.org/nested#" ++ s⟩

inductive Class where
  | device | box
  deriving DecidableEq, Repr

inductive Property where
  | part | label | mass | tag | start | finish | parent | site
  deriving DecidableEq, Repr

def labelled : ValueTest Class Property := .property (.prop .label) (.minCount 1)

def partLabelled : Rule Class Property :=
  { name := "part-labelled", target := .classes [.device], path := .prop .part,
    test := .each labelled }

def oneLabelledPart : Rule Class Property :=
  { name := "one-labelled-part", target := .classes [.device], path := .prop .part,
    test := .maxCountOf 1 labelled }

def labelledPartMass : Rule Class Property :=
  { name := "labelled-part-mass", target := .classes [.device], path := .prop .mass,
    test := .minCount 1, when := .some (.prop .part) labelled }

def partDescribed : Rule Class Property :=
  { name := "part-described", target := .classes [.device], path := .prop .part,
    test := .each (.node [(.prop .label, .minCount 1), (.prop .mass, .maxCount 1)]) }

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/nested/shapes#"
  Class := Class
  Property := Property
  classes := [.device, .box]
  properties := [.part, .label, .mass, .tag, .start, .finish, .parent, .site]
  classIri
    | .device => voc "Device"
    | .box => voc "Box"
  propertyIri
    | .part => voc "part"
    | .label => voc "label"
    | .mass => voc "mass"
    | .tag => voc "tag"
    | .start => voc "start"
    | .finish => voc "end"
    | .parent => voc "parent"
    | .site => voc "site"
  range
    | .part | .parent | .site => .anyEntity
    | .label | .tag => .string
    | .mass => .decimal
    | .start | .finish => .integer
  rules := [partLabelled, oneLabelledPart, labelledPartMass, partDescribed]

def refused : Schema :=
  { schema with
    rules := [
      { name := "tag-holders-ordered", target := .classes [.box], path := .prop .tag,
        test := .each (.property (.inv .tag)
          (.each (.property (.prop .start) (.lessThan .finish)))) },
      { name := "parent-then-inverse", target := .classes [.box], path := .prop .part,
        test := .each (.property (.seq (.prop .parent) (.inv .site)) (.maxCount 5)) },
      { name := "sited-part-tagged", target := .classes [.box], path := .prop .tag,
        test := .minCount 1,
        when := .some (.prop .part) (.property (.inv .site) (.minCount 1)) } ] }

def nestedValues : Schema :=
  { schema with
    rules := [
      { name := "part-label-min0", target := .classes [.device], path := .prop .part,
        test := .each (.property (.prop .label) (.each (.minLength 0))) },
      { name := "part-label-no-chars", target := .classes [.device], path := .prop .part,
        test := .each (.property (.prop .label) (.each (.pattern [] 0 none))) },
      { name := "part-label-control", target := .classes [.device], path := .prop .part,
        test := .maxCountOf 0
          (.property (.prop .label) (.each (.pattern [(Char.ofNat 10, 'z')] 0 none))) },
      { name := "labelled-part-min0", target := .classes [.device], path := .prop .mass,
        test := .minCount 1,
        when := .some (.prop .part)
          (.property (.prop .part) (.each (.property (.prop .label)
            (.minCountOf 1 (.not (.minLength 0)))))) } ] }

def nestedOrders : Schema :=
  { schema with
    rules := [
      { name := "parts-below-finish", target := .classes [.device], path := .prop .part,
        test := .each (.property (.zeroOrMore (.prop .part)) (.lessThan .finish)) },
      { name := "start-or-parts-below", target := .classes [.device], path := .prop .part,
        test := .each (.property (.prop .part)
          (.minCountOf 1 (.property (.alternative (.prop .start) (.zeroOrMore (.prop .part)))
            (.not (.lessThanOrEquals .finish))))) },
      { name := "ordered-part-labelled", target := .classes [.device], path := .prop .label,
        test := .minCount 1,
        when := .some (.prop .part)
          (.property (.zeroOrMore (.prop .part)) (.lessThanOrEquals .finish)) },
      { name := "sub-parts-below-finish", target := .classes [.device], path := .prop .part,
        test := .each (.property (.plus (.prop .part)) (.lessThan .finish)) },
      { name := "parts-equal-tags", target := .classes [.device], path := .prop .part,
        test := .each (.property (.zeroOrMore (.prop .part)) (.equals .tag)) } ] }

def objectOrders : Schema :=
  { schema with
    rules := [
      { name := "holders-ordered", target := .objectsOf .part, path := .inv .part,
        test := .each (.property (.prop .start) (.lessThan .finish)) },
      { name := "ordered-holder-labelled", target := .objectsOf .part, path := .prop .label,
        test := .minCount 1,
        when := .some (.inv .part) (.property (.prop .start) (.lessThan .finish)) },
      { name := "held-parts-ordered", target := .objectsOf .part, path := .zeroOrMore (.prop .part),
        test := .minCountOf 1 (.property (.prop .part)
          (.each (.property (.prop .start) (.lessThanOrEquals .finish)))) },
      { name := "sub-parts-ordered", target := .objectsOf .part, path := .prop .part,
        test := .each (.property (.prop .start) (.lessThan .finish)) },
      { name := "holders-equal", target := .objectsOf .part, path := .inv .part,
        test := .each (.property (.prop .start) (.equals .finish)) } ] }

def chain : Nat → Test Class Property → Test Class Property
  | 0, t => t
  | n + 1, t => .each (.property (.prop .part) (chain n t))

def nots : Nat → ValueTest Class Property → ValueTest Class Property
  | 0, t => t
  | n + 1, t => .not (nots n t)

def notConditions : Nat → Condition Class Property → Condition Class Property
  | 0, c => c
  | n + 1, c => .not (notConditions n c)

def deep : Schema :=
  { schema with
    rules := [
      { name := "deepest-chain", target := .classes [.device], path := .prop .part,
        test := chain 3 (.each (.property (.prop .label) (.minCount 1))) },
      { name := "chain-past-limit", target := .classes [.device], path := .prop .part,
        test := chain 3 (.each (.property (.prop .label) (.maxCount 1))) },
      { name := "five-chain", target := .classes [.device], path := .prop .part,
        test := chain 4 (.each (.property (.prop .label) (.minCount 1))) },
      { name := "deepest-not", target := .classes [.box], path := .prop .label,
        test := .each (nots 13 (.minLength 1)) },
      { name := "not-past-limit", target := .classes [.box], path := .prop .label,
        test := .each (nots 14 (.minLength 1)) },
      { name := "merged-and", target := .classes [.box], path := .prop .label,
        test := .each (nots 13 (.and (.minLength 1) (.maxLength 9))) },
      { name := "clashing-and", target := .classes [.box], path := .prop .label,
        test := .each (nots 13 (.and (.minLength 1) (.minLength 2))) },
      { name := "deepest-condition", target := .classes [.device], path := .prop .label,
        test := .maxCount 5, when := notConditions 12 (.is .device) },
      { name := "condition-past-limit", target := .classes [.device], path := .prop .label,
        test := .maxCount 5, when := notConditions 13 (.is .device) } ] }

def prefixes : List (String × String) :=
  Shacl.fixedPrefixes ++ [("ex", "http://example.org/nested#"),
    ("shapes", "http://example.org/nested/shapes#")]

end Nested

#guard Shacl.problems Nested.schema == []
#guard Shacl.problems Nested.refused == [
  "rule parent-then-inverse: an inverse step follows a step that may end at a marker; " ++
    "a SHACL path would continue from the marker",
  "rule tag-holders-ordered: the path of a nested shape may start with an inverse step; " ++
    "SHACL engines also evaluate a nested shape at a marker and would continue from the marker",
  "rule sited-part-tagged: the path of a nested shape may start with an inverse step; " ++
    "SHACL engines also evaluate a nested shape at a marker and would continue from the marker"]

#guard Shacl.problems Nested.nestedValues == [
  "rule part-label-min0: minLength is 0; SHACL engines differ on a blank node",
  "rule part-label-no-chars: a pattern lists no characters; SHACL engines reject an empty set",
  "rule part-label-control: a pattern allows a control character; " ++
    "SHACL engines differ on a line break at the end of a value",
  "rule labelled-part-min0: minLength is 0; SHACL engines differ on a blank node"]

#guard Shacl.problems Nested.nestedOrders == [
  "rule parts-below-finish: an order comparison in a nested shape follows a path that may " ++
    "stay at the value; SHACL engines also evaluate a nested shape at a marker " ++
    "and stop on a blank node in an order comparison",
  "rule start-or-parts-below: an order comparison in a nested shape follows a path that may " ++
    "stay at the value; SHACL engines also evaluate a nested shape at a marker " ++
    "and stop on a blank node in an order comparison",
  "rule ordered-part-labelled: an order comparison in a nested shape follows a path that may " ++
    "stay at the value; SHACL engines also evaluate a nested shape at a marker " ++
    "and stop on a blank node in an order comparison"]

#guard Shacl.problems Nested.objectOrders == [
  "rule holders-ordered: an order comparison on the objects of a property follows a path " ++
    "that may stay at the object or start with an inverse step; " ++
    "SHACL engines stop on a blank node in an order comparison",
  "rule ordered-holder-labelled: an order comparison on the objects of a property follows " ++
    "a path that may stay at the object or start with an inverse step; " ++
    "SHACL engines stop on a blank node in an order comparison",
  "rule held-parts-ordered: an order comparison on the objects of a property follows a path " ++
    "that may stay at the object or start with an inverse step; " ++
    "SHACL engines stop on a blank node in an order comparison"]

#guard Shacl.problems Nested.deep == [
  "rule chain-past-limit: the SHACL shape nests shapes 15 levels deep; " ++
    "pySHACL stops at 15 levels by default",
  "rule five-chain: the SHACL shape nests shapes 17 levels deep; " ++
    "pySHACL stops at 15 levels by default",
  "rule not-past-limit: the SHACL shape nests shapes 15 levels deep; " ++
    "pySHACL stops at 15 levels by default",
  "rule clashing-and: the SHACL shape nests shapes 15 levels deep; " ++
    "pySHACL stops at 15 levels by default",
  "rule condition-past-limit: the SHACL shape nests shapes 15 levels deep; " ++
    "pySHACL stops at 15 levels by default"]

#guard Shacl.namedShape Nested.prefixes (Shacl.exportRule Nested.schema Nested.partLabelled) ==
  "shapes:part-labelled a sh:PropertyShape ;\n" ++
  "  sh:targetClass ex:Device ;\n" ++
  "  sh:path ex:part ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:node [\n" ++
  "        sh:property [\n" ++
  "          sh:path ex:label ;\n" ++
  "          sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;\n" ++
  "          sh:qualifiedMinCount 1\n" ++
  "        ]\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "  ) .\n"

#guard Shacl.namedShape Nested.prefixes (Shacl.exportRule Nested.schema Nested.oneLabelledPart) ==
  "shapes:one-labelled-part a sh:PropertyShape ;\n" ++
  "  sh:targetClass ex:Device ;\n" ++
  "  sh:path ex:part ;\n" ++
  "  sh:qualifiedValueShape [\n" ++
  "    sh:not [\n" ++
  "      sh:or (\n" ++
  "        [ sh:class hrdf:Unknown ]\n" ++
  "        [ sh:hasValue hrdf:Absent ]\n" ++
  "        [ sh:class hrdf:Void ]\n" ++
  "      )\n" ++
  "    ] ;\n" ++
  "    sh:node [\n" ++
  "      sh:property [\n" ++
  "        sh:path ex:label ;\n" ++
  "        sh:qualifiedValueShape [\n" ++
  "          sh:not [\n" ++
  "            sh:or (\n" ++
  "              [ sh:hasValue hrdf:Absent ]\n" ++
  "              [ sh:class hrdf:Void ]\n" ++
  "            )\n" ++
  "          ]\n" ++
  "        ] ;\n" ++
  "        sh:qualifiedMinCount 1\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "  ] ;\n" ++
  "  sh:qualifiedMaxCount 1 .\n"

#guard Shacl.namedShape Nested.prefixes (Shacl.exportRule Nested.schema Nested.labelledPartMass) ==
  "shapes:labelled-part-mass a sh:NodeShape ;\n" ++
  "  sh:targetClass ex:Device ;\n" ++
  "  sh:or (\n" ++
  "    [\n" ++
  "      sh:not [\n" ++
  "        sh:property [\n" ++
  "          sh:path ex:part ;\n" ++
  "          sh:qualifiedValueShape [\n" ++
  "            sh:not [\n" ++
  "              sh:or (\n" ++
  "                [ sh:class hrdf:Unknown ]\n" ++
  "                [ sh:hasValue hrdf:Absent ]\n" ++
  "                [ sh:class hrdf:Void ]\n" ++
  "              )\n" ++
  "            ] ;\n" ++
  "            sh:node [\n" ++
  "              sh:property [\n" ++
  "                sh:path ex:label ;\n" ++
  "                sh:qualifiedValueShape [\n" ++
  "                  sh:not [\n" ++
  "                    sh:or (\n" ++
  "                      [ sh:hasValue hrdf:Absent ]\n" ++
  "                      [ sh:class hrdf:Void ]\n" ++
  "                    )\n" ++
  "                  ]\n" ++
  "                ] ;\n" ++
  "                sh:qualifiedMinCount 1\n" ++
  "              ]\n" ++
  "            ]\n" ++
  "          ] ;\n" ++
  "          sh:qualifiedMinCount 1\n" ++
  "        ]\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "    [\n" ++
  "      sh:property [\n" ++
  "        sh:path ex:mass ;\n" ++
  "        sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;\n" ++
  "        sh:qualifiedMinCount 1\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "  ) .\n"

#guard Shacl.namedShape Nested.prefixes (Shacl.exportRule Nested.schema Nested.partDescribed) ==
  "shapes:part-described a sh:PropertyShape ;\n" ++
  "  sh:targetClass ex:Device ;\n" ++
  "  sh:path ex:part ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:node [\n" ++
  "        sh:property [\n" ++
  "          sh:path ex:label ;\n" ++
  "          sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;\n" ++
  "          sh:qualifiedMinCount 1\n" ++
  "        ]\n" ++
  "      ] ;\n" ++
  "      sh:node [\n" ++
  "        sh:property [\n" ++
  "          sh:path ex:mass ;\n" ++
  "          sh:qualifiedValueShape [\n" ++
  "            sh:not [\n" ++
  "              sh:or (\n" ++
  "                [ sh:hasValue hrdf:Absent ]\n" ++
  "                [ sh:class hrdf:Void ]\n" ++
  "              )\n" ++
  "            ]\n" ++
  "          ] ;\n" ++
  "          sh:qualifiedMaxCount 1\n" ++
  "        ]\n" ++
  "      ]\n" ++
  "    ]\n" ++
  "  ) .\n"

namespace NestedData

def voc (s : String) : IRI := ⟨"http://example.org/nested-data#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/nested-data/data#" ++ s⟩

inductive Class where
  | kit | part
  deriving DecidableEq, Repr

inductive Property where
  | part | start | finish | a | b | label | title | ref
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/nested-data/shapes#"
  Class := Class
  Property := Property
  classes := [.kit, .part]
  properties := [.part, .start, .finish, .a, .b, .label, .title, .ref]
  classIri
    | .kit => voc "Kit"
    | .part => voc "Part"
  propertyIri
    | .part => voc "part"
    | .start => voc "start"
    | .finish => voc "end"
    | .a => voc "a"
    | .b => voc "b"
    | .label => voc "label"
    | .title => voc "title"
    | .ref => voc "ref"
  range
    | .part | .ref => .anyEntity
    | .start | .finish => .integer
    | .a | .b => .decimal
    | .label | .title => .text
  rules := [
    { name := "part-ordered", target := .classes [.kit], path := .prop .part,
      test := .each (.property (.prop .start) (.lessThan .finish)) },
    { name := "part-equals", target := .classes [.kit], path := .prop .part,
      test := .each (.property (.prop .a) (.equals .b)) },
    { name := "part-disjoint", target := .classes [.kit], path := .prop .part,
      test := .each (.property (.prop .label) (.disjoint .title)) },
    { name := "part-ref-short", target := .classes [.kit], path := .prop .part,
      test := .each (.property (.prop .ref) (.each (.maxLength 40))) } ]

abbrev ontology : Ontology := .single "nested-data" schema

def records : Records ontology where
  base := [
    node (ex "p_ok") [.part] [has .start 1, has .finish 2, has .a ⟨10, 1⟩, has .b ⟨10, 1⟩,
      has .label { value := "a", lang := some "en" }, has .ref (ex "p_ok")],
    node (ex "k1") [.kit] [has .part (ex "p_ok")] ]

def refused : Records ontology where
  base := [
    node (ex "p_blankstart") [.part] [unknown .start, has .finish 2],
    node (ex "p_mixed") [.part] [has .a ⟨10, 1⟩, absent .a, has .b ⟨10, 1⟩],
    node (ex "p_tagged") [.part] [has .label { value := "a", lang := some "en-US" },
      has .title { value := "a", lang := some "en-us" }],
    node (ex "p_blankref") [.part] [has .ref ⟨"_:c"⟩],
    node (ex "k20") [.kit] [has .part (ex "p_blankstart")],
    node (ex "k21") [.kit] [has .part (ex "p_blankstart")],
    node (ex "k24") [.kit] [has .part (ex "p_mixed")],
    node (ex "k25") [.kit] [has .part (ex "p_tagged")],
    node (ex "k26") [.kit] [has .part (ex "p_blankref")] ]

def tagCases : Records ontology where
  base := [
    node (ex "p_twins") [.part] [has .label { value := "hello", lang := some "en-US" },
      has .label { value := "hello", lang := some "en-us" }],
    node (ex "p_apart") [.part] [has .label { value := "hello", lang := some "en-US" },
      has .label { value := "hi", lang := some "en-us" },
      has .title { value := "hello", lang := some "en-us" }] ]

def problems (r : Records ontology) : List String :=
  let d := r.build
  ontology.contexts.flatMap fun c => Shacl.dataProblems (d.view.get c) d.iri

end NestedData

#guard Shacl.problems NestedData.schema == []
#guard NestedData.problems NestedData.records == []
#guard NestedData.problems NestedData.refused == [
  "rule part-ordered: http://example.org/nested-data/data#p_blankstart has an unknown, void or " ++
    "quantity value, which RDF writes as a blank node; " ++
    "SHACL engines stop on a blank node in an order comparison",
  "rule part-equals: http://example.org/nested-data/data#p_mixed has a value next to a mark " ++
    "or a void on one side; SHACL compares every value node",
  "rule part-disjoint: http://example.org/nested-data/data#p_tagged has a language tag with " ++
    "capital letters; SHACL engines compare language tags without case",
  "rule part-ref-short: http://example.org/nested-data/data#p_blankref has the value _:c, " ++
    "which the view writes as an urn:leanonia:blank: IRI; " ++
    "SHACL engines would measure that IRI instead"]

#guard NestedData.problems NestedData.tagCases == [
  "http://example.org/nested-data/data#p_twins: http://example.org/nested-data#label has " ++
    "\"hello\"@en-US and \"hello\"@en-us, which differ only in the case of the language tag; " ++
    "RDF counts them as one value"]

#guard Shacl.twin (.integer 20) == [.decimal ⟨200, 1⟩]
#guard Shacl.twin (.decimal ⟨215, 1⟩) == [.decimal ⟨2150, 2⟩]
#guard Shacl.twin (.raw "2.5e1" (Rdf.xsd "double")) == [.decimal ⟨25, 0⟩]
#guard Shacl.twin (.raw "INF" (Rdf.xsd "double")) == []

namespace Query

def ok (stdout : String) : Output := { stdout, stderr := "", code := 0 }

def refused (stderr : String) : Output := { stdout := "", stderr, code := 2 }

def library (args : List String) : IO UInt32 := cli Library.ontology Library.app args

def plant (args : List String) : IO UInt32 := cli Plant.ontology Plant.app args

def caffeine (args : List String) : IO UInt32 := cli Caffeine.ontology Caffeine.app args

def textLines (text : String) : List String := (text.splitOn "\n").filter (!·.isEmpty)

def sorted (lines : List String) : List String := lines.mergeSort fun a b => compare a b != .gt

def expectTable (act : IO UInt32) (file : String) : IO Unit := do
  let out ← capture act
  let expected ← IO.FS.readFile (data ("query/" ++ file))
  let printed := textLines out.stdout
  let wanted := textLines expected
  unless out.code == 0 && out.stderr.isEmpty && printed.head? == wanted.head? &&
      sorted printed.tail == sorted wanted.tail do
    throw <| .userError s!"{file}: expected the rows of\n{expected}got {repr out}"

#eval expectTable (plant ["query", "4", "examples/plant/line3.trig"]) "ac12_plant_4.csv"
#eval expectTable (plant ["query", "equipment-units", "examples/plant/equipment.csv"])
  "ac12_plant_4.csv"
#eval expectTable (plant ["query", "1", "examples/plant/line3.jsonld"]) "ac12_plant_1.csv"

def withUndefinedKey : String := data "jsonld/line3-undefined.jsonld"

def sameButWarned (args : List String) : IO Unit := do
  let original ← capture (plant (args ++ ["examples/plant/line3.jsonld"]))
  let warned ← capture (plant (args ++ [withUndefinedKey]))
  let warning := s!"{withUndefinedKey}:5:6: warning: ignored the key \"note\": " ++
    "it does not expand to an IRI (define it in the context or set @vocab)\n"
  unless original.stderr.isEmpty && warned == { original with stderr := warning } do
    throw <| .userError s!"{args}: the original gave {repr original}, the fixture {repr warned}"

#eval sameButWarned ["check", "--json"]
#eval sameButWarned ["query", "1"]

#eval expect (caffeine ["query", "datum-values", "examples/caffeine/caffeine-invalid.ttl"]) <| ok <|
  "datum,label,value\n" ++
  "https://example.org/caffeine-kg-test/d_conc_x," ++
    "\"카페인 농도 (수치가 문자열, 단위 누락)\"@ko,\"2.3\"\n" ++
  "https://example.org/caffeine-kg-test/d_massfrac_x,\"카페인 함량 (디카페인 기준 초과)\"@ko," ++
    "2.1 https://example.org/caffeine-ontology#milligram_per_gram\n" ++
  "https://example.org/caffeine-kg-test/d_massfrac_y,\"카페인 함량 (단위와 대상 오류)\"@ko," ++
    "2 http://purl.obolibrary.org/obo/UO_0000187\n"

#eval expect (library ["query"]) <| ok <|
  "queries: 3\n" ++
  "  1  current-loans  default  pattern  loan, name, title, due\n" ++
  "     ?loan a Loan . ?loan borrower ?member . ?member name ?name . ?loan item ?item . " ++
    "?item title ?title . ?loan dueDate ?due\n" ++
  "  2  reservations  default  pattern  reservation, title, reservedBy, recipient\n" ++
  "     ?reservation a Reservation . ?reservation item ?item . ?item title ?title . " ++
    "?reservation reservedBy ?member . ?member name ?reservedBy . " ++
    "?reservation recipient ?next . ?next name ?recipient\n" ++
  "  3  borrowed-titles  default  path  member, name, title\n" ++
  "     ?member name ?name . ?member ^borrower/item/title ?title\n"

#eval expect (plant ["query"]) <| ok <|
  "queries: 4\n" ++
  "  1  temperatures  default  pattern  anomaly, equipment, temperature\n" ++
  "     ?anomaly a Anomaly . ?anomaly onEquipment ?e . ?e label ?equipment . " ++
    "?anomaly temperature ?temperature\n" ++
  "  2  vibrations  default  pattern  anomaly, temperature, vibration\n" ++
  "     ?anomaly a Anomaly . ?anomaly temperature ?temperature . ?anomaly vibration ?vibration\n" ++
  "  3  hazards  safety  pattern  anomaly, severity\n" ++
  "     ?anomaly a Hazard . ?anomaly severity ?severity\n" ++
  "  4  equipment-units  default  path  equipment, unit, label\n" ++
  "     ?equipment a Equipment . ?equipment (partOf)+ ?unit . ?unit label ?label\n"

#eval expect (caffeine ["query"]) <| ok <|
  "queries: 2\n" ++
  "  1  datum-values  default  pattern  datum, label, value\n" ++
  "     ?datum a IAO_0000032 . ?datum IAO_0000004 ?value . ?datum label ?label\n" ++
  "  2  regular-lineage  default  path  input, label\n" ++
  "     <https://example.org/caffeine-kg/d_massfrac_regular> (^OBI_0000299/OBI_0000293)+ " ++
    "?input . ?input label ?label\n"

#eval expect (library ["query", "borrowed-titles"]) <| ok <|
  "member,name,title\nhttp://example.org/library/data#bob,\"Bob\",\"Dune\"\n"

#eval expect (library ["query", "4"]) <| refused <|
  "unknown query 4; library has 1 current-loans, 2 reservations, 3 borrowed-titles\n"

#eval expect (library ["query", "0"]) <| refused <|
  "unknown query 0; library has 1 current-loans, 2 reservations, 3 borrowed-titles\n"

#eval expect (library ["query", "1", "--json"]) usageOutput

#eval expect (library ["query", "1", "--strict-vocabulary"])
  (argumentError "--strict-vocabulary belongs to check")

#eval expect (library ["query", "1", "--context", "http://example.org/g"])
  (argumentError noFileBefore)

#eval expect (plant ["query", "hazards", "data.trig", "--context", "http://example.org/nowhere"])
  <| refused <|
    "--context http://example.org/nowhere names no context of plant; use one of: " ++
    "http://example.org/plant/graph/maintenance, http://example.org/plant/graph/quality, " ++
    "http://example.org/plant/graph/safety\n"

#eval do
  let missing ← capture (plant ["query", "1", data "missing.ttl"])
  unless missing.code == 2 && missing.stdout.isEmpty &&
      missing.stderr.startsWith "LeanoniaTest/data/missing.ttl: cannot read the file: " do
    throw <| IO.userError s!"a missing file gave {repr missing}"

#eval expect (cli Library.ontology
    { Library.app with queries := [Library.currentLoans, Library.currentLoans] } ["vocab"])
  <| refused "duplicate query name current-loans\n"

#eval expect (cli Library.ontology
    { Library.app with queries := [{ Library.currentLoans with name := "7" }] } ["check"])
  <| refused "query name is empty, not IRI-safe or a number: 7\n"

end Query

end LeanoniaTest.Cli
