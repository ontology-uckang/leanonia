import Leanonia

namespace LeanoniaTest.Query
open Leanonia

def ex (s : String) : IRI := ⟨"http://example.org/toy#" ++ s⟩

inductive Class where
  | node
  deriving DecidableEq, Repr

inductive Property where
  | next | name | size
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/toy/shapes#"
  Class := Class
  Property := Property
  classes := [.node]
  properties := [.next, .name, .size]
  classIri | .node => ex "Node"
  propertyIri
    | .next => ex "next"
    | .name => ex "name"
    | .size => ex "size"
  range
    | .next => .entity .node
    | .name => .string
    | .size => .quantity [ex "kg"]

abbrev ontology : Ontology := .single "toy" schema

def records : Records ontology where
  base := [
    node (ex "a") [.node] [has .next (ex "b"), has .name "A", has .size ⟨2.5, ex "kg"⟩],
    node (ex "b") [.node] [has .next (ex "c"), has .name "B", unknown .size],
    node (ex "c") [.node] [has .next (ex "a"), has .name "C", absent .size],
    node (ex "d") [.node] [has .next (ex "d"), has .name "D", void .size (ex "v1")],
    node (ex "e") [.node]
      [has .name "E, \"the\" last", .raw .size (.filled (.lit (.string "heavy")))],
    node (ex "f") [.node] [.raw .size (.filled (.lit (.integer 85)))],
    node (ex "g") [.node] [.raw .size (.filled (.lit (.decimal 85)))] ]

def dataset : Dataset ontology := records.build

def query (select : List String) (pattern : List (Query.Atom schema))
    (h : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars := by decide) : Query ontology :=
  { name := "q", context := .base, select, pattern, selected := h }

def rows (q : Query ontology) : List (List String) :=
  (q.run dataset).map (·.map fun
    | .node i => i.localName
    | .lit l => l.csv)

#guard (rows (query ["x", "s"] [.fact (.var "x") .size (.var "s")])).isPerm
  [["a", "2.5 http://example.org/toy#kg"], ["e", "\"heavy\""], ["f", "85"], ["g", "85"]]

#guard (query ["x", "n"] [.fact (.var "x") .name (.var "n"), .fact (.var "x") .size (.var "s")]
    ).csv dataset ==
  "x,n\n" ++
  "http://example.org/toy#a,\"A\"\n" ++
  "http://example.org/toy#e,\"E, \"\"the\"\" last\"\n"

#guard ((query ["s"] [.fact (.var "x") .size (.var "s")]).run dataset).length == 4

#guard (query ["s"] [.fact (.var "x") .size (.var "s")]).csv dataset ==
  "s\n\"heavy\"\n2.5 http://example.org/toy#kg\n85\n"

#guard (rows (query ["y"] [.path (.node (ex "a")) (.plus (.prop .next)) (.var "y")])).isPerm
  [["a"], ["b"], ["c"]]

#guard (rows (query ["x"] [.path (.var "x") (.plus (.prop .next)) (.node (ex "a"))])).isPerm
  [["a"], ["b"], ["c"]]

#guard (rows (query ["x", "y"] [.path (.var "x") (.plus (.prop .next)) (.var "y")])).isPerm
  [["a", "a"], ["a", "b"], ["a", "c"], ["b", "a"], ["b", "b"], ["b", "c"],
   ["c", "a"], ["c", "b"], ["c", "c"], ["d", "d"]]

#guard rows (query ["y"] [.path (.node (ex "d")) (.plus (.prop .next)) (.var "y")]) == [["d"]]

#guard rows (query ["x"] [.fact (.var "x") .next (.var "x")]) == [["d"]]

#guard rows (query ["x"] [.fact (.var "x") .name (.lit (.string "A"))]) == [["a"]]

#guard rows (query ["x"] [.fact (.var "x") .name (.lit (.string "Zed"))]) == []

#guard (query ["x"] [.fact (.var "x") .name (.lit (.string "Zed"))]).csv dataset == "x\n"

#guard rows (query ["y"] [.fact (.node (ex "zz")) .next (.var "y")]) == []

#guard rows (query ["x", "s"] [
    .fact (.var "x") .next (.var "y"),
    .fact (.var "y") .name (.lit (.string "A")),
    .fact (.var "x") .size (.var "s")]) == []

#guard (rows (query ["y"] [.path (.node (ex "a")) (.zeroOrMore (.prop .next)) (.var "y")])).isPerm
  [["a"], ["b"], ["c"]]

#guard (rows (query ["x"] [.path (.var "x") (.zeroOrMore (.prop .next)) (.node (ex "a"))])).isPerm
  [["a"], ["b"], ["c"]]

#guard rows (query ["y"] [.path (.node (ex "e")) (.zeroOrMore (.prop .next)) (.var "y")]) == [["e"]]

#guard rows (query ["y"] [.path (.node (ex "d")) (.zeroOrMore (.prop .next)) (.var "y")]) == [["d"]]

#guard rows (query ["x"] [.path (.lit (.string "A")) (.zeroOrMore (.inv .name)) (.var "x")]) ==
  [["\"A\""], ["a"]]

#guard rows (query ["x"] [.path (.var "x") (.zeroOrMore (.prop .next)) (.lit (.string "A"))]) ==
  [["\"A\""]]

#guard rows (query ["y"] [.path (.lit (.string "Zed")) (.zeroOrMore (.prop .next)) (.var "y")]) ==
  []

#guard rows (query ["x"] [.path (.var "x") (.zeroOrMore (.prop .next)) (.lit (.string "Zed"))]) ==
  []

#guard (rows (query ["x", "y"] [.path (.var "x") (.zeroOrMore (.prop .next)) (.var "y")])).isPerm
  [["a", "a"], ["a", "b"], ["a", "c"], ["b", "a"], ["b", "b"], ["b", "c"],
   ["c", "a"], ["c", "b"], ["c", "c"], ["d", "d"], ["e", "e"], ["f", "f"], ["g", "g"],
   ["\"A\"", "\"A\""], ["\"B\"", "\"B\""], ["\"C\"", "\"C\""], ["\"D\"", "\"D\""],
   ["\"E, \"\"the\"\" last\"", "\"E, \"\"the\"\" last\""], ["\"heavy\"", "\"heavy\""],
   ["2.5 http://example.org/toy#kg", "2.5 http://example.org/toy#kg"], ["85", "85"], ["85", "85"]]

#guard rows (query ["y"]
    [.path (.node (ex "a")) (.alternative (.prop .next) (.prop .name)) (.var "y")]) ==
  [["b"], ["\"A\""]]

#guard (rows (query ["x"]
    [.path (.var "x") (.alternative (.prop .next) (.inv .next)) (.node (ex "b"))])).isPerm
  [["a"], ["c"]]

#guard (query ["y"] [.path (.node (ex "a"))
    (.alternative (.prop .next) (.zeroOrMore (.inv .next))) (.var "y")]).show ==
  "<http://example.org/toy#a> (next|(^next)*) ?y"

end LeanoniaTest.Query
