import Leanonia
import Plant
import Library
import Caffeine

namespace LeanoniaTest.Check
open Leanonia

def reports {O : Ontology} (r : Records O) (violations : List (String × String × IRI))
    (pending : List (IRI × IRI × String)) : Bool :=
  let d := r.build
  let result := check d
  let found := (Report.of d result).violations.map fun row => (row.context, row.rule, row.entity)
  let waiting := result.pending.map fun p =>
    (d.iri p.entity, d.iri p.void, (O.schemaOf p.context).propertyName p.slot)
  found.isPerm violations && waiting.isPerm pending

#guard reports Plant.records
  [("-", "binding(DefectCause ~ Hazard)", Plant.ex "anomaly_80")] []

#guard reports Library.beforeHandOver []
  [(Library.ex "reservation_1", Library.ex "next_book_1", "recipient")]

#guard reports Library.records [] []

#guard reports Caffeine.records [] []

#guard reports Caffeine.invalidRecords [
  ("default", "range(IAO_0000004)", Caffeine.ex2 "d_conc_x"),
  ("default", "unit(IAO_0000004)", Caffeine.ex2 "d_conc_x"),
  ("default", "concentration-nonnegative", Caffeine.ex2 "d_conc_x"),
  ("default", "concentration-unit", Caffeine.ex2 "d_conc_x"),
  ("default", "concentration-provenance", Caffeine.ex2 "d_conc_x"),
  ("default", "decaf-limit", Caffeine.ex2 "d_massfrac_x"),
  ("default", "fraction-unit", Caffeine.ex2 "d_massfrac_y"),
  ("default", "fraction-about-coffee", Caffeine.ex2 "d_massfrac_y")] []

def dueDates : Records Library.ontology where
  base := [
    node (Library.ex "ann") [.member] [has .name "Ann"],
    node (Library.ex "book_8") [.item] [has .title "Ulysses"],
    node (Library.ex "book_9") [.item] [has .title "Middlemarch"],
    node (Library.ex "loan_recorded") [.loan]
      [has .item (Library.ex "book_8"), has .borrower (Library.ex "ann"),
       has .dueDate ⟨2026, 2, 30⟩],
    node (Library.ex "loan_filled") [.loan]
      [has .item (Library.ex "book_9"), has .borrower (Library.ex "ann"),
       void .dueDate (Library.ex "v_due")] ]
  events := [
    { id := Library.ex "ev_due", fills := [(Library.ex "v_due", .lit (.date ⟨2026, 2, 30⟩))] } ]
  statuses := [(Library.ex "ev_due", .committed)]

#guard reports dueDates
  [("default", "range(dueDate)", Library.ex "loan_recorded"),
   ("-", "fill-type", Library.ex "v_due")]
  [(Library.ex "loan_filled", Library.ex "v_due", "dueDate")]

namespace Slots

def ex (s : String) : IRI := ⟨"http://example.org/slots/data#" ++ s⟩
def slt (s : String) : IRI := ⟨"http://example.org/slots#" ++ s⟩

inductive Class where
  | sample
  deriving DecidableEq, Repr

inductive Property where
  | mass | label
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/slots/shapes#"
  Class := Class
  Property := Property
  classes := [.sample]
  properties := [.mass, .label]
  classIri | .sample => slt "Sample"
  propertyIri
    | .mass => slt "mass"
    | .label => slt "label"
  range
    | .mass => .decimal
    | .label => .string
  slots | .sample => [.label]
  rules := [
    { name := "mass-required", target := .classes [.sample], path := .prop .mass,
      test := .minCount 1 } ]

abbrev ontology : Ontology := .single "slots" schema [("ex", "http://example.org/slots/data#")]

def records : Records ontology where
  base := [
    node (ex "s_filled") [.sample] [has .mass 5.0, has .label "A"],
    node (ex "s_unknown") [.sample] [unknown .mass, unknown .label],
    node (ex "s_absent") [.sample] [absent .mass, absent .label],
    node (ex "s_void") [.sample] [void .mass (ex "v_mass"), void .label (ex "v_label")],
    node (ex "s_missing") [.sample],
    node (ex "s_misfit") [.sample]
      [.raw .mass (.filled (.lit (.string "heavy"))), .raw .label (.filled (.lit (.integer 7)))],
    node (ex "s_mixed") [.sample] [has .mass 5.0, absent .mass, has .label "B"] ]

#guard ontology.problems == []

#guard reports records [
  ("default", "mass-required", ex "s_absent"),
  ("default", "slot(label)", ex "s_missing"),
  ("default", "mass-required", ex "s_missing"),
  ("default", "range(mass)", ex "s_misfit"),
  ("default", "range(label)", ex "s_misfit"),
  ("default", "consistent(mass)", ex "s_mixed")]
  [(ex "s_void", ex "v_mass", "mass"), (ex "s_void", ex "v_label", "label")]

end Slots

namespace Books

def bk (s : String) : IRI := ⟨"http://example.org/books#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/books/data#" ++ s⟩

inductive Class where
  | item
  deriving DecidableEq, Repr

inductive Property where
  | title | isbn
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/books/shapes#"
  Class := Class
  Property := Property
  classes := [.item]
  properties := [.title, .isbn]
  classIri | .item => bk "Item"
  propertyIri
    | .title => bk "title"
    | .isbn => bk "isbn"
  range
    | .title => .string
    | .isbn => .string
  slots | .item => [.title, .isbn]
  rules := [
    { name := "isbn-unique", target := .classes [.item], path := .seq (.prop .isbn) (.inv .isbn),
      test := .maxCount 1, message := "an ISBN identifies one item" } ]

abbrev ontology : Ontology := .single "books" schema [("ex", "http://example.org/books/data#")]

def records : Records ontology where
  base := [
    node (ex "book_1") [.item] [has .title "Dune", has .isbn "978-0441013593"],
    node (ex "book_2") [.item] [has .title "Dune", has .isbn "978-0441013593"],
    node (ex "book_3") [.item] [has .title "Emma", has .isbn "978-0141439587"],
    node (ex "book_4") [.item] [has .title "Notes", unknown .isbn] ]

#guard ontology.problems == []

#guard reports records
  [("default", "isbn-unique", ex "book_1"), ("default", "isbn-unique", ex "book_2")] []

end Books

namespace Events

def ex (s : String) : IRI := Library.ex s

abbrev ontology : Ontology :=
  .single "library" Library.schema [("ex", "http://example.org/library/data#")]

def details (r : Records ontology) : List String :=
  let d := r.build
  (Report.of d (check d)).sorted.violations.map (·.detail)

def mixed : Records ontology where
  base := [
    node (ex "ann") [.member] [has .name "Ann"],
    node (ex "ben") [.member] [has .name "Ben"],
    node (ex "book_7") [.item] [has .title "Ulysses"],
    node (ex "book_11") [.item] [has .title "Beloved"],
    node (ex "book_12") [.item] [has .title "Ivanhoe"],
    node (ex "loan_7") [.loan]
      [has .item (ex "book_7"), has .borrower (ex "ann"), void .borrower (ex "next_7"),
       has .dueDate ⟨2026, 9, 1⟩],
    node (ex "loan_11") [.loan]
      [has .item (ex "book_11"), has .borrower (ex "ann"), void .borrower (ex "next_11"),
       has .dueDate ⟨2026, 9, 1⟩],
    node (ex "loan_12") [.loan]
      [has .item (ex "book_12"), has .borrower (ex "ann"), void .borrower (ex "next_12"),
       has .dueDate ⟨2026, 9, 1⟩] ]
  events := [
    { id := ex "ev_f", fills := [(ex "next_11", .node (ex "ben"))] },
    { id := ex "ev_g", ends := [ex "loan_12"] } ]
  statuses := [(ex "ev_f", .committed), (ex "ev_g", .committed)]

#guard reports mixed
    [("default", "void(borrower)", ex "loan_7"), ("default", "void(borrower)", ex "loan_11")]
    [(ex "loan_7", ex "next_7", "borrower")] &&
  details mixed == ["void ex:next_11 together with ex:ann", "void ex:next_7 together with ex:ann"]

def overfilled : Records ontology where
  base := [
    node (ex "ann") [.member] [has .name "Ann"],
    node (ex "ben") [.member] [has .name "Ben"],
    node (ex "book_7") [.item] [has .title "Ulysses"],
    node (ex "loan_8") [.loan]
      [has .item (ex "book_7"), void .borrower (ex "next_8"), has .dueDate ⟨2026, 9, 1⟩] ]
  events := [
    { id := ex "ev_a", fills := [(ex "next_8", .node (ex "ann"))] },
    { id := ex "ev_b", fills := [(ex "next_8", .node (ex "ben"))] } ]
  statuses := [(ex "ev_a", .committed), (ex "ev_b", .committed)]

#guard reports overfilled [("-", "fill-conflict", ex "next_8")]
    [(ex "loan_8", ex "next_8", "borrower")] &&
  details overfilled == ["2 committed events fill it: ex:ev_a (ex:ann), ex:ev_b (ex:ben)"]

def refused : Records ontology where
  base := [
    node (ex "carl") [.member] [has .name "Carl"],
    node (ex "book_7") [.item] [has .title "Ulysses"],
    node (ex "book_11") [.item] [has .title "Beloved"],
    accepts (ex "next_9") [.member],
    node (ex "loan_9") [.loan]
      [has .item (ex "book_7"), void .borrower (ex "next_9"), void .dueDate (ex "due_9")],
    node (ex "loan_10") [.loan]
      [has .item (ex "book_11"), void .borrower (ex "next_10"), has .dueDate ⟨2026, 9, 1⟩] ]
  events := [
    { id := ex "ev_c", fills := [(ex "next_9", .node (ex "book_7"))] },
    { id := ex "ev_d", fills := [(ex "due_9", .lit (.string "next week"))] },
    { id := ex "ev_h", ends := [ex "carl"] },
    { id := ex "ev_k", fills := [(ex "next_10", .node (ex "carl"))] } ]
  statuses := [(ex "ev_c", .committed), (ex "ev_d", .committed), (ex "ev_h", .committed),
    (ex "ev_k", .committed)]

#guard reports refused
    [("-", "fill-type", ex "due_9"), ("-", "fill-type", ex "next_10"),
     ("-", "fill-type", ex "next_9")]
    [(ex "loan_9", ex "next_9", "borrower"), (ex "loan_9", ex "due_9", "dueDate"),
     (ex "loan_10", ex "next_10", "borrower")] &&
  details refused == [
    "ex:ev_d fills it with \"next week\": ex:loan_9 dueDate needs date",
    "ex:ev_k fills it with ex:carl: ex:carl is not in the current state; " ++
      "ex:loan_10 borrower needs Member",
    "ex:ev_c fills it with ex:book_7: accepts Member only; ex:loan_9 borrower needs Member"]

def conflicting : Records ontology where
  base := [
    node (ex "ben") [.member] [has .name "Ben"],
    node (ex "book_7") [.item] [has .title "Ulysses"],
    node (ex "loan_10") [.loan]
      [has .item (ex "book_7"), has .borrower (ex "ben"), has .dueDate ⟨2026, 9, 1⟩] ]
  events := [{ id := ex "ev_e", begins := [ex "loan_10"] }]
  statuses := [(ex "ev_e", .committed), (ex "ev_e", .aborted)]

#guard reports conflicting [("-", "status-conflict", ex "ev_e")] [] &&
  details conflicting == ["committed and aborted"]

end Events

def emptyIndex : Check.Index Library.ontology.base :=
  { cells := ∅, holders := ∅, classes := ∅, subjects := [], fuel := 0 }

def consistentFails (cells : List Cell) : Bool :=
  (Check.Test.judge emptyIndex (fun _ => ⟨""⟩) .consistent (.node ⟨0⟩) cells).isSome

#guard consistentFails [.filled (.lit (.decimal 5)), .absent]
#guard consistentFails [.filled (.lit (.decimal 5)), .unknown none]
#guard !consistentFails [.unknown none, .unknown (some ⟨3⟩)]
#guard !consistentFails [.unknown none, .absent]
#guard !consistentFails [.absent, .void ⟨7⟩]
#guard !consistentFails [.filled (.lit (.decimal 5)), .void ⟨7⟩]

def states : List (List Cell) :=
  [[.filled (.lit (.decimal 5))], [.unknown none], [.absent], [.void ⟨7⟩], []]

def verdicts (t : Test Library.ontology.base.Class Library.ontology.base.Property) :
    List Check.Verdict :=
  states.map (Check.Test.verdict emptyIndex (fun _ => ⟨""⟩) t (.node ⟨0⟩))

#guard verdicts (.minCount 1) == [.satisfied, .satisfied, .violated, .pending, .violated]
#guard verdicts (.not (.minCount 1)) == [.violated, .violated, .satisfied, .pending, .satisfied]
#guard verdicts (.each (.greaterThan (.integer 0))) ==
  [.satisfied, .satisfied, .satisfied, .pending, .satisfied]
#guard verdicts (.not (.each (.greaterThan (.integer 0)))) ==
  [.violated, .violated, .violated, .pending, .violated]
#guard verdicts (.not (.each (.lessThan (.integer 0)))) ==
  [.satisfied, .violated, .violated, .pending, .violated]
#guard verdicts (.not (.not (.minCount 1))) ==
  [.satisfied, .satisfied, .violated, .pending, .violated]
#guard verdicts (.each (.minLength 2)) == [.violated, .satisfied, .satisfied, .pending, .satisfied]
#guard stringTest (fun _ => ⟨"http://example.org/a"⟩) (·.length == 5) (.lit (.integer 12345))
#guard stringTest (fun _ => ⟨"http://example.org/a"⟩) (·.length == 2)
  (.lit (.string (String.singleton (Char.ofNat 0x1F600) ++ "Z")))
#guard stringTest (fun _ => ⟨"http://example.org/a"⟩) (·.length == 3) (.lit (.string "가나다"))
#guard stringTest (fun _ => ⟨"http://example.org/a"⟩) (·.length == 20) (.node ⟨0⟩)
#guard !stringTest (fun _ => ⟨"http://example.org/a"⟩) (fun _ => true) (.lit (.quantity ⟨5, ⟨"u"⟩⟩))
#guard "A]^\\-".toList.all
  (inSet [('A', 'Z'), ('0', '9'), ('-', '-'), (']', ']'), ('^', '^'), ('\\', '\\')])
#guard !"a".toList.all (inSet [('A', 'Z')])

def readings (t : Test Library.ontology.base.Class Library.ontology.base.Property)
    (cells : List Cell) : Bool × Bool :=
  (Check.Test.passes emptyIndex (fun _ => ⟨""⟩) false t (.node ⟨0⟩) cells,
   Check.Test.passes emptyIndex (fun _ => ⟨""⟩) true t (.node ⟨0⟩) cells)

#guard readings (.maxCount 1) [.filled (.lit (.decimal 5)), .void ⟨7⟩] == (true, false)
#guard readings (.minCountOf 1 (.greaterThan (.integer 0))) [.void ⟨7⟩] == (true, false)
#guard readings (.maxCountOf 1 (.greaterThan (.integer 0)))
  [.filled (.lit (.decimal 5)), .void ⟨7⟩] == (true, false)
#guard readings .consistent [.void ⟨7⟩, .absent] == (true, false)

def five : Cell := .filled (.lit (.decimal 5))

def withTitles (other : List Cell) : Check.Index Library.ontology.base :=
  { emptyIndex with
    cells := Std.HashMap.ofList [(⟨0⟩, other.map fun c => (⟨0⟩, Library.Property.title, c))] }

def pairVerdicts (t : Test Library.ontology.base.Class Library.ontology.base.Property)
    (other : List Cell) : List Check.Verdict :=
  states.map (Check.Test.verdict (withTitles other) (fun _ => ⟨""⟩) t (.node ⟨0⟩))

def pairVerdict (t : Test Library.ontology.base.Class Library.ontology.base.Property)
    (here other : List Cell) : Check.Verdict :=
  Check.Test.verdict (withTitles other) (fun _ => ⟨""⟩) t (.node ⟨0⟩) here

#guard pairVerdicts (.equals .title) [five] ==
  [.satisfied, .violated, .violated, .violated, .violated]
#guard pairVerdicts (.not (.equals .title)) [five] ==
  [.violated, .satisfied, .satisfied, .satisfied, .satisfied]
#guard pairVerdicts (.equals .title) [] == [.violated, .satisfied, .satisfied, .pending, .satisfied]
#guard pairVerdicts (.disjoint .title) [five] ==
  [.violated, .satisfied, .satisfied, .pending, .satisfied]
#guard pairVerdicts (.lessThan .title) [.filled (.lit (.integer 9)), .void ⟨8⟩] ==
  [.pending, .pending, .pending, .pending, .pending]
#guard pairVerdicts (.lessThan .title) [.filled (.lit (.string "9"))] ==
  [.violated, .satisfied, .satisfied, .pending, .satisfied]
#guard pairVerdict (.lessThan .title) [.filled (.lit (.integer 1))]
  [.filled (.lit (.decimal ⟨10, 1⟩))] == .violated
#guard pairVerdict (.lessThanOrEquals .title) [.filled (.lit (.integer 1))]
  [.filled (.lit (.decimal ⟨10, 1⟩))] == .satisfied
#guard pairVerdict (.equals .title) [.filled (.lit (.integer 1))]
  [.filled (.lit (.decimal ⟨10, 1⟩))] == .violated
#guard pairVerdict (.equals .title) [.filled (.lit (.decimal ⟨10, 1⟩))]
  [.filled (.lit (.decimal ⟨100, 2⟩))] == .violated
#guard pairVerdict (.lessThan .title) [.filled (.lit (.date ⟨2026, 1, 31⟩))]
  [.filled (.lit (.date ⟨2026, 2, 1⟩))] == .satisfied
#guard pairVerdict (.lessThan .title) [.filled (.lit (.date ⟨2026, 1, 31⟩))]
  [.filled (.lit (.integer 2027))] == .violated

namespace Line

inductive Class where
  | station | hot | exposed
  deriving DecidableEq, Repr

inductive Property where
  | next
  deriving DecidableEq, Repr

def line (s : String) : IRI := ⟨"http://example.org/line#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/line/data#" ++ s⟩

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/line/shapes#"
  Class := Class
  Property := Property
  classes := [.station, .hot, .exposed]
  properties := [.next]
  classIri
    | .station => line "Station"
    | .hot => line "Hot"
    | .exposed => line "Exposed"
  propertyIri | .next => line "next"
  range | .next => .anyEntity
  defs := [
    { cls := .exposed, expr := .and (.cls .station) (.some (.plus (.prop .next)) (.cls .hot)) } ]

abbrev ontology : Ontology :=
  .single "line" schema
    [("line", "http://example.org/line#"), ("ex", "http://example.org/line/data#")]

def records : Records ontology where
  base := [
    node (ex "s0") [.station] [has .next (ex "s1")],
    node (ex "s1") [.station] [has .next (ex "s2")],
    node (ex "s2") [.station, .hot],
    node (ex "s3") [.station] [unknown .next],
    node (ex "s4") [.station] [void .next (ex "v4")],
    node (ex "s5") [.station] [absent .next],
    node (ex "s6") [.station] [has .next (ex "x7")],
    node (ex "x7") [] [has .next (ex "s2")],
    node (ex "s8") [.station] [has .next (ex "s8")],
    node (ex "s9") [.station] [has .next (ex "s10")],
    node (ex "s10") [.station, .hot] ]
  events := [{ id := ex "ev_close_10", ends := [ex "s10"] }]
  statuses := [(ex "ev_close_10", .committed)]

def dataset : Dataset ontology := records.build

#guard (ClassifyReport.of dataset (classify dataset)).members.map
    (fun m => (m.className, m.entity, m.basis)) ==
  [("Exposed", ex "s0", "definition(Exposed)"), ("Exposed", ex "s1", "definition(Exposed)"),
   ("Exposed", ex "s6", "definition(Exposed)")]

end Line

namespace Inspection

inductive Class where
  | part | defect | faulty
  deriving DecidableEq, Repr

inductive Property where
  | hasDefect | madeFrom | inspector
  deriving DecidableEq, Repr

def ins (s : String) : IRI := ⟨"http://example.org/inspection#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/inspection/data#" ++ s⟩

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/inspection/shapes#"
  Class := Class
  Property := Property
  classes := [.part, .defect, .faulty]
  properties := [.hasDefect, .madeFrom, .inspector]
  classIri
    | .part => ins "Part"
    | .defect => ins "Defect"
    | .faulty => ins "Faulty"
  propertyIri
    | .hasDefect => ins "hasDefect"
    | .madeFrom => ins "madeFrom"
    | .inspector => ins "inspector"
  parents
    | .faulty => [.part]
    | _ => []
  range
    | .hasDefect => .entity .defect
    | .madeFrom => .entity .part
    | .inspector => .string
  rules := [
    { name := "faulty-inspected", target := .classes [.faulty], path := .prop .inspector,
      test := .minCount 1 } ]
  defs := [
    { cls := .faulty, expr := .and (.cls .part) (.some (.prop .hasDefect) (.cls .defect)) },
    { cls := .faulty, expr := .and (.cls .part) (.some (.prop .madeFrom) (.cls .faulty)) } ]

abbrev ontology : Ontology :=
  .single "inspection" schema [("ex", "http://example.org/inspection/data#")]

def records : Records ontology where
  base := [
    node (ex "part_1") [.faulty],
    node (ex "part_2") [.part] [has .hasDefect (ex "crack_2")],
    node (ex "part_3") [.part] [has .madeFrom (ex "part_2")],
    node (ex "part_4") [.part] [has .hasDefect (ex "crack_4"), has .madeFrom (ex "part_3")],
    node (ex "part_5") [.part] [has .madeFrom (ex "part_5")],
    node (ex "crack_2") [.defect],
    node (ex "crack_4") [.defect] ]

def dataset : Dataset ontology := records.build

#guard ontology.problems == []

#guard (Report.of dataset (check dataset)).violations.map (fun v => (v.rule, v.entity)) ==
  [("faulty-inspected", ex "part_1")]

#guard (ClassifyReport.of dataset (classify dataset)).members.map (fun m => (m.entity, m.basis)) ==
  [(ex "part_1", "recorded"), (ex "part_2", "definition(Faulty, 1)"),
   (ex "part_3", "definition(Faulty, 2)"),
   (ex "part_4", "definition(Faulty, 1), definition(Faulty, 2)")]

end Inspection

namespace Objects

def ex (s : String) : IRI := ⟨"http://example.org/objects/data#" ++ s⟩
def obj (s : String) : IRI := ⟨"http://example.org/objects#" ++ s⟩

inductive Class where
  | unit
  deriving DecidableEq, Repr

inductive Property where
  | hasPart | madeOf | label
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/objects/shapes#"
  Class := Class
  Property := Property
  classes := [.unit]
  properties := [.hasPart, .madeOf, .label]
  classIri | .unit => obj "Unit"
  propertyIri
    | .hasPart => obj "hasPart"
    | .madeOf => obj "madeOf"
    | .label => obj "label"
  range
    | .hasPart | .madeOf => .anyEntity
    | .label => .string
  rules := [
    { name := "part-labelled", target := .objectsOf .hasPart, path := .prop .label,
      test := .minCount 1 } ]

abbrev ontology : Ontology := .single "objects" schema [("ex", "http://example.org/objects/data#")]

def records : Records ontology where
  base := [
    node (ex "unit_1") [.unit]
      [has .hasPart (ex "part_labelled"), has .hasPart (ex "part_bare"), has .madeOf (ex "steel"),
       .raw .hasPart (.filled (.lit (.string "http://example.org/objects/data#part_named")))],
    node (ex "unit_2") [.unit]
      [unknown .hasPart, absent .hasPart, void .hasPart (ex "v_part"),
       .slot .hasPart (.unknown (some (ex "u_part")))],
    node (ex "part_labelled") [] [has .label "wheel"],
    node (ex "part_named") [.unit] ]

def dataset : Dataset ontology := records.build

#guard ontology.problems == []

#guard reports records
  [("default", "part-labelled", ex "part_bare"), ("default", "range(hasPart)", ex "unit_1")]
  [(ex "unit_2", ex "v_part", "hasPart")]

#guard (check dataset).entities == 4

def added : Records ontology where
  base := [node (ex "unit_1") [] [has .hasPart (ex "part_new")]]

def rechecked : LocalCheck ontology := localCheck dataset (dataset.append added)

#guard rechecked.rules.map (·.2) == ["consistent(hasPart)", "range(hasPart)", "part-labelled"]

#guard rechecked.findings.filterMap (fun
    | .rule _ r e _ => some (r.name, (dataset.append added).iri e)
    | _ => none) == [("part-labelled", ex "part_new")]

#guard Shacl.problems schema == []

abbrev orders : Schema :=
  { schema with
    rules := [
      { name := "star-less", target := .objectsOf .hasPart, path := .zeroOrMore (.prop .madeOf),
        test := .lessThan .label },
      { name := "inverse-less", target := .objectsOf .hasPart, path := .inv .madeOf,
        test := .not (.lessThanOrEquals .label) },
      { name := "forward-less", target := .objectsOf .hasPart, path := .prop .madeOf,
        test := .lessThan .label },
      { name := "class-star-less", target := .classes [.unit], path := .zeroOrMore (.prop .madeOf),
        test := .lessThan .label },
      { name := "star-equals", target := .objectsOf .hasPart, path := .zeroOrMore (.prop .madeOf),
        test := .equals .label } ] }

#guard Shacl.problems orders == [
  "rule star-less: an order comparison on the objects of a property follows a path that may " ++
    "stay at the object or start with an inverse step; " ++
    "SHACL engines stop on a blank node in an order comparison",
  "rule inverse-less: an order comparison on the objects of a property follows a path that may " ++
    "stay at the object or start with an inverse step; " ++
    "SHACL engines stop on a blank node in an order comparison"]

end Objects

namespace ClassifyLevel

inductive Class where
  | item | red | blue
  deriving DecidableEq, Repr

inductive Property where
  | link
  deriving DecidableEq, Repr

def toy (s : String) : IRI := ⟨"http://example.org/toy#" ++ s⟩

def redDef : Definition Class Property :=
  { cls := .red, expr := .and (.cls .item) (.some (.prop .link) (.cls .blue)) }

def blueDef : Definition Class Property :=
  { cls := .blue, expr := .and (.cls .item) (.some (.prop .link) (.cls .red)) }

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/toy/shapes#"
  Class := Class
  Property := Property
  classes := [.item, .red, .blue]
  properties := [.link]
  classIri
    | .item => toy "Item"
    | .red => toy "Red"
    | .blue => toy "Blue"
  propertyIri | .link => toy "link"
  range | .link => .entity .item
  defs := [redDef, blueDef]

def link (a b : Nat) : Fact schema := { subject := ⟨a⟩, prop := .link, slot := .filled ⟨b⟩ }

def graph : Graph schema where
  types := [(⟨0⟩, .item), (⟨1⟩, .item), (⟨2⟩, .item), (⟨2⟩, .blue), (⟨3⟩, .item), (⟨4⟩, .item),
    (⟨5⟩, .item), (⟨6⟩, .item)]
  facts := [link 0 1, link 1 2, link 3 4, link 4 3, link 5 1, link 5 2, link 6 6]

#guard ((graph.classify.instances .blue).map (·.idx)).mergeSort == [0, 2, 5]
#guard ((graph.classify.instances .red).map (·.idx)).mergeSort == [1, 5]
#guard ((graph.classify.instances .item).map (·.idx)).mergeSort == [0, 1, 2, 3, 4, 5, 6]

end ClassifyLevel

namespace Paths

def ex (s : String) : IRI := ⟨"http://example.org/paths/data#" ++ s⟩
def pth (s : String) : IRI := ⟨"http://example.org/paths#" ++ s⟩

inductive Class where
  | item | tool
  deriving DecidableEq, Repr

inductive Property where
  | next | label | site | within
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/paths/shapes#"
  Class := Class
  Property := Property
  classes := [.item, .tool]
  properties := [.next, .label, .site, .within]
  classIri
    | .item => pth "Item"
    | .tool => pth "Tool"
  propertyIri
    | .next => pth "next"
    | .label => pth "label"
    | .site => pth "site"
    | .within => pth "within"
  range
    | .next | .site | .within => .anyEntity
    | .label => .string
  rules := [
    { name := "site-known", target := .classes [.tool],
      path := .seq (.prop .site) (.zeroOrMore (.prop .within)), test := .minCount 1 } ]

abbrev ontology : Ontology := .single "paths" schema [("ex", "http://example.org/paths/data#")]

def records : Records ontology where
  base := [
    node (ex "a") [.item] [has .next (ex "b"), has .label "A"],
    node (ex "b") [.item] [has .next (ex "c")],
    node (ex "c") [.item] [has .next (ex "a")],
    node (ex "d") [.item],
    node (ex "s1") [] [has .within (ex "s2")],
    node (ex "s2") [] [has .within (ex "s3")],
    node (ex "t1") [.tool] [has .site (ex "s1")],
    node (ex "t2") [.tool] [unknown .site],
    node (ex "t3") [.tool] [absent .site],
    node (ex "t4") [.tool] ]

def dataset : Dataset ontology := records.build

def cellName : Cell → String
  | .filled (.node n) => (dataset.iri n).localName
  | .filled (.lit l) => l.show
  | .unknown _ => "unknown"
  | .absent => "absent"
  | .void _ => "void"

def reach (path : Path Property) (start : Value NodeId) : List String :=
  ((Check.Index.build (dataset.view.get .base)).follow path start).map cellName

def start (s : String) : Value NodeId := .node ((dataset.find? (ex s)).getD ⟨0⟩)

#guard ontology.problems == []

#guard reach (.zeroOrMore (.prop .next)) (start "a") == ["a", "b", "c"]

#guard reach (.plus (.prop .next)) (start "a") == ["b", "c", "a"]

#guard reach (.zeroOrMore (.prop .next)) (start "d") == ["d"]

#guard reach (.plus (.prop .next)) (start "d") == []

#guard ["t1", "t2", "t3", "t4"].map
    (reach (.seq (.prop .site) (.zeroOrMore (.prop .within))) ∘ start) ==
  [["s1", "s2", "s3"], ["unknown"], ["absent"], []]

#guard ["t1", "t2", "t3", "t4"].map (reach (.seq (.prop .site) (.plus (.prop .within))) ∘ start) ==
  [["s2", "s3"], [], [], []]

#guard reach (.alternative (.prop .next) (.prop .label)) (start "a") == ["b", "\"A\""]

#guard reach (.zeroOrMore (.inv .label)) (.lit (.string "A")) == ["\"A\"", "a"]

#guard reach (.zeroOrMore (.prop .next)) (.lit (.string "Zed")) == ["\"Zed\""]

#guard reports records [("default", "site-known", ex "t3"), ("default", "site-known", ex "t4")] []

#guard Shacl.problems schema == []

#guard (schema.rules.map (Shacl.exportRule schema)).map (Shacl.namedShape
    (Shacl.fixedPrefixes ++ [("pth", "http://example.org/paths#"),
      ("shapes", "http://example.org/paths/shapes#")])) ==
  ["shapes:site-known a sh:PropertyShape ;\n" ++
   "  sh:targetClass pth:Tool ;\n" ++
   "  sh:path ( pth:site [ sh:zeroOrMorePath pth:within ] ) ;\n" ++
   "  sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;\n" ++
   "  sh:qualifiedMinCount 1 .\n"]

def refusals : Schema :=
  { schema with
    rules := [
      { name := "star-then-inverse", target := .classes [.tool],
        path := .seq (.seq (.prop .site) (.zeroOrMore (.prop .within))) (.inv .site),
        test := .minCount 1 },
      { name := "inverse-star", target := .classes [.tool],
        path := .seq (.prop .site) (.zeroOrMore (.inv .within)), test := .minCount 1 },
      { name := "choice-then-inverse", target := .classes [.tool],
        path := .seq (.alternative (.inv .next) (.prop .site)) (.inv .site), test := .minCount 1 },
      { name := "no-marker-then-inverse", target := .classes [.tool],
        path := .seq (.alternative (.inv .next) (.zeroOrMore (.inv .within))) (.inv .site),
        test := .minCount 1 },
      { name := "star-then-forward", target := .classes [.tool],
        path := .seq (.seq (.prop .site) (.zeroOrMore (.prop .within))) (.prop .next),
        test := .minCount 1 } ] }

#guard Shacl.problems refusals == [
  "rule star-then-inverse: an inverse step follows a step that may end at a marker; " ++
    "a SHACL path would continue from the marker",
  "rule inverse-star: an inverse step follows a step that may end at a marker; " ++
    "a SHACL path would continue from the marker",
  "rule choice-then-inverse: an inverse step follows a step that may end at a marker; " ++
    "a SHACL path would continue from the marker"]

#guard Path.show schema
    (.seq (.alternative (.prop .next) (.inv .label)) (.zeroOrMore (.prop .within))) ==
  "(next|^label)/(within)*"

#guard Path.show schema (.zeroOrMore (.alternative (.prop .next) (.inv .label))) ==
  "(next|^label)*"

#guard Path.show schema (.plus (.alternative (.prop .next) (.prop .within))) == "(next|within)+"

#guard Path.show schema (.plus (.seq (.prop .next) (.prop .within))) == "(next/within)+"

end Paths

namespace DateTimes

def voc (s : String) : IRI := ⟨"http://example.org/datetimes#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/datetimes/data#" ++ s⟩

inductive Class where
  | run
  deriving DecidableEq, Repr

inductive Property where
  | time | stamp
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/datetimes/shapes#"
  Class := Class
  Property := Property
  classes := [.run]
  properties := [.time, .stamp]
  classIri | .run => voc "Run"
  propertyIri
    | .time => voc "time"
    | .stamp => voc "stamp"
  range
    | .time => .dateTime
    | .stamp => .dateTimeStamp

abbrev ontology : Ontology := .single "datetimes" schema

def rawDateTime (lexical : String) : Value IRI := .lit (.raw lexical (Rdf.xsd "dateTime"))

def records : Records ontology where
  base := [
    node (ex "r1") [.run] [has .time (DateTime.utc 2024 1 1 0 0),
      has .stamp (DateTime.utc 2024 1 1 0 0)],
    node (ex "r_low") [.run] [.raw .time (.filled (rawDateTime "0001-01-01T00:00:00+14:00"))],
    node (ex "r_high") [.run] [.raw .stamp (.filled (rawDateTime "9999-12-31T23:59:59-14:00"))],
    node (ex "r_day") [.run] [.raw .time (.filled (rawDateTime "2023-02-29T08:00:00"))],
    node (ex "r_day_zoned") [.run]
      [.raw .stamp (.filled (rawDateTime "2023-02-29T08:00:00+01:00"))] ]

def problems : List String :=
  let d := records.build
  ontology.contexts.flatMap fun c => Shacl.dataProblems (d.view.get c) d.iri

def zoned : String :=
  "\"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\\\\.[0-9]+)?" ++
    "(Z|[+-](0[0-9]|1[0-3]):[0-5][0-9]|[+-]14:00)$\""

def unzoned : String := "\"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\\\\.[0-9]+)?$\""

def rangeShapes : List String :=
  (schema.allRules.filter (·.name.startsWith "range(")).map fun r =>
    Shacl.namedShape (Shacl.fixedPrefixes ++ [("voc", "http://example.org/datetimes#"),
      ("shapes", "http://example.org/datetimes/shapes#")]) (Shacl.exportRule schema r)

end DateTimes

#guard Shacl.problems DateTimes.schema == []

#guard DateTimes.problems == [
  "http://example.org/datetimes/data#r_low: " ++
    "\"0001-01-01T00:00:00+14:00\"^^<http://www.w3.org/2001/XMLSchema#dateTime> is outside " ++
    "the years 0001 to 9999 in UTC; Lean data does not read it as a date-time, " ++
    "but SHACL engines do",
  "http://example.org/datetimes/data#r_high: " ++
    "\"9999-12-31T23:59:59-14:00\"^^<http://www.w3.org/2001/XMLSchema#dateTime> is outside " ++
    "the years 0001 to 9999 in UTC; Lean data does not read it as a date-time, " ++
    "but SHACL engines do"]

#guard DateTimes.rangeShapes == [
  "<http://example.org/datetimes/shapes#range(time)> a sh:PropertyShape ;\n" ++
  "  sh:targetSubjectsOf voc:time ;\n" ++
  "  sh:path voc:time ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:datatype xsd:dateTime ;\n" ++
  "      sh:pattern " ++ DateTimes.zoned ++ "\n" ++
  "    ]\n" ++
  "    [\n" ++
  "      sh:datatype xsd:dateTime ;\n" ++
  "      sh:pattern " ++ DateTimes.unzoned ++ "\n" ++
  "    ]\n" ++
  "  ) .\n",
  "<http://example.org/datetimes/shapes#range(stamp)> a sh:PropertyShape ;\n" ++
  "  sh:targetSubjectsOf voc:stamp ;\n" ++
  "  sh:path voc:stamp ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:datatype xsd:dateTime ;\n" ++
  "      sh:pattern " ++ DateTimes.zoned ++ "\n" ++
  "    ]\n" ++
  "  ) .\n"]

namespace Ranges

def voc (s : String) : IRI := ⟨"http://example.org/ranges#" ++ s⟩

inductive Class where
  | item
  deriving DecidableEq, Repr

inductive Property where
  | label | size | stamp
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ranges/shapes#"
  Class := Class
  Property := Property
  classes := [.item]
  properties := [.label, .size, .stamp]
  classIri | .item => voc "Item"
  propertyIri
    | .label => voc "label"
    | .size => voc "size"
    | .stamp => voc "stamp"
  range
    | .label => .langString
    | .size => .datatypes [.integer, .decimal]
    | .stamp => .datatypes [.dateTimeStamp]

def rangeShapes : List String :=
  (schema.allRules.filter (·.name.startsWith "range(")).map fun r =>
    Shacl.namedShape (Shacl.fixedPrefixes ++ [("voc", "http://example.org/ranges#"),
      ("shapes", "http://example.org/ranges/shapes#")]) (Shacl.exportRule schema r)

end Ranges

#guard Shacl.problems Ranges.schema == []

#guard Ranges.rangeShapes == [
  "<http://example.org/ranges/shapes#range(label)> a sh:PropertyShape ;\n" ++
  "  sh:targetSubjectsOf voc:label ;\n" ++
  "  sh:path voc:label ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [ sh:datatype rdf:langString ]\n" ++
  "  ) .\n",
  "<http://example.org/ranges/shapes#range(size)> a sh:PropertyShape ;\n" ++
  "  sh:targetSubjectsOf voc:size ;\n" ++
  "  sh:path voc:size ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:datatype xsd:integer ;\n" ++
  "      sh:pattern \"^[+-]?[0-9]+$\"\n" ++
  "    ]\n" ++
  "    [\n" ++
  "      sh:datatype xsd:decimal ;\n" ++
  "      sh:pattern \"^[+-]?([0-9]+(\\\\.[0-9]*)?|\\\\.[0-9]+)$\"\n" ++
  "    ]\n" ++
  "  ) .\n",
  "<http://example.org/ranges/shapes#range(stamp)> a sh:PropertyShape ;\n" ++
  "  sh:targetSubjectsOf voc:stamp ;\n" ++
  "  sh:path voc:stamp ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:datatype xsd:dateTime ;\n" ++
  "      sh:pattern " ++ DateTimes.zoned ++ "\n" ++
  "    ]\n" ++
  "  ) .\n"]

namespace Strings

def voc (s : String) : IRI := ⟨"http://example.org/strings#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/strings/data#" ++ s⟩

inductive Class where
  | item
  deriving DecidableEq, Repr

inductive Property where
  | code | part
  deriving DecidableEq, Repr

def codeSet : List (Char × Char) :=
  [('A', 'Z'), ('0', '9'), ('-', '-'), (']', ']'), ('^', '^'), ('\\', '\\')]

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/strings/shapes#"
  Class := Class
  Property := Property
  classes := [.item]
  properties := [.code, .part]
  classIri | .item => voc "Item"
  propertyIri
    | .code => voc "code"
    | .part => voc "part"
  range
    | .code => .string
    | .part => .anyEntity
  rules := [
    { name := "code-length", target := .classes [.item], path := .prop .code,
      test := .each (.and (.minLength 2) (.maxLength 5)) },
    { name := "code-charset", target := .classes [.item], path := .prop .code,
      test := .each (.pattern codeSet 2 (some 5)) },
    { name := "part-long", target := .classes [.item], path := .prop .code,
      test := .maxCount 0, when := .some (.prop .part) (.not (.maxLength 40)) } ]

abbrev ontology : Ontology := .single "strings" schema

def records : Records ontology where
  base := [
    node (ex "i1") [.item] [has .code "AB-1", has .part (ex "p1")],
    node (ex "i2") [.item] [has .code "가나다"],
    node (ex "i3") [.item] [has .code "A]^\\", has .part (ex "a_part_with_a_rather_long_name")] ]

def blank : Records ontology where
  base := [node (ex "i4") [.item] [has .code "AB", has .part ⟨"_:part"⟩]]

def reservedBlank : Records ontology where
  base := [node (ex "i5") [.item] [has .code "AB", has .part ⟨"urn:leanonia:blank:part"⟩]]

def problems (r : Records ontology) : List String :=
  let d := r.build
  ontology.contexts.flatMap fun c => Shacl.dataProblems (d.view.get c) d.iri

def shapes : List String :=
  (schema.allRules.filter (·.name.startsWith "code-")).map fun r =>
    Shacl.namedShape (Shacl.fixedPrefixes ++ [("voc", "http://example.org/strings#"),
      ("shapes", "http://example.org/strings/shapes#")]) (Shacl.exportRule schema r)

abbrev refused : Schema :=
  { schema with
    rules := [
      { name := "empty", target := .classes [.item], path := .prop .code,
        test := .each (.pattern [] 1 none) },
      { name := "reversed", target := .classes [.item], path := .prop .code,
        test := .each (.not (.pattern [('Z', 'A')] 1 none)) },
      { name := "tab", target := .classes [.item], path := .prop .code,
        test := .minCountOf 1 (.and (.minLength 1) (.pattern [('A', 'Z'), ('\t', '\t')] 1 none)) },
      { name := "delete", target := .classes [.item], path := .prop .code,
        test := .maxCount 1, when := .some (.prop .code) (.pattern [('a', '\xFF')] 1 none) } ] }

abbrev zeros : Schema :=
  { schema with
    rules := [
      { name := "zero", target := .classes [.item], path := .prop .code,
        test := .each (.minLength 0) },
      { name := "not-zero", target := .classes [.item], path := .prop .code,
        test := .minCountOf 1 (.not (.minLength 0)) },
      { name := "when-zero", target := .classes [.item], path := .prop .code,
        test := .maxCount 1, when := .some (.prop .part) (.or (.maxLength 3) (.minLength 0)) },
      { name := "one", target := .classes [.item], path := .prop .code,
        test := .each (.minLength 1) } ] }

abbrev twice : Schema :=
  { schema with
    rules := [
      { name := "two-min", target := .classes [.item], path := .prop .code,
        test := .each (.and (.minLength 2) (.minLength 3)) },
      { name := "two-not", target := .classes [.item], path := .prop .code,
        test := .each (.and (.not (.minLength 6)) (.not (.maxLength 1))) } ] }

def twiceShapes : List String :=
  twice.rules.map fun r =>
    Shacl.namedShape (Shacl.fixedPrefixes ++ [("voc", "http://example.org/strings#"),
      ("shapes", "http://example.org/strings/shapes#")]) (Shacl.exportRule twice r)

abbrev lengths : Schema :=
  { schema with
    rules := [
      { name := "short", target := .classes [.item], path := .prop .code,
        test := .each (.pattern [('A', 'Z')] 3 (some 2)) },
      { name := "not-short", target := .classes [.item], path := .prop .code,
        test := .each (.not (.pattern [('A', 'Z')] 3 (some 2))) },
      { name := "huge-max", target := .classes [.item], path := .prop .code,
        test := .each (.or (.minLength 1) (.pattern [('A', 'Z')] 1 (some 2147483648))) },
      { name := "huge-min", target := .classes [.item], path := .prop .code,
        test := .maxCount 1, when := .some (.prop .code) (.pattern [('A', 'Z')] 2147483648 none) },
      { name := "both", target := .classes [.item], path := .prop .code,
        test := .minCountOf 1 (.and (.minLength 1) (.pattern [('Z', 'A')] 3 (some 2))) },
      { name := "exact", target := .classes [.item], path := .prop .code,
        test := .each (.pattern [('A', 'Z')] 3 (some 3)) },
      { name := "widest", target := .classes [.item], path := .prop .code,
        test := .each (.pattern [('A', 'Z')] 2147483647 (some 2147483647)) },
      { name := "unbounded", target := .classes [.item], path := .prop .code,
        test := .each (.pattern [('A', 'Z')] 2147483647 none) } ] }

end Strings

#guard Shacl.problems Strings.schema == []

#guard reports Strings.records
  [("default", "code-charset", Strings.ex "i2"), ("default", "part-long", Strings.ex "i3")] []

#guard Strings.problems Strings.records == []

#guard Strings.problems Strings.blank == [
  "rule part-long: http://example.org/strings/data#i4 has the value _:part, which the view " ++
    "writes as an urn:leanonia:blank: IRI; SHACL engines would measure that IRI instead"]

#guard Strings.problems Strings.reservedBlank == [
  "an entity has the IRI urn:leanonia:blank:part, which the view reserves for blank nodes"]

#guard Shacl.problems Strings.zeros == [
  "rule zero: minLength is 0; SHACL engines differ on a blank node",
  "rule not-zero: minLength is 0; SHACL engines differ on a blank node",
  "rule when-zero: minLength is 0; SHACL engines differ on a blank node"]

#guard Strings.twiceShapes == [
  "shapes:two-min a sh:PropertyShape ;\n" ++
  "  sh:targetClass voc:Item ;\n" ++
  "  sh:path voc:code ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:and (\n" ++
  "        [ sh:minLength 2 ]\n" ++
  "        [ sh:minLength 3 ]\n" ++
  "      )\n" ++
  "    ]\n" ++
  "  ) .\n",
  "shapes:two-not a sh:PropertyShape ;\n" ++
  "  sh:targetClass voc:Item ;\n" ++
  "  sh:path voc:code ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:not [ sh:minLength 6 ] ;\n" ++
  "      sh:not [ sh:maxLength 1 ]\n" ++
  "    ]\n" ++
  "  ) .\n"]

#guard Shacl.problems Strings.refused == [
  "rule empty: a pattern lists no characters; SHACL engines reject an empty set",
  "rule reversed: a pattern has an interval that starts after it ends; SHACL engines reject it",
  "rule tab: a pattern allows a control character; " ++
    "SHACL engines differ on a line break at the end of a value",
  "rule delete: a pattern allows a control character; " ++
    "SHACL engines differ on a line break at the end of a value"]

#guard Shacl.problems Strings.lengths == [
  "rule short: a pattern allows at most 2 characters but at least 3; SHACL engines reject it",
  "rule not-short: a pattern allows at most 2 characters but at least 3; SHACL engines reject it",
  "rule huge-max: a pattern repeats more than 2147483647 times; SHACL engines reject it",
  "rule huge-min: a pattern repeats more than 2147483647 times; SHACL engines reject it",
  "rule both: a pattern has an interval that starts after it ends; SHACL engines reject it",
  "rule both: a pattern allows at most 2 characters but at least 3; SHACL engines reject it"]

#guard Shacl.charsetPattern Strings.codeSet 2 (some 5) == "^[A-Z0-9\\-\\]\\^\\\\]{2,5}$"
#guard Shacl.charsetPattern [('[', '['), ('가', '힣')] 1 none == "^[\\[가-힣]{1,}$"

#guard Strings.shapes == [
  "shapes:code-length a sh:PropertyShape ;\n" ++
  "  sh:targetClass voc:Item ;\n" ++
  "  sh:path voc:code ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:minLength 2 ;\n" ++
  "      sh:maxLength 5\n" ++
  "    ]\n" ++
  "  ) .\n",
  "shapes:code-charset a sh:PropertyShape ;\n" ++
  "  sh:targetClass voc:Item ;\n" ++
  "  sh:path voc:code ;\n" ++
  "  sh:or (\n" ++
  "    [ sh:class hrdf:Unknown ]\n" ++
  "    [ sh:hasValue hrdf:Absent ]\n" ++
  "    [ sh:class hrdf:Void ]\n" ++
  "    [\n" ++
  "      sh:pattern \"^[A-Z0-9\\\\-\\\\]\\\\^\\\\\\\\]{2,5}$\" ;\n" ++
  "      sh:not [ sh:pattern \"\\n$\" ]\n" ++
  "    ]\n" ++
  "  ) .\n"]

namespace Nested

def nst (s : String) : IRI := ⟨"http://example.org/nested#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/nested/data#" ++ s⟩

inductive Class where
  | device | part
  deriving DecidableEq, Repr

inductive Property where
  | part | label | mass
  deriving DecidableEq, Repr

def labelled : ValueTest Class Property := .property (.prop .label) (.minCount 1)

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/nested/shapes#"
  Class := Class
  Property := Property
  classes := [.device, .part]
  properties := [.part, .label, .mass]
  classIri
    | .device => nst "Device"
    | .part => nst "Part"
  propertyIri
    | .part => nst "part"
    | .label => nst "label"
    | .mass => nst "mass"
  range
    | .part => .anyEntity
    | .label => .string
    | .mass => .decimal
  rules := [
    { name := "labelled-part-mass", target := .classes [.device], path := .prop .mass,
      test := .minCount 1, when := .some (.prop .part) labelled },
    { name := "unlabelled-part-mass", target := .classes [.device], path := .prop .mass,
      test := .minCount 1, when := .not (.some (.prop .part) labelled) } ]

abbrev ontology : Ontology := .single "nested" schema [("ex", "http://example.org/nested/data#")]

def records : Records ontology where
  base := [
    node (ex "p1") [.part] [has .label "A"],
    node (ex "p2") [.part],
    node (ex "p3") [.part] [unknown .label],
    node (ex "p4") [.part] [void .label (ex "v9")],
    node (ex "d1") [.device] [has .part (ex "p1"), has .part (ex "p2")],
    node (ex "d2") [.device] [unknown .part],
    node (ex "d3") [.device] [absent .part],
    node (ex "d4") [.device] [void .part (ex "v4")],
    node (ex "d5") [.device] [.raw .part (.filled (.lit (.string "x")))],
    node (ex "d6") [.device] [.raw .part (.filled (.lit (.quantity ⟨5, nst "KiloGM"⟩)))],
    node (ex "d7") [.device],
    node (ex "d8") [.device] [has .part (ex "p3")],
    node (ex "d9") [.device] [has .part (ex "p4")],
    node (ex "d10") [.device] [has .part (ex "p1")] ]

def dataset : Dataset ontology := records.build

def idx : Check.Index schema := Check.Index.build (dataset.view.get .base)

def devices : List NodeId :=
  (List.range 10).map fun i => (dataset.find? (ex s!"d{i + 1}")).getD ⟨0⟩

def verdicts (t : Test Class Property) : List Check.Verdict :=
  devices.map fun e =>
    Check.Test.verdict idx dataset.iri t (.node e) (idx.follow (.prop .part) (.node e))

def active (c : Condition Class Property) : List Bool :=
  devices.map (idx.when dataset.iri true c)

#guard ontology.problems == []

#guard verdicts (.each labelled) ==
  [.violated, .satisfied, .satisfied, .pending, .violated, .violated, .satisfied, .satisfied,
   .pending, .satisfied]

#guard verdicts (.not (.each labelled)) ==
  [.satisfied, .violated, .violated, .pending, .satisfied, .satisfied, .violated, .violated,
   .pending, .violated]

#guard verdicts (.minCountOf 1 labelled) ==
  [.satisfied, .satisfied, .violated, .pending, .violated, .violated, .violated, .satisfied,
   .pending, .satisfied]

#guard verdicts (.maxCountOf 0 labelled) ==
  [.violated, .satisfied, .satisfied, .pending, .satisfied, .satisfied, .satisfied, .violated,
   .pending, .violated]

#guard verdicts (.each (.node [(.prop .label, .minCount 1), (.prop .label, .maxCount 1)])) ==
  verdicts (.each labelled)

#guard active (.some (.prop .part) labelled) ==
  [true, false, false, false, false, false, false, true, false, true]

#guard active (.not (.some (.prop .part) labelled)) ==
  [false, true, true, true, true, true, true, false, false, false]

#guard reports records [
  ("default", "labelled-part-mass", ex "d1"),
  ("default", "labelled-part-mass", ex "d8"),
  ("default", "labelled-part-mass", ex "d10"),
  ("default", "unlabelled-part-mass", ex "d2"),
  ("default", "unlabelled-part-mass", ex "d3"),
  ("default", "unlabelled-part-mass", ex "d4"),
  ("default", "unlabelled-part-mass", ex "d5"),
  ("default", "unlabelled-part-mass", ex "d6"),
  ("default", "unlabelled-part-mass", ex "d7"),
  ("default", "range(part)", ex "d5"),
  ("default", "range(part)", ex "d6")]
  [(ex "d4", ex "v4", "part"), (ex "p4", ex "v9", "label")]

end Nested

end LeanoniaTest.Check
