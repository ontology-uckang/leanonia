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

def consistentFails (cells : List Cell) : Bool :=
  (Check.Test.judge (fun (_ : ValueTest Unit) _ => true) .consistent cells).isSome

#guard consistentFails [.filled (.lit (.decimal 5)), .absent]
#guard consistentFails [.filled (.lit (.decimal 5)), .unknown none]
#guard !consistentFails [.unknown none, .unknown (some ⟨3⟩)]
#guard !consistentFails [.unknown none, .absent]
#guard !consistentFails [.absent, .void ⟨7⟩]
#guard !consistentFails [.filled (.lit (.decimal 5)), .void ⟨7⟩]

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

end LeanoniaTest.Check
