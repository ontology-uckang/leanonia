import Std.Data.HashMap
set_option autoImplicit false

namespace Leanonia

structure IRI where
  val : String
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

instance : ToString IRI := ⟨IRI.val⟩

def IRI.localName (i : IRI) : String :=
  let afterHash := (i.val.splitOn "#").getLastD i.val
  (afterHash.splitOn "/").getLastD afterHash

structure NodeId where
  idx : Nat
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

structure Decimal where
  mantissa : Int
  scale : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Decimal
instance (n : Nat) : OfNat Decimal n := ⟨⟨n, 0⟩⟩
instance : OfScientific Decimal where
  ofScientific m neg e := if neg then ⟨m, e⟩ else ⟨m * 10 ^ e, 0⟩
instance : Neg Decimal := ⟨fun d => ⟨-d.mantissa, d.scale⟩⟩
def lt (a b : Decimal) : Prop := a.mantissa * 10 ^ b.scale < b.mantissa * 10 ^ a.scale
def le (a b : Decimal) : Prop := a.mantissa * 10 ^ b.scale ≤ b.mantissa * 10 ^ a.scale
instance : LT Decimal := ⟨lt⟩
instance : LE Decimal := ⟨le⟩
instance (a b : Decimal) : Decidable (a < b) := Int.decLt _ _
instance (a b : Decimal) : Decidable (a ≤ b) := Int.decLe _ _
def eqv (a b : Decimal) : Bool := a.mantissa * 10 ^ b.scale == b.mantissa * 10 ^ a.scale
end Decimal

structure Date where
  year : Int
  month : Nat
  day : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Quantity where
  value : Decimal
  unit : IRI
  deriving DecidableEq, Repr

structure Text where
  value : String
  lang : Option String := none
  deriving DecidableEq, Hashable, Repr, Inhabited

instance : Coe String Text := ⟨fun s => { value := s }⟩

inductive Literal where
  | string (s : String)
  | langString (s lang : String)
  | boolean (b : Bool)
  | integer (i : Int)
  | decimal (d : Decimal)
  | date (d : Date)
  | quantity (q : Quantity)
  | rawQuantity (value : Literal) (unit : Option IRI)
  | raw (lexical : String) (datatype : IRI)
  deriving DecidableEq, Repr

inductive Value (Ref : Type) where
  | node (r : Ref)
  | lit (l : Literal)
  deriving DecidableEq, Repr

def Value.map {A B : Type} (f : A → B) : Value A → Value B
  | .node r => .node (f r)
  | .lit l => .lit l

def Value.refs {Ref : Type} : Value Ref → List Ref
  | .node r => [r]
  | .lit _ => []

inductive Range (C : Type) where
  | string
  | text
  | boolean
  | integer
  | decimal
  | date
  | quantity (units : List IRI)
  | entity (c : C)
  | anyEntity
  deriving Repr

@[reducible] def Range.El {C : Type} (r : Range C) (Ref : Type) : Type :=
  match r with
  | .string => String
  | .text => Text
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .quantity _ => Quantity
  | .entity _ => Ref
  | .anyEntity => Ref

def Range.encode {C Ref : Type} : (r : Range C) → r.El Ref → Value Ref
  | .string, s => .lit (.string s)
  | .text, t => match t.lang with
    | none => .lit (.string t.value)
    | some l => .lit (.langString t.value l)
  | .boolean, b => .lit (.boolean b)
  | .integer, i => .lit (.integer i)
  | .decimal, d => .lit (.decimal d)
  | .date, d => .lit (.date d)
  | .quantity _, q => .lit (.quantity q)
  | .entity _, x => .node x
  | .anyEntity, x => .node x

def Range.decode {C Ref : Type} : (r : Range C) → Value Ref → Option (r.El Ref)
  | .string, .lit (.string s) => some s
  | .text, .lit (.string s) => some { value := s }
  | .text, .lit (.langString s l) => some { value := s, lang := some l }
  | .boolean, .lit (.boolean b) => some b
  | .integer, .lit (.integer i) => some i
  | .decimal, .lit (.decimal d) => some d
  | .date, .lit (.date d) => some d
  | .quantity _, .lit (.quantity q) => some q
  | .entity _, .node x => some x
  | .anyEntity, .node x => some x
  | _, _ => none

def Range.mapRef {C A B : Type} (f : A → B) : (r : Range C) → r.El A → r.El B
  | .string, s => s
  | .text, t => t
  | .boolean, b => b
  | .integer, i => i
  | .decimal, d => d
  | .date, d => d
  | .quantity _, q => q
  | .entity _, x => f x
  | .anyEntity, x => f x

def Range.refs {C Ref : Type} : (r : Range C) → r.El Ref → List Ref
  | .entity _, x => [x]
  | .anyEntity, x => [x]
  | _, _ => []

inductive Slot (Ref α : Type) where
  | filled (a : α)
  | unknown (u : Option Ref)
  | absent
  | void (v : Ref)
  deriving DecidableEq, Repr

def Slot.map {A B α β : Type} (f : A → B) (g : α → β) : Slot A α → Slot B β
  | .filled a => .filled (g a)
  | .unknown u => .unknown (u.map f)
  | .absent => .absent
  | .void v => .void (f v)

def Slot.refs {Ref α : Type} (inner : α → List Ref) : Slot Ref α → List Ref
  | .filled a => inner a
  | .unknown (some u) => [u]
  | .void v => [v]
  | _ => []

inductive Path (P : Type) where
  | prop (p : P)
  | inv (p : P)
  | seq (first rest : Path P)
  | plus (step : Path P)
  deriving Repr

inductive ValueTest (C : Type) where
  | isA (c : C)
  | fits (r : Range C)
  | unitIn (units : List IRI)
  | atLeast (k : Literal)
  | atMost (k : Literal)
  | greaterThan (k : Literal)
  | lessThan (k : Literal)
  | oneOf (values : List (Value IRI))
  | not (t : ValueTest C)
  | and (a b : ValueTest C)
  | or (a b : ValueTest C)

inductive Test (C : Type) where
  | minCount (n : Nat)
  | maxCount (n : Nat)
  | each (t : ValueTest C)
  | minCountOf (n : Nat) (t : ValueTest C)
  | maxCountOf (n : Nat) (t : ValueTest C)
  | stated
  | consistent

inductive Target (C P : Type) where
  | classes (cs : List C)
  | subjectsOf (p : P)

inductive Condition (C P : Type) where
  | always
  | is (c : C)
  | some (path : Path P) (t : ValueTest C)
  | not (c : Condition C P)
  | and (a b : Condition C P)
  | or (a b : Condition C P)

structure Rule (C P : Type) where
  name : String
  target : Target C P
  path : Path P
  test : Test C
  when : Condition C P := .always
  message : String := ""

inductive ClassExpr (C P : Type) where
  | cls (c : C)
  | and (a b : ClassExpr C P)
  | some (path : Path P) (e : ClassExpr C P)

structure Definition (C P : Type) where
  cls : C
  expr : ClassExpr C P

structure Schema where
  name : String
  shapeNamespace : String
  Class : Type
  Property : Type
  [classEq : DecidableEq Class]
  [propertyEq : DecidableEq Property]
  classes : List Class
  properties : List Property
  classes_complete : ∀ c : Class, c ∈ classes := by
    intro c; cases c <;> (set_option maxRecDepth 100000 in decide)
  properties_complete : ∀ p : Property, p ∈ properties := by
    intro p; cases p <;> (set_option maxRecDepth 100000 in decide)
  classIri : Class → IRI
  propertyIri : Property → IRI
  className : Class → String := fun c => (classIri c).localName
  propertyName : Property → String := fun p => (propertyIri p).localName
  parents : Class → List Class := fun _ => []
  range : Property → Range Class
  slots : Class → List Property := fun _ => []
  rules : List (Rule Class Property) := []
  defs : List (Definition Class Property) := []

attribute [instance] Schema.classEq Schema.propertyEq

namespace Util

def duplicates {α : Type} [DecidableEq α] (xs : List α) : List α :=
  (xs.filter (fun x => xs.count x > 1)).eraseDups

def isFragmentSafe (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun ch =>
    ch.isAlphanum || (ch.val ≥ 128 && !ch.isWhitespace) || ['-', '.', '_', '(', ')'].contains ch

end Util

namespace Schema
variable (S : Schema)

def supers (c : S.Class) : List S.Class :=
  Nat.repeat (fun acc => acc ++ ((acc.flatMap S.parents).filter (· ∉ acc)).eraseDups)
    S.classes.length [c]

def isSubclass (c d : S.Class) : Bool := (S.supers c).contains d

def derivedRules : List (Rule S.Class S.Property) :=
  S.properties.flatMap fun p =>
    let l := S.propertyName p
    let declaring := S.classes.filter (fun c => p ∈ S.slots c)
    let slot : List (Rule S.Class S.Property) :=
      if declaring.isEmpty then []
      else [{ name := s!"slot({l})", target := .classes declaring, path := .prop p,
              test := .stated }]
    let unit : List (Rule S.Class S.Property) :=
      match S.range p with
      | .quantity units =>
        [{ name := s!"unit({l})", target := .subjectsOf p, path := .prop p,
           test := .each (.unitIn units) }]
      | _ => []
    slot ++
    [{ name := s!"consistent({l})", target := .subjectsOf p, path := .prop p, test := .consistent },
     { name := s!"range({l})", target := .subjectsOf p, path := .prop p,
       test := .each (.fits (S.range p)) }] ++
    unit

def allRules : List (Rule S.Class S.Property) := S.derivedRules ++ S.rules

def classOfIri? (i : IRI) : Option S.Class := S.classes.find? (S.classIri · == i)
def propertyOfIri? (i : IRI) : Option S.Property := S.properties.find? (S.propertyIri · == i)

def problems : List String :=
  (Util.duplicates (S.classes.map S.classIri)).map (s!"duplicate class IRI {·}") ++
  (Util.duplicates (S.properties.map S.propertyIri)).map (s!"duplicate property IRI {·}") ++
  ((S.classes.map S.className ++ S.properties.map S.propertyName).filter
      (! Util.isFragmentSafe ·)).map (s!"name is empty or not IRI-safe: {·}") ++
  (Util.duplicates (S.classes.map S.className)).map (s!"duplicate class name {·}") ++
  (Util.duplicates (S.properties.map S.propertyName)).map (s!"duplicate property name {·}") ++
  (Util.duplicates (S.allRules.map Rule.name)).map (s!"duplicate rule name {·}") ++
  ((S.allRules.map Rule.name).filter (! Util.isFragmentSafe ·)).map
    (s!"rule name is not IRI-safe: {·}") ++
  (S.properties.filter (fun p => match S.range p with
      | .quantity [] => true
      | _ => false)).map (s!"no units declared for {S.propertyIri ·}")

end Schema

inductive Context (A : Type) where
  | base
  | aspect (a : A)
  deriving DecidableEq, Repr

structure Binding (B : Schema) (A : Type) (schema : A → Schema) where
  left : A
  leftClass : (schema left).Class
  right : A
  rightClass : (schema right).Class
  when : Condition B.Class B.Property := .always

def Binding.name {B : Schema} {A : Type} {schema : A → Schema} (b : Binding B A schema) :
    String :=
  s!"binding({(schema b.left).className b.leftClass} ~ {(schema b.right).className b.rightClass})"

structure Ontology where
  name : String
  base : Schema
  Aspect : Type
  [aspectEq : DecidableEq Aspect]
  aspects : List Aspect
  aspects_complete : ∀ a : Aspect, a ∈ aspects := by intro a; cases a <;> decide
  schema : Aspect → Schema
  graphIri : Aspect → IRI
  bindings : List (Binding base Aspect schema) := []
  prefixes : List (String × String) := []

attribute [instance] Ontology.aspectEq

abbrev Ontology.single (name : String) (base : Schema)
    (prefixes : List (String × String) := []) : Ontology where
  name := name
  base := base
  Aspect := Empty
  aspects := []
  schema := fun a => nomatch a
  graphIri := fun a => nomatch a
  prefixes := prefixes

namespace Ontology
variable (O : Ontology)

@[reducible] def schemaOf : Context O.Aspect → Schema
  | .base => O.base
  | .aspect a => O.schema a

def contexts : List (Context O.Aspect) := .base :: O.aspects.map .aspect

def contextName (c : Context O.Aspect) : String := (O.schemaOf c).name

def vocabulary : List (String × String × IRI) :=
  O.contexts.flatMap fun c =>
    let S := O.schemaOf c
    S.classes.map (fun k => (O.contextName c, "class", S.classIri k)) ++
    S.properties.map (fun p => (O.contextName c, "property", S.propertyIri p))

def problems : List String :=
  (O.contexts.flatMap fun c => (O.schemaOf c).problems.map (s!"{O.contextName c}: {·}")) ++
  (Util.duplicates (O.contexts.map O.contextName)).map (s!"duplicate context name {·}") ++
  (Util.duplicates (O.contexts.map (O.schemaOf · |>.shapeNamespace))).map
    (s!"duplicate shape namespace {·}") ++
  (Util.duplicates (O.aspects.map O.graphIri)).map (s!"duplicate graph IRI {·}") ++
  (Util.duplicates (O.bindings.map Binding.name)).map (s!"duplicate binding {·}")

end Ontology

inductive Stmt (S : Schema) where
  | slot (p : S.Property) (s : Slot IRI ((S.range p).El IRI))
  | raw (p : S.Property) (s : Slot IRI (Value IRI))

inductive Entry (S : Schema) where
  | node (subject : IRI) (types : List S.Class) (stmts : List (Stmt S))
  | accepts (void : IRI) (classes : List S.Class)

structure Event (Ref : Type) where
  id : Ref
  fills : List (Ref × Value Ref) := []
  begins : List Ref := []
  ends : List Ref := []

inductive Status where
  | committed
  | aborted
  deriving DecidableEq, Repr

structure Records (O : Ontology) where
  base : List (Entry O.base) := []
  aspects : (a : O.Aspect) → List (Entry (O.schema a)) := fun _ => []
  events : List (Event IRI) := []
  statuses : List (IRI × Status) := []

def has {S : Schema} (p : S.Property) (x : (S.range p).El IRI) : Stmt S := .slot p (.filled x)
def unknown {S : Schema} (p : S.Property) : Stmt S := .slot p (.unknown none)
def absent {S : Schema} (p : S.Property) : Stmt S := .slot p .absent
def void {S : Schema} (p : S.Property) (v : IRI) : Stmt S := .slot p (.void v)
def node {S : Schema} (subject : IRI) (types : List S.Class) (stmts : List (Stmt S) := []) :
    Entry S :=
  .node subject types stmts
def accepts {S : Schema} (v : IRI) (classes : List S.Class) : Entry S := .accepts v classes

def Stmt.iris {S : Schema} : Stmt S → List IRI
  | .slot p s => s.refs ((S.range p).refs)
  | .raw _ s => s.refs Value.refs

def Entry.iris {S : Schema} : Entry S → List IRI
  | .node s _ stmts => s :: stmts.flatMap Stmt.iris
  | .accepts v _ => [v]

def Event.map {A B : Type} (f : A → B) (ev : Event A) : Event B :=
  { id := f ev.id, fills := ev.fills.map (fun (v, x) => (f v, x.map f)),
    begins := ev.begins.map f, ends := ev.ends.map f }

def Event.iris (ev : Event IRI) : List IRI :=
  ev.id :: ev.fills.flatMap (fun (v, x) => v :: x.refs) ++ ev.begins ++ ev.ends

def Records.iris {O : Ontology} (r : Records O) : List IRI :=
  r.base.flatMap Entry.iris ++ O.aspects.flatMap (fun a => (r.aspects a).flatMap Entry.iris) ++
  r.events.flatMap Event.iris ++ r.statuses.map (·.1)

structure Fact (S : Schema) where
  subject : NodeId
  prop : S.Property
  slot : Slot NodeId ((S.range prop).El NodeId)

structure Misfit (S : Schema) where
  subject : NodeId
  prop : S.Property
  value : Value NodeId

structure Graph (S : Schema) where
  types : List (NodeId × S.Class) := []
  facts : List (Fact S) := []
  misfits : List (Misfit S) := []
  accepts : List (NodeId × S.Class) := []

structure Graphs (O : Ontology) where
  base : Graph O.base := {}
  aspects : (a : O.Aspect) → Graph (O.schema a) := fun _ => {}

structure Dataset (O : Ontology) where
  names : Array IRI := #[]
  graphs : Graphs O := {}
  events : List (Event NodeId) := []
  statuses : List (NodeId × Status) := []

namespace Graph
variable {S : Schema} (g : Graph S)

def typesOf (e : NodeId) : List S.Class := (g.types.filter (·.1 == e)).map (·.2)

def values (e : NodeId) (p : S.Property) : List (Slot NodeId ((S.range p).El NodeId)) :=
  g.facts.filterMap fun f => if h : f.subject = e ∧ f.prop = p then some (h.2 ▸ f.slot) else none

def cells (e : NodeId) (p : S.Property) : List (Slot NodeId (Value NodeId)) :=
  let stated := (g.facts.filter (fun f => f.subject == e && f.prop == p)).map
    (fun f => f.slot.map id (S.range f.prop).encode)
  let misfit := (g.misfits.filter (fun m => m.subject == e && m.prop == p)).map
    (fun m => Slot.filled m.value)
  (stated ++ misfit).eraseDups

end Graph

def Graphs.get {O : Ontology} (gs : Graphs O) : (c : Context O.Aspect) → Graph (O.schemaOf c)
  | .base => gs.base
  | .aspect a => gs.aspects a

structure Interner where
  names : Array IRI
  index : Std.HashMap IRI NodeId

def Interner.ofNames (names : Array IRI) : Interner :=
  { names, index := (names.foldl (fun (m, k) i => (m.insert i ⟨k⟩, k + 1))
      ((∅ : Std.HashMap IRI NodeId), 0)).1 }

def Interner.add (st : Interner) (i : IRI) : Interner :=
  if st.index.contains i then st
  else { names := st.names.push i, index := st.index.insert i ⟨st.names.size⟩ }

def Interner.id (st : Interner) (i : IRI) : NodeId := st.index.getD i default

namespace Entry
variable {S : Schema} (ref : IRI → NodeId)

def typeRows : Entry S → List (NodeId × S.Class)
  | .node s ts _ => ts.map (ref s, ·)
  | .accepts _ _ => []

def stmtFact (s : NodeId) : Stmt S → Option (Fact S)
  | .slot p x => some ⟨s, p, x.map ref ((S.range p).mapRef ref)⟩
  | .raw p (.filled v) => ((S.range p).decode (v.map ref)).map fun y => ⟨s, p, .filled y⟩
  | .raw p (.unknown u) => some ⟨s, p, .unknown (u.map ref)⟩
  | .raw p .absent => some ⟨s, p, .absent⟩
  | .raw p (.void v) => some ⟨s, p, .void (ref v)⟩

def stmtMisfit (s : NodeId) : Stmt S → Option (Misfit S)
  | .raw p (.filled v) =>
    match (S.range p).decode (v.map ref) with
    | some _ => none
    | none => some ⟨s, p, v.map ref⟩
  | _ => none

def factRows : Entry S → List (Fact S)
  | .node s _ stmts => stmts.filterMap (stmtFact ref (ref s))
  | .accepts _ _ => []

def misfitRows : Entry S → List (Misfit S)
  | .node s _ stmts => stmts.filterMap (stmtMisfit ref (ref s))
  | .accepts _ _ => []

def acceptRows : Entry S → List (NodeId × S.Class)
  | .accepts v cs => cs.map (ref v, ·)
  | .node _ _ _ => []

end Entry

def Graph.add {S : Schema} (g : Graph S) (ref : IRI → NodeId) (es : List (Entry S)) : Graph S :=
  { types := g.types ++ es.flatMap (Entry.typeRows ref)
    facts := g.facts ++ es.flatMap (Entry.factRows ref)
    misfits := g.misfits ++ es.flatMap (Entry.misfitRows ref)
    accepts := g.accepts ++ es.flatMap (Entry.acceptRows ref) }

def Graph.Extends {S : Schema} (g g' : Graph S) : Prop :=
  g.types <+: g'.types ∧ g.facts <+: g'.facts ∧ g.misfits <+: g'.misfits ∧
    g.accepts <+: g'.accepts

theorem Graph.add_extends {S : Schema} (g : Graph S) (ref : IRI → NodeId) (es : List (Entry S)) :
    Graph.Extends g (g.add ref es) := by
  simp [Graph.Extends, Graph.add]

theorem Interner.add_prefix (st : Interner) (i : IRI) :
    st.names.toList <+: (st.add i).names.toList := by
  unfold Interner.add
  split
  · exact List.prefix_refl _
  · simp [Array.toList_push]

theorem Interner.foldl_prefix (l : List IRI) (st : Interner) :
    st.names.toList <+: (l.foldl Interner.add st).names.toList := by
  induction l generalizing st with
  | nil => exact List.prefix_refl _
  | cons i rest ih => exact (Interner.add_prefix st i).trans (ih (st.add i))

namespace Dataset
variable {O : Ontology}

def append (d : Dataset O) (r : Records O) : Dataset O :=
  let st := r.iris.foldl Interner.add (Interner.ofNames d.names)
  { names := st.names
    graphs := { base := d.graphs.base.add st.id r.base
                aspects := fun a => (d.graphs.aspects a).add st.id (r.aspects a) }
    events := d.events ++ r.events.map (Event.map st.id)
    statuses := d.statuses ++ r.statuses.map (fun (e, s) => (st.id e, s)) }

def iri (d : Dataset O) (n : NodeId) : IRI := d.names.getD n.idx default

def find? (d : Dataset O) (i : IRI) : Option NodeId :=
  (d.names.findIdx? (· == i)).map (⟨·⟩)

def Extends (d d' : Dataset O) : Prop :=
  d.names.toList <+: d'.names.toList ∧ Graph.Extends d.graphs.base d'.graphs.base ∧
    (∀ a, Graph.Extends (d.graphs.aspects a) (d'.graphs.aspects a)) ∧
    d.events <+: d'.events ∧ d.statuses <+: d'.statuses

theorem append_extends (d : Dataset O) (r : Records O) : d.Extends (d.append r) := by
  refine ⟨?_, Graph.add_extends _ _ _, fun a => Graph.add_extends _ _ _, ?_, ?_⟩
  · exact Interner.foldl_prefix r.iris (Interner.ofNames d.names)
  · simp [append]
  · simp [append]

end Dataset

def Records.build {O : Ontology} (r : Records O) : Dataset O := ({} : Dataset O).append r

namespace Dataset
variable {O : Ontology} (d : Dataset O)

def isCommitted (ev : NodeId) : Bool :=
  d.statuses.contains (ev, .committed) && !d.statuses.contains (ev, .aborted)

def live (e : NodeId) : Bool :=
  let beginners := d.events.filter (fun ev => ev.begins.contains e)
  (beginners.isEmpty || beginners.any (fun ev => d.isCommitted ev.id)) &&
    !(d.events.any (fun ev => ev.ends.contains e && d.isCommitted ev.id))

def fillOf? (v : NodeId) : Option (Value NodeId) :=
  let fills := ((d.events.filter (fun ev => d.isCommitted ev.id)).flatMap
      (fun ev => (ev.fills.filter (·.1 == v)).map (fun f => (ev.id, f.2)))).eraseDups
  match fills with
  | [(_, x)] => some x
  | _ => none

end Dataset

def Graph.isA {S : Schema} (live : NodeId → Bool) (g : Graph S) (n : NodeId) (c : S.Class) :
    Bool :=
  live n && (g.typesOf n).any (S.isSubclass · c)

def Graph.fits {S : Schema} (live : NodeId → Bool) (g : Graph S) (r : Range S.Class)
    (x : Value NodeId) : Bool :=
  (r.decode x).isSome && match r, x with
    | .entity c, .node n => g.isA live n c
    | _, _ => true

def Graph.admits {S : Schema} (live : NodeId → Bool) (g : Graph S) (v : NodeId)
    (x : Value NodeId) : Bool :=
  (g.accepts.filter (·.1 == v)).all (fun (_, c) => match x with
      | .node n => g.isA live n c
      | .lit _ => false) &&
    g.facts.all fun f => match f.slot with
      | .void w => w != v || g.fits live (S.range f.prop) x
      | _ => true

def Graph.resolveSlot {S : Schema} (fill : NodeId → Option (Value NodeId)) (p : S.Property) :
    Slot NodeId ((S.range p).El NodeId) → Slot NodeId ((S.range p).El NodeId)
  | .void v =>
    match fill v with
    | some x =>
      match (S.range p).decode x with
      | some y => .filled y
      | none => .void v
    | none => .void v
  | s => s

def Graph.resolve {S : Schema} (live : NodeId → Bool) (fill : NodeId → Option (Value NodeId))
    (g : Graph S) : Graph S :=
  { types := g.types.filter (live ·.1)
    facts := (g.facts.filter (live ·.subject)).map
      (fun f => { f with slot := Graph.resolveSlot fill f.prop f.slot })
    misfits := g.misfits.filter (live ·.subject)
    accepts := g.accepts }

namespace Dataset
variable {O : Ontology} (d : Dataset O)

def admits (v : NodeId) (x : Value NodeId) : Bool :=
  x.refs.all d.live && O.contexts.all fun c => (d.graphs.get c).admits d.live v x

def acceptedFill (v : NodeId) : Option (Value NodeId) :=
  (d.fillOf? v).filter (d.admits v)

def view : Graphs O :=
  { base := d.graphs.base.resolve d.live d.acceptedFill
    aspects := fun a => (d.graphs.aspects a).resolve d.live d.acceptedFill }

end Dataset

abbrev Args := List (String × Value IRI)

def Args.value (args : Args) (name : String) : Except String (Value IRI) :=
  match args.lookup name with
  | some v => .ok v
  | none => .error s!"missing argument {name}"

def Args.iri (args : Args) (name : String) : Except String IRI := do
  match ← args.value name with
  | .node i => pure i
  | .lit _ => throw s!"argument {name} is not an IRI"

def Args.date (args : Args) (name : String) : Except String Date := do
  match ← args.value name with
  | .lit (.date d) => pure d
  | _ => throw s!"argument {name} is not a date"

structure Action (O : Ontology) where
  name : String
  params : List (String × Range O.base.Class) := []
  run : Dataset O → Args → Except String (Records O)

structure Query (O : Ontology) where
  name : String
  columns : List String
  rows : Dataset O → List (List (Value IRI))

structure App (O : Ontology) where
  data : Records O := {}
  actions : List (Action O) := []
  queries : List (Query O) := []

def cli (O : Ontology) (_app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | _ =>
    IO.eprintln "usage: <exe> vocab"
    return 2

end Leanonia

namespace Library
open Leanonia

def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩
def ex (s : String) : IRI := ⟨"http://example.org/library/data#" ++ s⟩

inductive Class where
  | member | item | loan | reservation
  deriving DecidableEq, Repr

inductive Property where
  | name | title | item | borrower | dueDate | reservedBy | recipient
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/library/shapes#"
  Class := Class
  Property := Property
  classes := [.member, .item, .loan, .reservation]
  properties := [.name, .title, .item, .borrower, .dueDate, .reservedBy, .recipient]
  classIri
    | .member => lib "Member"
    | .item => lib "Item"
    | .loan => lib "Loan"
    | .reservation => lib "Reservation"
  propertyIri
    | .name => lib "name"
    | .title => lib "title"
    | .item => lib "item"
    | .borrower => lib "borrower"
    | .dueDate => lib "dueDate"
    | .reservedBy => lib "reservedBy"
    | .recipient => lib "recipient"
  range
    | .name | .title => .string
    | .item => .entity .item
    | .borrower | .reservedBy | .recipient => .entity .member
    | .dueDate => .date
  slots
    | .member => [.name]
    | .item => [.title]
    | .loan => [.item, .borrower, .dueDate]
    | .reservation => [.item, .reservedBy, .recipient]
  rules := [
    { name := "loan-limit", target := .classes [.member], path := .inv .borrower,
      test := .maxCount 2, message := "a member may hold at most 2 loans" },
    { name := "item-one-loan", target := .classes [.item], path := .inv .item,
      test := .maxCountOf 1 (.isA .loan) } ]

abbrev ontology : Ontology := .single "library" schema

def records : Records ontology where
  base := [
    node (ex "alice") [.member] [has .name "Alice"],
    node (ex "bob") [.member] [has .name "Bob"],
    node (ex "book_1") [.item] [has .title "Dune"],
    node (ex "book_2") [.item] [has .title "Emma"],
    node (ex "loan_1") [.loan]
      [has .item (ex "book_1"), has .borrower (ex "alice"), has .dueDate ⟨2026, 3, 1⟩],
    node (ex "reservation_1") [.reservation]
      [has .item (ex "book_1"), has .reservedBy (ex "bob"), void .recipient (ex "next_book_1")],
    node (ex "loan_2") [.loan]
      [has .item (ex "book_1"), void .borrower (ex "next_book_1"), has .dueDate ⟨2026, 4, 1⟩],
    accepts (ex "next_book_1") [.member],
    node (ex "reservation_2") [.reservation]
      [has .item (ex "book_2"), has .reservedBy (ex "alice"), unknown .recipient] ]
  events := [
    { id := ex "ev_return_1", ends := [ex "loan_1"] },
    { id := ex "ev_reserve_1", begins := [ex "reservation_1"] },
    { id := ex "ev_handover_2", fills := [(ex "next_book_1", .node (ex "bob"))],
      begins := [ex "loan_2"] },
    { id := ex "ev_reserve_2", begins := [ex "reservation_2"] } ]
  statuses := [(ex "ev_return_1", .committed), (ex "ev_reserve_1", .committed),
    (ex "ev_handover_2", .committed), (ex "ev_reserve_2", .aborted)]

def checkout : Action ontology where
  name := "checkout"
  params := [("event", .anyEntity), ("loan", .anyEntity), ("member", .entity .member),
    ("item", .entity .item), ("due", .date)]
  run := fun _ args => do
    let ev ← args.iri "event"
    let loan ← args.iri "loan"
    let member ← args.iri "member"
    let item ← args.iri "item"
    let due ← args.date "due"
    pure { base := [node loan [.loan] [has .item item, has .borrower member, has .dueDate due]]
           events := [{ id := ev, begins := [loan] }] }

def handOver : Action ontology where
  name := "handOver"
  params := [("event", .anyEntity), ("loan", .anyEntity), ("reservation", .entity .reservation),
    ("member", .entity .member), ("due", .date)]
  run := fun d args => do
    let ev ← args.iri "event"
    let loan ← args.iri "loan"
    let res ← args.iri "reservation"
    let member ← args.iri "member"
    let due ← args.date "due"
    let some resId := d.find? res | throw s!"unknown reservation {res}"
    let g := d.view.base
    let some item := (g.values resId .item).findSome? (fun | .filled i => some i | _ => none)
      | throw "reservation has no item"
    let some v := (g.values resId .recipient).findSome? (fun | .void v => some v | _ => none)
      | throw "reservation has no open recipient"
    pure { base := [node loan [.loan]
             [has .item (d.iri item), void .borrower (d.iri v), has .dueDate due]]
           events := [{ id := ev, fills := [(d.iri v, .node member)], begins := [loan] }] }

def app : App ontology := { data := records, actions := [checkout, handOver] }

def d : Dataset ontology := records.build

#guard ontology.problems == []
#guard (schema.derivedRules.map Rule.name).take 4 ==
  ["slot(name)", "consistent(name)", "range(name)", "slot(title)"]

#guard match d.find? (ex "loan_2"), d.find? (ex "reservation_1"), d.find? (ex "bob") with
  | some l, some r, some b =>
    d.view.base.values l .borrower == [.filled b] && d.view.base.values r .recipient == [.filled b]
  | _, _, _ => false

#guard match d.find? (ex "loan_1"), d.find? (ex "reservation_2") with
  | some l, some r => d.view.base.typesOf l == [] && d.view.base.typesOf r == [] &&
      d.graphs.base.typesOf l == [.loan]
  | _, _ => false

#guard d.find? (ex "alice") == some ⟨0⟩

end Library

namespace Plant
open Leanonia

def plant (s : String) : IRI := ⟨"http://example.org/plant#" ++ s⟩
def unit (s : String) : IRI := ⟨"http://qudt.org/vocab/unit/" ++ s⟩
def degC : IRI := unit "DEG_C"
def ex (s : String) : IRI := ⟨"http://example.org/plant/data#" ++ s⟩

namespace Base
inductive Class where
  | equipment | anomaly
  deriving DecidableEq, Repr
inductive Property where
  | label | onEquipment | temperature | vibration
  deriving DecidableEq, Repr
abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/plant/shapes/default#"
  Class := Class
  Property := Property
  classes := [.equipment, .anomaly]
  properties := [.label, .onEquipment, .temperature, .vibration]
  classIri
    | .equipment => plant "Equipment"
    | .anomaly => plant "Anomaly"
  propertyIri
    | .label => plant "label"
    | .onEquipment => plant "onEquipment"
    | .temperature => plant "temperature"
    | .vibration => plant "vibration"
  range
    | .label => .string
    | .onEquipment => .entity .equipment
    | .temperature => .quantity [degC]
    | .vibration => .quantity [unit "MilliM-PER-SEC"]
  slots
    | .equipment => [.label]
    | .anomaly => [.onEquipment, .temperature, .vibration]
  rules := [
    { name := "vibration-nonnegative", target := .classes [.anomaly], path := .prop .vibration,
      test := .each (.atLeast (.decimal 0)) } ]
end Base

namespace Maintenance
def mnt (s : String) : IRI := ⟨"http://example.org/plant/maintenance#" ++ s⟩
inductive Class where
  | failure
  deriving DecidableEq, Repr
inductive Property where
  | failureMode
  deriving DecidableEq, Repr
abbrev schema : Schema where
  name := "maintenance"
  shapeNamespace := "http://example.org/plant/shapes/maintenance#"
  Class := Class
  Property := Property
  classes := [.failure]
  properties := [.failureMode]
  classIri | .failure => mnt "Failure"
  propertyIri | .failureMode => mnt "failureMode"
  range | .failureMode => .string
  slots | .failure => [.failureMode]
end Maintenance

namespace Quality
def qlt (s : String) : IRI := ⟨"http://example.org/plant/quality#" ++ s⟩
inductive Class where
  | defectCause
  deriving DecidableEq, Repr
inductive Property where
  | defectType | affectedUnits
  deriving DecidableEq, Repr
abbrev schema : Schema where
  name := "quality"
  shapeNamespace := "http://example.org/plant/shapes/quality#"
  Class := Class
  Property := Property
  classes := [.defectCause]
  properties := [.defectType, .affectedUnits]
  classIri | .defectCause => qlt "DefectCause"
  propertyIri
    | .defectType => qlt "defectType"
    | .affectedUnits => qlt "affectedUnits"
  range
    | .defectType => .string
    | .affectedUnits => .integer
  slots | .defectCause => [.defectType]
  rules := [
    { name := "affected-units-nonnegative", target := .classes [.defectCause],
      path := .prop .affectedUnits, test := .each (.atLeast (.integer 0)) } ]
end Quality

namespace Safety
def sft (s : String) : IRI := ⟨"http://example.org/plant/safety#" ++ s⟩
inductive Class where
  | hazard
  deriving DecidableEq, Repr
inductive Property where
  | severity
  deriving DecidableEq, Repr
abbrev schema : Schema where
  name := "safety"
  shapeNamespace := "http://example.org/plant/shapes/safety#"
  Class := Class
  Property := Property
  classes := [.hazard]
  properties := [.severity]
  classIri | .hazard => sft "Hazard"
  propertyIri | .severity => sft "severity"
  range | .severity => .string
  slots | .hazard => [.severity]
  rules := [
    { name := "severity-scale", target := .classes [.hazard], path := .prop .severity,
      test := .each (.oneOf [.lit (.string "low"), .lit (.string "medium"), .lit (.string "high")]) } ]
end Safety

inductive Aspect where
  | maintenance | quality | safety
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "plant"
  base := Base.schema
  Aspect := Aspect
  aspects := [.maintenance, .quality, .safety]
  schema
    | .maintenance => Maintenance.schema
    | .quality => Quality.schema
    | .safety => Safety.schema
  graphIri
    | .maintenance => ⟨"http://example.org/plant/graph/maintenance"⟩
    | .quality => ⟨"http://example.org/plant/graph/quality"⟩
    | .safety => ⟨"http://example.org/plant/graph/safety"⟩
  bindings := [
    { left := .maintenance, leftClass := .failure, right := .quality, rightClass := .defectCause },
    { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard,
      when := .some (.prop .temperature) (.atLeast (.quantity ⟨80.0, degC⟩)) } ]
  prefixes := [("plant", "http://example.org/plant#"), ("ex", "http://example.org/plant/data#")]

def records : Records ontology where
  base := [
    node (ex "press_1") [.equipment] [has .label "Press 1"],
    node (ex "anomaly_85") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨85.0, degC⟩, unknown .vibration],
    node (ex "anomaly_80") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨80.0, degC⟩, absent .vibration],
    node (ex "anomaly_79") [.anomaly]
      [has .onEquipment (ex "press_1"), has .temperature ⟨79.9, degC⟩,
       has .vibration ⟨4.2, unit "MilliM-PER-SEC"⟩] ]
  aspects
    | .maintenance => [node (ex "anomaly_85") [.failure] [has .failureMode "overheating"]]
    | .quality => [node (ex "anomaly_85") [.defectCause] [has .defectType "warping", has .affectedUnits 12]]
    | .safety => [
        node (ex "anomaly_85") [.hazard] [has .severity "high"],
        node (ex "anomaly_80") [.hazard] [has .severity "medium"],
        node (ex "anomaly_79") [.hazard] [has .severity "low"] ]

#guard ontology.problems == []
#guard (ontology.bindings.map Binding.name) ==
  ["binding(Failure ~ DefectCause)", "binding(DefectCause ~ Hazard)"]
#guard ontology.vocabulary.length == 13
#guard ontology.contexts.map ontology.contextName == ["default", "maintenance", "quality", "safety"]
#guard (records.build.view.get (.aspect .quality)).types.length == 1

end Plant

namespace Caffeine
open Leanonia

def obo (s : String) : IRI := ⟨"http://purl.obolibrary.org/obo/" ++ s⟩
def cfo (s : String) : IRI := ⟨"https://example.org/caffeine-ontology#" ++ s⟩
def afr (s : String) : IRI := ⟨"http://purl.allotrope.org/ontologies/result#" ++ s⟩
def rdfs (s : String) : IRI := ⟨"http://www.w3.org/2000/01/rdf-schema#" ++ s⟩
def ex (s : String) : IRI := ⟨"https://example.org/caffeine-kg/" ++ s⟩

def mgPerL : IRI := obo "UO_0000273"
def percent : IRI := obo "UO_0000187"
def gram : IRI := obo "UO_0000021"
def milliliter : IRI := obo "UO_0000098"
def mgPerG : IRI := cfo "milligram_per_gram"

inductive Class where
  | analyteAssay | analyticalChromatography | hplcRun | repeatabilityRun | caffeineAssay
  | datum | concentration | massFraction | detectionLimit | quantificationLimit
  | precision | accuracy | relativeStandardDeviation
  | caffeine | analyteRole | sample | coffee | decafCoffee | methodParameter
  | performanceEvaluation | column | protocol | extraction | filtration
  | dilution | dataTransformation | magnesiumOxide | water
  deriving DecidableEq, Repr

inductive Property where
  | label | hasInput | hasOutput | realizes | inheresIn | partOf | hasPart | derivesFrom
  | isAbout | measurementValue | numericValue | usesColumn | followsProtocol
  | hasParameter | purpose | analyte
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "https://example.org/caffeine-ontology/shapes#"
  Class := Class
  Property := Property
  classes := [
    .analyteAssay, .analyticalChromatography, .hplcRun, .repeatabilityRun, .caffeineAssay,
    .datum, .concentration, .massFraction, .detectionLimit, .quantificationLimit,
    .precision, .accuracy, .relativeStandardDeviation,
    .caffeine, .analyteRole, .sample, .coffee, .decafCoffee, .methodParameter,
    .performanceEvaluation, .column, .protocol, .extraction, .filtration,
    .dilution, .dataTransformation, .magnesiumOxide, .water]
  properties := [.label, .hasInput, .hasOutput, .realizes, .inheresIn, .partOf, .hasPart,
    .derivesFrom, .isAbout, .measurementValue, .numericValue, .usesColumn, .followsProtocol,
    .hasParameter, .purpose, .analyte]
  classIri
    | .analyteAssay => obo "OBI_0000443"
    | .analyticalChromatography => obo "OBI_0001630"
    | .hplcRun => obo "OBI_0002116"
    | .repeatabilityRun => cfo "RepeatabilityRun"
    | .caffeineAssay => cfo "CaffeineAssay"
    | .datum => obo "IAO_0000032"
    | .concentration => cfo "CaffeineConcentration"
    | .massFraction => cfo "CaffeineMassFraction"
    | .detectionLimit => cfo "DetectionLimit"
    | .quantificationLimit => cfo "QuantificationLimit"
    | .precision => cfo "ConcentrationPrecision"
    | .accuracy => cfo "ConcentrationAccuracy"
    | .relativeStandardDeviation => afr "AFR_0002443"
    | .caffeine => obo "CHEBI_27732"
    | .analyteRole => obo "OBI_0000275"
    | .sample => obo "OBI_0000747"
    | .coffee => obo "FOODON_03543416"
    | .decafCoffee => obo "FOODON_03543417"
    | .methodParameter => cfo "MethodParameter"
    | .performanceEvaluation => cfo "MethodPerformanceEvaluation"
    | .column => obo "OBI_0000603"
    | .protocol => obo "OBI_0000272"
    | .extraction => obo "OBI_0302884"
    | .filtration => obo "OBI_0302885"
    | .dilution => cfo "Dilution"
    | .dataTransformation => obo "OBI_0200000"
    | .magnesiumOxide => obo "CHEBI_31794"
    | .water => obo "CHEBI_15377"
  propertyIri
    | .label => rdfs "label"
    | .hasInput => obo "OBI_0000293"
    | .hasOutput => obo "OBI_0000299"
    | .realizes => obo "BFO_0000055"
    | .inheresIn => obo "RO_0000052"
    | .partOf => obo "BFO_0000050"
    | .hasPart => obo "BFO_0000051"
    | .derivesFrom => obo "RO_0001000"
    | .isAbout => obo "IAO_0000136"
    | .measurementValue => obo "IAO_0000004"
    | .numericValue => obo "OBI_0001937"
    | .usesColumn => cfo "usesColumn"
    | .followsProtocol => cfo "followsProtocol"
    | .hasParameter => cfo "hasParameter"
    | .purpose => cfo "purpose"
    | .analyte => cfo "analyte"
  parents
    | .analyticalChromatography => [.analyteAssay]
    | .hplcRun => [.analyticalChromatography]
    | .repeatabilityRun => [.hplcRun]
    | .concentration | .massFraction | .detectionLimit | .quantificationLimit
    | .accuracy => [.datum]
    | .precision => [.datum, .relativeStandardDeviation]
    | _ => []
  range
    | .label => .text
    | .purpose | .analyte => .string
    | .realizes => .entity .analyteRole
    | .measurementValue => .quantity [mgPerL, obo "UO_0000031", percent, obo "UO_0000186",
        obo "UO_0000101", obo "UO_0000027", obo "UO_0000018", obo "UO_0000106", mgPerG,
        cfo "milliliter_per_minute"]
    | .numericValue => .quantity [gram, milliliter]
    | .usesColumn => .entity .column
    | .followsProtocol => .entity .protocol
    | .hasParameter => .entity .methodParameter
    | _ => .anyEntity
  rules := [
    { name := "datum-value-required", target := .classes [.datum],
      path := .prop .measurementValue, test := .minCount 1 },
    { name := "datum-single-value", target := .classes [.datum], path := .prop .measurementValue,
      test := .maxCount 1 },
    { name := "datum-about-required", target := .classes [.datum], path := .prop .isAbout,
      test := .minCount 1 },
    { name := "concentration-nonnegative", target := .classes [.concentration],
      path := .prop .measurementValue, test := .each (.atLeast (.decimal 0)) },
    { name := "concentration-unit", target := .classes [.concentration],
      path := .prop .measurementValue, test := .each (.unitIn [mgPerL]) },
    { name := "concentration-provenance", target := .classes [.concentration],
      path := .seq (.inv .hasOutput) (.prop .hasInput), test := .minCount 1 },
    { name := "fraction-nonnegative", target := .classes [.massFraction],
      path := .prop .measurementValue, test := .each (.atLeast (.decimal 0)) },
    { name := "fraction-unit", target := .classes [.massFraction],
      path := .prop .measurementValue, test := .each (.unitIn [mgPerG]) },
    { name := "fraction-about-coffee", target := .classes [.massFraction], path := .prop .isAbout,
      test := .minCountOf 1 (.or (.isA .coffee) (.isA .decafCoffee)) },
    { name := "decaf-limit", target := .classes [.massFraction], path := .prop .measurementValue,
      test := .each (.lessThan (.quantity ⟨1, mgPerG⟩)),
      when := .some (.prop .isAbout) (.isA .decafCoffee) },
    { name := "parameter-value-required", target := .classes [.methodParameter],
      path := .prop .numericValue, test := .minCount 1 },
    { name := "parameter-single-value", target := .classes [.methodParameter],
      path := .prop .numericValue, test := .maxCount 1 } ]
  defs := [
    { cls := .caffeineAssay,
      expr := .and (.and (.cls .analyteAssay) (.some (.prop .hasInput) (.cls .caffeine)))
        (.some (.prop .realizes) (.and (.cls .analyteRole) (.some (.prop .inheresIn) (.cls .caffeine)))) } ]

abbrev ontology : Ontology := .single "caffeine" schema

def records : Records ontology where
  base := [
    node (ex "brew_1_conc") [.concentration]
      [has .label "카페인 농도", has .measurementValue ⟨2.31, mgPerL⟩, has .isAbout (ex "brew_1")],
    node (ex "brew_1") [.sample] [has .label ⟨"brew 1", some "en"⟩],
    node (ex "weigh_1") [.methodParameter] [has .numericValue ⟨0.5012, gram⟩] ]

#guard ontology.problems == []
#guard ontology.vocabulary.length == 44
#guard schema.supers .repeatabilityRun ==
  [.repeatabilityRun, .hplcRun, .analyticalChromatography, .analyteAssay]
#guard match records.build.find? (ex "brew_1") with
  | some b => records.build.view.base.cells b .label == [.filled (.lit (.langString "brew 1" "en"))]
  | none => false
#guard (schema.derivedRules.map Rule.name).take 3 == ["consistent(label)", "range(label)", "consistent(OBI_0000293)"]

end Caffeine

namespace Library
open Leanonia

def rawRecords : Records ontology where
  base := [node (ex "x") [.member] [.raw .name (.filled (.lit (.integer 3))),
    .raw .title (.filled (.lit (.string "ok")))]]

#guard rawRecords.build.graphs.base.misfits.length == 1
#guard rawRecords.build.graphs.base.facts.length == 1
#guard rawRecords.build.view.base.cells ⟨0⟩ .name == [.filled (.lit (.integer 3))]
#guard rawRecords.build.view.base.values ⟨0⟩ .title == [.filled "ok"]

#guard match (d.append records).find? (ex "loan_2"), (d.append records).find? (ex "bob") with
  | some l, some b => (d.append records).view.base.cells l .borrower == [.filled (.node b)]
  | _, _ => false

def lateRecords : Records ontology where
  base := [
    node (ex "carol") [.member] [has .name "Carol"],
    node (ex "loan_9") [.loan] [void .borrower (ex "v9")],
    accepts (ex "v9") [.member] ]
  events := [
    { id := ex "ev_join_carol", begins := [ex "carol"] },
    { id := ex "ev_fill_9", fills := [(ex "v9", .node (ex "carol"))] } ]
  statuses := [(ex "ev_join_carol", .aborted), (ex "ev_fill_9", .committed)]

#guard match lateRecords.build.find? (ex "loan_9"), lateRecords.build.find? (ex "v9") with
  | some l, some v => lateRecords.build.view.base.cells l .borrower == [.void v]
  | _, _ => false

def narrowRecords : Records ontology where
  base := [
    node (ex "bob") [.member] [has .name "Bob"],
    node (ex "loan_8") [.loan] [void .borrower (ex "v8")],
    accepts (ex "v8") [.member], accepts (ex "v8") [.item] ]
  events := [{ id := ex "ev_fill_8", fills := [(ex "v8", .node (ex "bob"))] }]
  statuses := [(ex "ev_fill_8", .committed)]

#guard match narrowRecords.build.find? (ex "loan_8"), narrowRecords.build.find? (ex "v8") with
  | some l, some v => narrowRecords.build.view.base.cells l .borrower == [.void v]
  | _, _ => false

#guard (d.append rawRecords).find? (ex "alice") == d.find? (ex "alice")
#guard (d.append rawRecords).names.size == d.names.size + 1

end Library

#print axioms Leanonia.Dataset.append_extends
