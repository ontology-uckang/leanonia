import Std.Data.HashMap
import Leanonia.Records

namespace Leanonia

structure Fact (S : Schema) where
  subject : NodeId
  prop : S.Property
  slot : Slot NodeId ((S.range prop).El NodeId)

structure Misfit (S : Schema) where
  subject : NodeId
  prop : S.Property
  value : Value NodeId

-- ANCHOR: dataset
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
-- ANCHOR_END: dataset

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
  let { names, index } := st
  if index.contains i then st
  else
    let next : NodeId := ⟨names.size⟩
    { names := names.push i, index := index.insert i next }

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

-- ANCHOR: append
def append (d : Dataset O) (r : Records O) : Dataset O :=
  let st := r.iris.foldl Interner.add (Interner.ofNames d.names)
  { names := st.names
    graphs := { base := d.graphs.base.add st.id r.base
                aspects := fun a => (d.graphs.aspects a).add st.id (r.aspects a) }
    events := d.events ++ r.events.map (Event.map st.id)
    statuses := d.statuses ++ r.statuses.map (fun (e, s) => (st.id e, s)) }
-- ANCHOR_END: append

def iri (d : Dataset O) (n : NodeId) : IRI := d.names.getD n.idx default

def find? (d : Dataset O) (i : IRI) : Option NodeId :=
  (d.names.findIdx? (· == i)).map (⟨·⟩)

-- ANCHOR: append-extends
def Extends (d d' : Dataset O) : Prop :=
  d.names.toList <+: d'.names.toList ∧ Graph.Extends d.graphs.base d'.graphs.base ∧
    (∀ a, Graph.Extends (d.graphs.aspects a) (d'.graphs.aspects a)) ∧
    d.events <+: d'.events ∧ d.statuses <+: d'.statuses

theorem append_extends (d : Dataset O) (r : Records O) : d.Extends (d.append r) := by
  refine ⟨?_, Graph.add_extends _ _ _, fun a => Graph.add_extends _ _ _, ?_, ?_⟩
  · exact Interner.foldl_prefix r.iris (Interner.ofNames d.names)
  · simp [append]
  · simp [append]
-- ANCHOR_END: append-extends

end Dataset

def Records.build {O : Ontology} (r : Records O) : Dataset O := ({} : Dataset O).append r

end Leanonia
