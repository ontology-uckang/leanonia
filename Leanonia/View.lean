import Leanonia.Dataset

namespace Leanonia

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
  Range.fits (g.isA live) r x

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

end Leanonia
