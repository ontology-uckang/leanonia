import Leanonia.Check

namespace Leanonia

def Path.reverse {P : Type} : Path P → Path P
  | .prop p => .inv p
  | .inv p => .prop p
  | .seq a b => .seq b.reverse a.reverse
  | .plus a => .plus a.reverse

def ClassExpr.paths {C P : Type} : ClassExpr C P → List (Path P)
  | .cls _ => []
  | .and a b => a.paths ++ b.paths
  | .some path e => path :: e.paths.map (.seq path ·)

structure Classification (S : Schema) where
  index : Check.Index S
  entities : Std.HashSet NodeId
  inferred : Std.HashMap NodeId (List S.Class) := {}

namespace Classification
variable {S : Schema} (r : Classification S)

def inferredAs (n : NodeId) (c : S.Class) : Bool := (r.inferred.getD n []).contains c

def has (n : NodeId) (c : S.Class) : Bool := r.index.hasType n c || r.inferredAs n c

def holds : ClassExpr S.Class S.Property → Value NodeId → Bool
  | .cls c, .node n => r.has n c
  | .cls _, .lit _ => false
  | .and a b, v => holds a v && holds b v
  | .some path e, v => (r.index.follow path v).any fun
    | .filled x => holds e x
    | _ => false

def fresh (n : NodeId) : List S.Class :=
  (S.defs.flatMap fun d =>
    let missing := (S.supers d.cls).filter (!r.has n ·)
    if !missing.isEmpty && r.holds d.expr (.node n) then missing else []).eraseDups

def gains (frontier : List NodeId) : List (NodeId × List S.Class) :=
  frontier.filterMap fun n =>
    let cs := r.fresh n
    if cs.isEmpty then none else some (n, cs)

def readers (n : NodeId) : List NodeId :=
  n :: S.defs.flatMap fun d => d.expr.paths.flatMap fun path =>
    (r.index.follow path.reverse (.node n)).filterMap fun
      | .filled (.node m) => if r.entities.contains m then some m else none
      | _ => none

def extend (adds : List (NodeId × List S.Class)) : Classification S :=
  { r with inferred := adds.foldl (fun m (n, cs) => m.insert n (m.getD n [] ++ cs)) r.inferred }

def saturate : Nat → Bool → List NodeId → Classification S → Classification S
  | 0, _, _, r => r
  | fuel + 1, full, frontier, r =>
    let adds := r.gains frontier
    if adds.isEmpty then
      if full then r else saturate fuel true r.index.subjects r
    else saturate fuel false (Util.dedup (adds.flatMap (r.readers ·.1))) (r.extend adds)

def instances (k : S.Class) : List NodeId := r.index.subjects.filter (r.has · k)

def justifying (n : NodeId) (k : S.Class) : List Nat :=
  (S.defs.zipIdx.filter fun (d, _) => S.isSubclass d.cls k && r.holds d.expr (.node n)).map (·.2)

end Classification

def Graph.classify {S : Schema} (g : Graph S) : Classification S :=
  let index := Check.Index.build g
  Classification.saturate (2 * (index.subjects.length * S.classes.length) + 1) true
    index.subjects { index, entities := Std.HashSet.ofList index.subjects }

def Schema.defined (S : Schema) : List S.Class :=
  S.classes.filter fun k => S.defs.any (·.cls == k)

def Schema.definitionLabel (S : Schema) (i : Nat) : String :=
  match S.defs[i]? with
  | some d =>
    let name := S.className d.cls
    if (S.defs.filter (·.cls == d.cls)).length ≤ 1 then s!"definition({name})"
    else s!"definition({name}, {((S.defs.take i).filter (·.cls == d.cls)).length + 1})"
  | none => ""

structure Membership (O : Ontology) where
  context : Context O.Aspect
  entity : NodeId
  cls : (O.schemaOf context).Class
  recorded : Bool
  definitions : List Nat

structure Classify.Result (O : Ontology) where
  memberships : List (Membership O)
  entities : Nat

def classify {O : Ontology} (d : Dataset O) : Classify.Result O :=
  let view := d.view
  let parts := O.contexts.map fun c =>
    let r := (view.get c).classify
    ((O.schemaOf c).defined.flatMap fun k => (r.instances k).map fun n =>
        ({ context := c, entity := n, cls := k, recorded := r.index.hasType n k
           definitions := r.justifying n k } : Membership O),
      r.index.subjects)
  { memberships := parts.flatMap (·.1)
    entities := (Std.HashSet.ofList (parts.flatMap (·.2))).size }

end Leanonia
