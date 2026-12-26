import Leanonia.Value

namespace Leanonia

inductive Path (P : Type) where
  | prop (p : P)
  | inv (p : P)
  | seq (first rest : Path P)
  | alternative (left right : Path P)
  | plus (step : Path P)
  | zeroOrMore (step : Path P)
  deriving Repr

def Path.nullable {P : Type} : Path P → Bool
  | .prop _ | .inv _ => false
  | .seq a b => a.nullable && b.nullable
  | .alternative a b => a.nullable || b.nullable
  | .plus a => a.nullable
  | .zeroOrMore _ => true

def Path.reverse {P : Type} : Path P → Path P
  | .prop p => .inv p
  | .inv p => .prop p
  | .seq a b => .seq b.reverse a.reverse
  | .alternative a b => .alternative a.reverse b.reverse
  | .plus a => .plus a.reverse
  | .zeroOrMore a => .zeroOrMore a.reverse

def Path.showWith {P : Type} (name : P → String) : Path P → String
  | .prop p => name p
  | .inv p => "^" ++ name p
  | .seq a b => Path.showWith name a ++ "/" ++ Path.showWith name b
  | .alternative a b => "(" ++ Path.showWith name a ++ "|" ++ Path.showWith name b ++ ")"
  | .plus (.alternative a b) => "(" ++ Path.showWith name a ++ "|" ++ Path.showWith name b ++ ")+"
  | .plus a => "(" ++ Path.showWith name a ++ ")+"
  | .zeroOrMore (.alternative a b) =>
    "(" ++ Path.showWith name a ++ "|" ++ Path.showWith name b ++ ")*"
  | .zeroOrMore a => "(" ++ Path.showWith name a ++ ")*"

def Path.map {P Q : Type} (h : P → Q) : Path P → Path Q
  | .prop p => .prop (h p)
  | .inv p => .inv (h p)
  | .seq a b => .seq (a.map h) (b.map h)
  | .alternative a b => .alternative (a.map h) (b.map h)
  | .plus a => .plus (a.map h)
  | .zeroOrMore a => .zeroOrMore (a.map h)

mutual

inductive ValueTest (C P : Type) where
  | isA (c : C)
  | fits (r : Range C)
  | unitIn (units : List IRI)
  | atLeast (k : Literal)
  | atMost (k : Literal)
  | greaterThan (k : Literal)
  | lessThan (k : Literal)
  | oneOf (values : List (Value IRI))
  | minLength (n : Nat)
  | maxLength (n : Nat)
  | pattern (allowed : List (Char × Char)) (min : Nat) (max : Option Nat)
  | not (t : ValueTest C P)
  | and (a b : ValueTest C P)
  | or (a b : ValueTest C P)
  | property (path : Path P) (test : Test C P)

-- ANCHOR: rule
inductive Test (C P : Type) where
  | minCount (n : Nat)
  | maxCount (n : Nat)
  | each (t : ValueTest C P)
  | minCountOf (n : Nat) (t : ValueTest C P)
  | maxCountOf (n : Nat) (t : ValueTest C P)
  | stated
  | consistent
  | equals (p : P)
  | disjoint (p : P)
  | lessThan (p : P)
  | lessThanOrEquals (p : P)
  | not (t : Test C P)

end

inductive Target (C P : Type) where
  | classes (cs : List C)
  | subjectsOf (p : P)
  | objectsOf (p : P)

inductive Condition (C P : Type) where
  | always
  | is (c : C)
  | some (path : Path P) (t : ValueTest C P)
  | not (c : Condition C P)
  | and (a b : Condition C P)
  | or (a b : Condition C P)

structure Rule (C P : Type) where
  name : String
  target : Target C P
  path : Path P
  test : Test C P
  when : Condition C P := .always
  message : String := ""
-- ANCHOR_END: rule

-- ANCHOR: value-node
def ValueTest.node {C P : Type} : List (Path P × Test C P) → ValueTest C P
  | [] => .not (.oneOf [])
  | [(path, test)] => .property path test
  | (path, test) :: rest => .and (.property path test) (ValueTest.node rest)
-- ANCHOR_END: value-node

inductive ClassExpr (C P : Type) where
  | cls (c : C)
  | and (a b : ClassExpr C P)
  | some (path : Path P) (e : ClassExpr C P)

structure Definition (C P : Type) where
  cls : C
  expr : ClassExpr C P

mutual

def ValueTest.map {C D P Q : Type} (f : C → D) (h : P → Q) : ValueTest C P → ValueTest D Q
  | .isA c => .isA (f c)
  | .fits r => .fits (r.map f)
  | .unitIn units => .unitIn units
  | .atLeast k => .atLeast k
  | .atMost k => .atMost k
  | .greaterThan k => .greaterThan k
  | .lessThan k => .lessThan k
  | .oneOf values => .oneOf values
  | .minLength n => .minLength n
  | .maxLength n => .maxLength n
  | .pattern allowed min max => .pattern allowed min max
  | .not t => .not (t.map f h)
  | .and a b => .and (a.map f h) (b.map f h)
  | .or a b => .or (a.map f h) (b.map f h)
  | .property path t => .property (path.map h) (t.map f h)

def Test.map {C D P Q : Type} (f : C → D) (h : P → Q) : Test C P → Test D Q
  | .minCount n => .minCount n
  | .maxCount n => .maxCount n
  | .each t => .each (t.map f h)
  | .minCountOf n t => .minCountOf n (t.map f h)
  | .maxCountOf n t => .maxCountOf n (t.map f h)
  | .stated => .stated
  | .consistent => .consistent
  | .equals p => .equals (h p)
  | .disjoint p => .disjoint (h p)
  | .lessThan p => .lessThan (h p)
  | .lessThanOrEquals p => .lessThanOrEquals (h p)
  | .not t => .not (t.map f h)

end

def Target.map {C D P Q : Type} (f : C → D) (h : P → Q) : Target C P → Target D Q
  | .classes cs => .classes (cs.map f)
  | .subjectsOf p => .subjectsOf (h p)
  | .objectsOf p => .objectsOf (h p)

def Condition.map {C D P Q : Type} (f : C → D) (h : P → Q) : Condition C P → Condition D Q
  | .always => .always
  | .is c => .is (f c)
  | .some path t => .some (path.map h) (t.map f h)
  | .not c => .not (c.map f h)
  | .and a b => .and (a.map f h) (b.map f h)
  | .or a b => .or (a.map f h) (b.map f h)

def Rule.map {C D P Q : Type} (f : C → D) (h : P → Q) (r : Rule C P) : Rule D Q :=
  { name := r.name, target := r.target.map f h, path := r.path.map h, test := r.test.map f h,
    when := r.when.map f h, message := r.message }

def ClassExpr.map {C D P Q : Type} (f : C → D) (h : P → Q) : ClassExpr C P → ClassExpr D Q
  | .cls c => .cls (f c)
  | .and a b => .and (a.map f h) (b.map f h)
  | .some path e => .some (path.map h) (e.map f h)

def Definition.map {C D P Q : Type} (f : C → D) (h : P → Q) (d : Definition C P) :
    Definition D Q :=
  { cls := f d.cls, expr := d.expr.map f h }

end Leanonia
