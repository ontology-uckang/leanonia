import Leanonia.Value

namespace Leanonia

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

-- ANCHOR: rule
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
-- ANCHOR_END: rule

inductive ClassExpr (C P : Type) where
  | cls (c : C)
  | and (a b : ClassExpr C P)
  | some (path : Path P) (e : ClassExpr C P)

structure Definition (C P : Type) where
  cls : C
  expr : ClassExpr C P

end Leanonia
