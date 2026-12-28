import Logic.Reasoning.Higher.Syntax
import Logic.Reasoning.Derivation

/-! Natural deduction with reusable assumptions. Fresh choices bind
a single new variable. A finite observation list supplies the freshness
hypotheses needed by a branch, all about the same variable. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst

abbrev Context (V : List Ty) := List (Formula V)
inductive Watch (V : List Ty) where
  | term {a : Ty} (t : Tm V a)
  deriving DecidableEq

def Watch.sub (f : Subst V W) : Watch V -> Watch W
  | .term t => .term (image f t)

def Watch.fact : Watch V -> Formula (.name :: V)
  | .term t => .fresh (.var (.head Ty.name)) (image (wk .name) t)

def raise (s : Ty) (H : Context V) := H.map (Formula.up s)
def assumeFresh (L : List (Watch V)) (H : Context V) :=
  L.map Watch.fact ++ raise .name H

inductive Derives (mode : RMode) : {V : List Ty} -> Context V -> Formula V -> Prop where
  | hyp {V : List Ty} {H : Context V} (A : Formula V)
      (member : List.Mem A H) :
      Derives mode H A
  | absurd {V : List Ty} {H : Context V} (C : Formula V)
      (d0 : Derives mode H (.bot)) :
      Derives mode H C
  | pair {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode H A)
      (d1 : Derives mode H B) :
      Derives mode H (.conj A B)
  | first {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode H (.conj A B)) :
      Derives mode H A
  | second {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode H (.conj A B)) :
      Derives mode H B
  | inl {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode H A) :
      Derives mode H (.disj A B)
  | inr {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode H B) :
      Derives mode H (.disj A B)
  | casesOnSum {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V) (C : Formula V)
      (d0 : Derives mode H (.disj A B))
      (d1 : Derives mode (A :: H) C)
      (d2 : Derives mode (B :: H) C) :
      Derives mode H C
  | introImp {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode (A :: H) B) :
      Derives mode H (.imp A B)
  | applyImp {V : List Ty} {H : Context V} (A : Formula V) (B : Formula V)
      (d0 : Derives mode H (.imp A B))
      (d1 : Derives mode H A) :
      Derives mode H B
  | allI {V : List Ty} {H : Context V} (s : Ty) (D : Formula (s :: V))
      (d0 : Derives mode (raise s H) D) :
      Derives mode H (.all s D)
  | allE {V : List Ty} {H : Context V} (s : Ty) (D : Formula (s :: V)) (x : Tm V s)
      (d0 : Derives mode H (.all s D)) :
      Derives mode H (Formula.openAt x D)
  | exI {V : List Ty} {H : Context V} (s : Ty) (D : Formula (s :: V)) (x : Tm V s)
      (d0 : Derives mode H (Formula.openAt x D)) :
      Derives mode H (.ex s D)
  | exE {V : List Ty} {H : Context V} (s : Ty) (D : Formula (s :: V)) (C : Formula V)
      (d0 : Derives mode H (.ex s D))
      (d1 : Derives mode (D :: raise s H) (Formula.up s C)) :
      Derives mode H C
  | genericI {V : List Ty} {H : Context V} (L : List (Watch V)) (N : Formula (.name :: V))
      (d0 : Derives mode (assumeFresh L H) N) :
      Derives mode H (.nabla N)
  | genericE {V : List Ty} {H : Context V} (L : List (Watch V)) (N : Formula (.name :: V)) (C : Formula V)
      (d0 : Derives mode H (.nabla N))
      (d1 : Derives mode (N :: assumeFresh L H) (Formula.up .name C)) :
      Derives mode H C
  | same {V : List Ty} {H : Context V} (s : Ty) (x : Tm V s) :
      Derives mode H (.eq x x)
  | replace {V : List Ty} {H : Context V} (s : Ty) (x : Tm V s) (y : Tm V s) (D : Formula (s :: V))
      (d0 : Derives mode H (.eq x y))
      (d1 : Derives mode H (Formula.openAt x D)) :
      Derives mode H (Formula.openAt y D)
  | beta {V : List Ty} {H : Context V} (s : Ty) (a : Ty) (t : Tm (s :: V) a) (x : Tm V s) :
      Derives mode H (.eq (.app (.lam t) x) ((Action.plug x).act t))
  | eta {V : List Ty} {H : Context V} (s : Ty) (a : Ty) (f : Tm V (.arr s a)) :
      Derives mode H (.eq (.lam (.app (f.rename (Ren.weaken s)) (.var (.head s)))) f)
  | distinct {V : List Ty} {H : Context V} (n : Nat) (m : Nat)
      (ne : Not (n = m)) :
      Derives mode H (.fresh (.atom n) (.atom m))
  | clash {V : List Ty} {H : Context V} (u : Tm V .name) (v : Tm V .name)
      (d0 : Derives mode H (.fresh u v))
      (d1 : Derives mode H (.eq u v)) :
      Derives mode H (.bot)
  | principle {V : List Ty} {H : Context V} (r : Principle) :
      Derives mode H (Formula.closed r.law)
  | cut {V : List Ty} {H : Context V} (A : Formula V) (C : Formula V)
      (allowed : FullOnly mode)
      (d0 : Derives mode H A)
      (d1 : Derives mode (A :: H) C) :
      Derives mode H C

end Logic.Reasoning.Higher
