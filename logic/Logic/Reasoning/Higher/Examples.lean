import Logic.Reasoning.Higher.Mutual
import Logic.Reasoning.Higher.Soundness
import Logic.Reasoning.Higher.Cut
import Logic.Reasoning.Higher.Checker

/-! Regression theorems for the combined judgment. In this block one
member consumes a name, the other consumes a function on names.

  P(x) = (x = a0) or Q(fun _ => x)
  Q(f) = P(f a0)

The least solution requires x = a0 and f a0 = a0 respectively.
The greatest solution allows every x and f. -/

namespace Logic.Reasoning.Higher.Examples

open BinderTrial Subst

abbrev fn := Ty.arr .name .name
abbrev slots := [Ty.name, fn]
abbrev p : Var slots .name := .head Ty.name
abbrev q : Var slots fn := .tail Ty.name (.head fn)
abbrev x : Tm [.name] .name := .var (.head Ty.name)
abbrev f : Tm [fn] fn := .var (.head fn)
abbrev constant : Tm [.name] fn := .lam (.var (.tail Ty.name (.head Ty.name)))

def block : Block slots :=
  .cons (.either (.eq x (.atom 0)) (.call q constant))
    (.cons (.call p (.app f (.atom 0))) .nil)

def I : Invariants slots :=
  .cons (.eq x (.atom 0)) (.cons (.eq (.app f (.atom 0)) (.atom 0)) .nil)

abbrev truth {V : List Ty} : Formula V := .imp .bot .bot
def J : Invariants slots := .cons truth (.cons truth .nil)

private theorem trivialProof {V : List Ty} {H : Context V} : Derives .free H truth :=
  .introImp _ _ (.hyp _ (.head _))

private theorem self {V : List Ty} {H : Context V} (A : Formula V) :
    Derives .free H (.imp A A) := .introImp _ _ (.hyp _ (.head _))

/-- The P case uses the Q hypothesis and contracts an actual beta redex.
The Q case needs the P hypothesis at the argument f a0. -/
theorem steps : Derives .free (V := []) []
    (entails (equations block (family I)) (family I)) := by
  let A : Formula [.name] := .eq x (.atom 0)
  let B : Formula [.name] := .eq (.app constant (.atom 0)) (.atom 0)
  let C : Formula [fn] := .eq (.app f (.atom 0)) (.atom 0)
  change Derives .free (V := []) [] (.conj (.all .name (.imp (.disj A B) A))
    (.conj (.all fn (.imp C C)) truth))
  refine .pair _ _ (.allI _ _ (.introImp _ _ ?_)) (.pair _ _ (.allI _ _ (self C)) trivialProof)
  refine .casesOnSum A B A (.hyp _ (.head _)) (.hyp _ (.head _)) ?_
  exact .replace .name (.app constant (.atom 0)) x
    (.eq (.var (.head Ty.name)) (.atom 0))
    (.beta .name .name (.var (.tail Ty.name (.head Ty.name))) (.atom 0))
    (.hyp B (.head _))

theorem costeps : Derives .free (V := []) []
    (entails (family J) (equations block (family J))) := by
  change Derives .free (V := []) [] (.conj (.all .name
    (.imp truth (.disj (.eq x (.atom 0)) truth)))
    (.conj (.all fn (.imp truth truth)) truth))
  exact .pair _ _ (.allI _ _ (.introImp _ _ (.inr _ _ trivialProof)))
    (.pair _ _ (.allI _ _ (self _)) trivialProof)

theorem starts : Derives .free (V := []) [] (.fix .least block p (.atom 0)) :=
  .fold _ _ _ _ (.inl _ _ (.same _ _))

theorem returns : Derives .free (V := []) [] (.fix .least block q (.lam x)) := by
  apply Derives.fold
  apply Derives.fold
  exact .inl _ _ (.beta _ _ x (.atom 0))

theorem requiresZero {n : Nat}
    (h : Derives .free (V := []) [] (.fix .least block p (.atom n))) :
    Derives .free (V := []) [] (.eq (.atom n) (.atom 0)) :=
  .inductAt block I p _ (by rw [closed_id]; exact steps) h

theorem noOne : Not (Derives .full (V := []) [] (.fix .least block p (.atom 1))) := by
  intro h
  exact Derives.consistent .free (.clash _ _ (.distinct 1 0 (by decide))
    (requiresZero h.eliminateCuts))

theorem permitsOne : Derives .free (V := []) [] (.fix .greatest block p (.atom 1)) :=
  .coinductAt block J p _ (by rw [closed_id]; exact costeps) trivialProof

theorem everyFunction : Derives .free (V := []) [] (.all fn (.fix .greatest block q f)) := by
  apply Derives.allI
  apply Derives.coinductAt block J q f
  next => exact costeps.sub empty
  next => exact trivialProof

def genericFresh : Formula [] :=
  .all .name (.nabla (.fresh (.var (.head Ty.name))
    (.var (.tail Ty.name (.head Ty.name)))))

def genericTree : Tree [] :=
  .allI .name _body (.genericI [.term x] _fact (.hyp _fact))
where
  _fact : Formula [.name, .name] :=
    .fresh (.var (.head Ty.name)) (.var (.tail Ty.name (.head Ty.name)))
  _body : Formula [.name] := .nabla _fact

theorem genericAccepted : Tree.check .free [] genericFresh genericTree = true := by decide

theorem noExchange (mode : RMode) :
    Not (Derives mode (V := []) [] (.nabla (.all .name (.fresh
      (.var (.tail Ty.name (.head Ty.name))) (.var (.head Ty.name)))))) := by
  intro h
  have g := h.soundness trivialModel () empty (by intro _ m; cases m)
  change BinderTrial.Generic (fun i => Forces trivialModel () (push (.atom i) empty)
    (.all .name (.fresh (.var (.tail Ty.name (.head Ty.name))) (.var (.head Ty.name))))) at g
  cases g.pick []; rename_i n hn
  exact apart_irrefl (Quotient.mk (conversion [] .name) (.atom n)) (hn.2 () True.intro (.atom n))

end Logic.Reasoning.Higher.Examples
