import Lucifer.Nominal.Sets.FiniteProduct

namespace Lucifer.Nominal.Sets
universe u v

/-- A finite tagged union keeps its component tag fixed under name permutations. -/
abbrev Space.finiteSum (n : Nat) (X : Fin n -> Space.{u}) : Space where
  Carrier := Sigma (fun i : Fin n => (X i).Carrier)
  action := {
    act := fun p x => .mk x.1 ((X x.1).action.act p x.2)
    identity := by intro x; cases x; simp only [Action.identity]
    compose := by intro p q x; cases x; simp only [Action.compose] }
  finite := by
    intro x
    let .intro E h := (X x.1).finite x.2
    exact .intro E (fun p hp => congrArg (Sigma.mk x.1) (h p hp))

def Map.inject {n} (X : Fin n -> Space.{u}) (i : Fin n) : Map (X i) (Space.finiteSum n X) where
  toFun := fun x => Sigma.mk i x
  finite := .intro [] (functionSupport.mpr (by
    intro p _ x
    rfl))

/-- Case analysis uses the finite union of branch supports. -/
def Map.cases {n} {X : Fin n -> Space.{u}} {Y : Space.{v}} (fs : (i : Fin n) -> Map (X i) Y) :
    Map (Space.finiteSum n X) Y where
  toFun := fun x => (fs x.1).toFun x.2
  finite := by
    let .intro E support := (Space.finiteProduct n (fun i => (X i).arrow Y)).finite fs
    refine .intro E (functionSupport.mpr ?_)
    intro p hp x
    have supported : (functionAction (X x.1) Y).Supports E (fs x.1).toFun := by
      intro q hq
      exact congrArg (fun fs => (fs x.1).toFun) (support q hq)
    exact functionSupport.mp supported p hp x.2

theorem Map.casesInject {n} {X : Fin n -> Space.{u}} {Y : Space.{v}}
    (fs : (i : Fin n) -> Map (X i) Y) (i : Fin n) :
    (Map.cases fs).compose (Map.inject X i) = fs i := by
  apply Map.ext
  rfl

theorem Map.casesEta {n} {X : Fin n -> Space.{u}} {Y : Space.{v}}
    (f : Map (Space.finiteSum n X) Y) : Map.cases (fun i => f.compose (Map.inject X i)) = f := by
  apply Map.ext
  funext x
  cases x
  rfl

end Lucifer.Nominal.Sets
