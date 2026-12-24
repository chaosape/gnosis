import Lucifer.Nominal.Sets.Arrow

namespace Lucifer.Nominal.Sets
universe u

/-- A finite dependent product carries one coherent permutation on all
    components. Its support is the union of the component supports. -/
abbrev Space.finiteProduct (n : Nat) (X : Fin n -> Space.{u}) : Space where
  Carrier := (i : Fin n) -> (X i).Carrier
  action := {
    act := fun p xs i => (X i).action.act p (xs i)
    identity := fun xs => funext (fun i => (X i).action.identity (xs i))
    compose := fun p q xs => funext (fun i => (X i).action.compose p q (xs i)) }
  finite := by
    intro xs
    induction n with
    | zero => exact .intro [] (fun _ _ => funext (fun i => nomatch i))
    | succ n ih =>
      let .intro E hE := (X 0).finite (xs 0)
      let .intro F hF := ih (fun i => X i.succ) (fun i => xs i.succ)
      refine .intro (E ++ F) (fun p hp => funext (fun i => ?_))
      have both := Permutation.fixesAppend.mp hp
      cases i using Fin.cases with
      | zero => exact hE p both.1
      | succ i => exact congrFun (hF p both.2) i

def Map.project {n : Nat} (X : Fin n -> Space.{u}) (i : Fin n) : Map (Space.finiteProduct n X) (X i) where
  toFun := fun xs => xs i
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def Map.tuple {X : Space.{u}} {n : Nat} (Y : Fin n -> Space.{u})
    (fs : (i : Fin n) -> Map X (Y i)) : Map X (Space.finiteProduct n Y) where
  toFun := fun x i => (fs i).toFun x
  finite := by
    let functionSpaces := Space.finiteProduct n (fun i => X.arrow (Y i))
    let .intro E hE := functionSpaces.finite fs
    refine .intro E (functionSupport.mpr (fun p hp x => funext (fun i => ?_)))
    have supported : (functionAction X (Y i)).Supports E (fs i).toFun := by
      intro q hq
      exact congrArg (fun fs => (fs i).toFun) (hE q hq)
    exact functionSupport.mp supported p hp x

end Lucifer.Nominal.Sets
