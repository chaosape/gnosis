import Lucifer.FirstOrder.Indexed.Soundness
import Lucifer.Semantics.Diamond

namespace Lucifer.FirstOrder.Indexed

/-- Constant fibers give concrete models even for nondistributive algebras. -/
def constant (L : AlgebraModel) (v : PredicateSymbol -> L.Carrier) : Doctrine where
  fiber _ := L
  reindex _ := {
    map := id
    mono := id
    unit := rfl
    mul := fun _ _ => rfl
    hom := fun _ _ => rfl
    meet := fun _ _ => rfl
    join := fun _ _ => rfl
    greatest := rfl
    least := rfl
    box := fun _ => rfl }
  identity _ _ := rfl
  compose _ _ _ := rfl
  atom p _ := v p
  atomMap _ _ _ := rfl
  all _ := id
  ex _ := id
  allAdj _ _ _ := Iff.rfl
  exAdj _ _ _ := Iff.rfl
  allMap _ _ _ := rfl
  exMap _ _ _ := rfl

private def testAtom (n : Nat) : Formula [] :=
  .atom {arity := n, domain := fun _ => 0}
    (fun _ => .apply {arity := 0, domain := Fin.elim0, result := 0} (fun i => nomatch i))

def distributionInput : Formula [] := .conj (testAtom 0) (.plus (testAtom 1) (testAtom 2))
def distributionOutput : Formula [] :=
  .plus (.conj (testAtom 0) (testAtom 1)) (.conj (testAtom 0) (testAtom 2))

theorem diamondCountermodel :
    Not ((constant Diamond.model (fun p => Diamond.model.val p.arity)).Valid
      [distributionInput] distributionOutput) := Diamond.refutesDistribution

theorem resourceDistribution {G} (A B C : Formula G) :
    FirstOrder.Valid [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := by
  intro M env r h
  rw [interpContextSingleton] at h
  exact h.2.elim (fun b => .inl (.intro h.1 b)) (fun c => .inr (.intro h.1 c))

theorem resourceIncomplete :
    Not (forall {G} (D : Context G) (C : Formula G), FirstOrder.Valid D C -> Provable D C) := by
  intro complete
  exact diamondCountermodel (soundness (complete [distributionInput] distributionOutput
    (resourceDistribution _ _ _)) _)

end Lucifer.FirstOrder.Indexed
