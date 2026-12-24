import Lucifer.Nominal.Sets.Permutation

namespace Lucifer.Nominal.Sets
universe u v

structure Action (X : Type u) where
  act : Permutation -> X -> X
  identity : forall x, act Permutation.identity x = x
  compose : forall p q x, act (p.compose q) x = act p (act q x)

namespace Action
variable {X : Type u} (A : Action X)

theorem cancelLeft (p : Permutation) (x : X) : A.act p.inverse (A.act p x) = x := by
  rw [<- A.compose, p.inverseLeft, A.identity]

theorem cancelRight (p : Permutation) (x : X) : A.act p (A.act p.inverse x) = x := by
  rw [<- A.compose, p.inverseRight, A.identity]

theorem injective (p : Permutation) {x y : X} (eq : A.act p x = A.act p y) : x = y := by
  have same := congrArg (A.act p.inverse) eq
  simpa only [A.cancelLeft] using same

/-- Support is stated for every finite permutation fixing the listed names,
    not for a chosen list-of-swaps representation. -/
def Supports (S : List Name) (x : X) : Prop := forall p, p.Fixes S -> A.act p x = x

theorem supportMono {S T : List Name} {x : X} (support : A.Supports S x)
    (subset : forall n, List.Mem n S -> List.Mem n T) : A.Supports T x :=
  fun p fixed => support p (fun n mem => fixed n (subset n mem))

theorem supportTransport {S : List Name} {x : X} (support : A.Supports S x) (p : Permutation) :
    A.Supports (S.map p.apply) (A.act p x) := by
  intro q fixed
  apply A.injective p.inverse
  have result := support (p.inverse.compose (q.compose p)) (Permutation.conjugateFixes fixed)
  simpa only [A.compose, A.cancelLeft] using result

end Action

/-- A nominal semantic carrier with a coherent finite-permutation action. -/
structure Space where
  Carrier : Type u
  action : Action Carrier
  finite : forall x, Exists fun S : List Name => action.Supports S x

namespace Space

def names : Space where
  Carrier := Name
  action := {
    act := Permutation.apply
    identity := fun _ => rfl
    compose := fun _ _ _ => rfl }
  finite := fun n => .intro [n] (fun _ fixed => fixed n (.head _))

abbrev trivial (X : Type u) : Space where
  Carrier := X
  action := {act := fun _ x => x, identity := fun _ => rfl, compose := fun _ _ _ => rfl}
  finite := fun _ => .intro [] (fun _ _ => rfl)

abbrev product (X : Space.{u}) (Y : Space.{v}) : Space where
  Carrier := Prod X.Carrier Y.Carrier
  action := {
    act := fun p xy => (X.action.act p xy.1, Y.action.act p xy.2)
    identity := fun xy => by simp only [X.action.identity, Y.action.identity]
    compose := fun p q xy => by simp only [X.action.compose, Y.action.compose] }
  finite := by
    intro xy
    let .intro S hs := X.finite xy.1
    let .intro T ht := Y.finite xy.2
    refine .intro (S ++ T) (fun p fixed => ?_)
    have both := Permutation.fixesAppend.mp fixed
    exact Prod.ext (hs p both.1) (ht p both.2)

end Space
end Lucifer.Nominal.Sets
