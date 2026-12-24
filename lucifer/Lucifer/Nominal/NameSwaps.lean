import Lucifer.Nominal.NameModel
import Lucifer.Nominal.Equivariance

namespace Lucifer.Nominal.NameModel
open FirstOrder

private theorem mapFirst {a b : Name} (zero : swap a b 0 = 0) (n : Nat) (v : Fin n -> Name) :
    swap a b (first n v) = first n (fun i => swap a b (v i)) := by
  cases n with
  | zero => exact zero
  | succ _ => rfl

def transposition (k : Ty) (a b : Name) (ha : Outside a [0]) (hb : Outside b [0]) :
    NameSwap (domain k) a b := by
  have fixed : swap a b 0 = 0 := by
    have h : Not (0 = a) := by rintro rfl; exact ha (.head _)
    have j : Not (0 = b) := by rintro rfl; exact hb (.head _)
    simp [swap, h, j]
  exact {
    value := fun _ => swap a b
    twice := fun _ => swap_twice a b
    resource := Bag.rename a b
    resourceTwice := Bag.renameTwice a b
    join := fun j => Bag.joinRename j a b
    discard := by
      intro r h
      change r = Bag.empty at h
      subst r
      rfl
    function := fun f args => mapFirst fixed f.arity args
    predicate := by
      intro p args r h
      change r = Bag.single (first p.arity args) at h
      change Bag.rename a b r = Bag.single (first p.arity (fun i => swap a b (args i)))
      rw [h, Bag.renameSingle]
      exact congrArg Bag.single (mapFirst fixed p.arity args)
    atomMap := fun _ => rfl
    outside := fun _ v n => outsideSwap (xs := [v]) (a := a) (b := b) (n := n)
    fixes := by
      intro s v av bv
      change Name at v
      have h : Not (v = a) := by rintro rfl; exact av (.head _)
      have j : Not (v = b) := by rintro rfl; exact bv (.head _)
      exact (show swap a b v = v by simp [swap, h, j]) }

def freshSwaps (k : Ty) : FreshSwaps model (domain k) where
  transposition := transposition k
  finiteResource := by
    intro r
    let .intro R hr := Bag.finite r
    exact .intro R (fun a b _ _ ha hb => Bag.renameAbsent (hr a ha) (hr b hb))

end Lucifer.Nominal.NameModel
