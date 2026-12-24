import Lucifer.Inductive.Positive.Examples
import Lucifer.Inductive.ListSemantics
import Lucifer.Semantics.Budget

namespace Lucifer.FirstOrder.Lists.Countermodel

private def strictModel : FOModel where
  resources := Budget.model 0
  base := { Carrier := fun _ => Unit, function := fun _ _ => () }
  predicate := fun _ _ => (Budget.model 0).pcm.val 1
  predicateStable := fun _ _ => (Budget.model 0).extend

private def element : Formula [0] :=
  .atom { arity := 0, domain := Fin.elim0 } (fun i => nomatch i)

def owned : Assertion [] 0 := .listOf element .param

private theorem singletonCost (r : Budget.Stock) :
    owned.holds strictModel Fin.elim0 [()] r <-> r.2 = 1 := by
  constructor
  . intro h
    let .intro a (.intro b (.intro j (.intro hhead hnil))) := h
    change r = Budget.add a b at j
    change Budget.price 0 1 a at hhead
    change b.2 = 0 at hnil
    simp only [Budget.price, ite_eq_right (by decide : Not (1 = 0))] at hhead
    rw [j]
    change a.2 + b.2 = 1
    rw [hhead, hnil]
  . intro h
    apply (Budget.model 0).pcm.starIntro (x := r) (y := (0, 0))
    . exact Prod.ext (Nat.add_zero _).symm (Nat.add_zero _).symm
    . exact h
    . rfl

-- Consistency and linearity are tested in the model even for proofs with cut.
theorem consistency {G : List Ty} {s : Ty} : Not (Proof .full ([] : List (Assertion G s)) (.base .zero)) := by
  intro p
  exact soundness p strictModel (fun _ => ()) [] (0, 0) rfl

theorem noDuplication : Not (Proof .full [owned] (.tensor owned owned)) := by
  intro p
  have input : contextHolds strictModel Fin.elim0 [()] [owned] (0, 1) :=
    (Budget.model 0).pcm.starIntro (x := (0, 1)) (y := (0, 0)) rfl
      ((singletonCost _).mpr rfl) rfl
  have output := soundness p strictModel Fin.elim0 [()] (0, 1) input
  let .intro a (.intro b (.intro j (.intro ha hb))) := output
  have total := congrArg Prod.snd j
  change 1 = a.2 + b.2 at total
  rw [(singletonCost a).mp ha, (singletonCost b).mp hb] at total
  contradiction

/-- The finite induction rule cannot duplicate a singleton paid for by one
    strict token. Use exactly the resource interpretation of the list example. -/
theorem noFiniteDuplication :
    Not (Finitary.Derivation [Finitary.Entry.listOf element] .full
      [.atom 0] (.tensor (.atom 0) (.atom 0))) := by
  intro p
  have valid := Finitary.soundness p strictModel Fin.elim0 [()]
  let L := Finitary.listModel [Finitary.Entry.listOf element] strictModel Fin.elim0 [()]
  change L.le (L.context [.atom 0]) (L.mul (L.val 0) (L.val 0)) at valid
  rw [L.singleton] at valid
  have input := (singletonCost (0, 1)).mpr rfl
  have output := valid (0, 1) input
  let .intro a (.intro b (.intro j (.intro ha hb))) := output
  have total := congrArg Prod.snd j
  change 1 = a.2 + b.2 at total
  rw [(singletonCost a).mp ha, (singletonCost b).mp hb] at total
  contradiction

theorem finiteConsistency {G s} (S : Finitary.Signature G s) :
    Not (Finitary.Derivation S .full [] .zero) := by
  intro p
  exact Finitary.soundness p strictModel (fun _ => ()) [] (0, 0) rfl

theorem positiveConsistency {G} (d : Positive.Declaration G) :
    Not (Positive.Derivation d .full [] .zero) := by
  intro p
  let .intro k hk := d.baseConstructor
  let tree : Positive.Data d.constructors strictModel.base :=
    .node k (fun _ => ()) (fun j => False.elim (by have h := j.isLt; omega))
  exact Positive.soundness p strictModel (fun _ => ()) tree (0, 0) rfl

-- On a single leaf the declared predicate costs exactly one strict token.
theorem noTreeDuplication :
    Not (Positive.Derivation (Positive.trees element element) .full [.atom 0]
      (.tensor (.atom 0) (.atom 0))) := by
  intro p
  let tree : Positive.Data (Positive.trees element element).constructors strictModel.base :=
    .node (0 : Fin 2) (fun _ => ()) (fun j => Fin.elim0 j)
  let L := Positive.model (Positive.trees element element) strictModel Fin.elim0 tree
  have valid := Positive.soundness p strictModel Fin.elim0 tree
  change L.le (L.context [.atom 0]) (L.mul (L.val 0) (L.val 0)) at valid
  rw [L.singleton] at valid
  have input : (L.val 0).val (0,1) := rfl
  let .intro a (.intro b (.intro j (.intro ha hb))) := valid (0,1) input
  change a.2 = 1 at ha
  change b.2 = 1 at hb
  have total := congrArg Prod.snd j
  change 1 = a.2 + b.2 at total
  rw [ha, hb] at total
  contradiction

end Lucifer.FirstOrder.Lists.Countermodel
