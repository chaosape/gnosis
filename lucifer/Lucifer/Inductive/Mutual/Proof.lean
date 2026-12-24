import Lucifer.Inductive.Positive.Proof

namespace Lucifer.Mutual
open Positive (Declaration)
open FirstOrder (Ty)

/-- A finite family of datatypes shares one positive declaration. Each
    constructor returns a family member and types each recursive field. -/
structure Family {G : List Ty} (d : Declaration G) where
  sorts : Nat
  result : Fin d.constructors.length -> Fin sorts
  child : (k : Fin d.constructors.length) -> Fin d.constructors[k].children -> Fin sorts

def slots {G} {d : Declaration G} (f : Family d) (k : Fin d.constructors.length)
    (fact : Formula) (inv : Fin f.sorts -> Formula) : Fin (d.constructors[k].children + 1) -> Formula :=
  Fin.cases fact (fun j => inv (f.child k j))

/-- Each sort has its own invariant. Constructor fields contribute their
    local theorem and every recursive child contributes its sort's invariant. -/
inductive Derivation {G} {d : Declaration G} (f : Family d) (m : FirstOrder.Mode)
    (s : Fin f.sorts) : Context -> Formula -> Prop where
  | inductionFamily (I : Fin f.sorts -> Formula) (F : Fin d.constructors.length -> Formula) {D C} :
      (forall k, FirstOrder.Derives m [] (Finitary.interpretFO (Positive.observation d k) (F k))) ->
      (forall k, Lucifer.Derives (match m with | .free => .free | .full => .full)
        (Positive.branchPremises d.constructors[k] (slots f k (F k) I))
        (Finitary.replace (Positive.unfoldAtom d k) (I (f.result k)))) ->
      Lucifer.Derives (match m with | .free => .free | .full => .full) (I s :: D) C ->
      Derivation f m s D C
  | cut {V D A C} : m = .full -> Derivation f m s V A -> Derivation f m s (A :: D) C ->
      Derivation f m s (V ++ D) C

theorem cutAdmissible {G} {d : Declaration G} {f : Family d} {s V D A C}
    (p : Derivation f .free s V A) (q : Derivation f .free s (A :: D) C) :
    Derivation f .free s (V ++ D) C := by
  cases p with
  | cut eq => cases eq
  | inductionFamily I F facts steps use =>
    generalize ctx : A :: D = W at q
    cases q with
    | cut eq => cases eq
    | inductionFamily J K facts' steps' use' =>
      rw [<- ctx] at use'
      apply Derivation.inductionFamily (fun t => .tensor (I t) (J t)) (fun k => .tensor (F k) (K k))
      . intro k
        exact FirstOrder.Derives.tensorR (Gamma := []) (Delta := []) (facts k) (facts' k)
      . intro k
        have pair := Positive.pairBranches (steps k) (steps' k)
        have eq : slots f k (.tensor (F k) (K k)) (fun t => .tensor (I t) (J t)) =
            fun j => .tensor (slots f k (F k) I j) (slots f k (K k) J j) := by
          funext j
          cases j using Fin.cases <;> rfl
        rw [eq]
        exact pair
      . apply Lucifer.Derives.tensorL
        exact .exchange (List.perm_middle.cons _)
          (Lucifer.cutAdmissible use (.exchange (.swap _ _ _) use'))

theorem cutElimination {G} {d : Declaration G} {f : Family d} {s D C}
    (p : Derivation f .full s D C) : Derivation f .free s D C := by
  induction p with
  | inductionFamily I F facts steps use =>
    exact .inductionFamily I F (fun k => FirstOrder.cutElimination (facts k))
      (fun k => Lucifer.cutElimination (steps k)) (Lucifer.cutElimination use)
  | cut _ _ _ hp hq => exact cutAdmissible hp hq

theorem exchange {G} {d : Declaration G} {f : Family d} {s D V C}
    (p : Derivation f .free s D C) (perm : D.Perm V) : Derivation f .free s V C := by
  cases p with
  | cut eq => cases eq
  | inductionFamily I F facts steps use => exact .inductionFamily I F facts steps (.exchange (perm.cons _) use)

private theorem uniform {G} {d : Declaration G} (f : Family d) (k : Fin d.constructors.length)
    (F I : Formula) : Positive.branchPremises d.constructors[k] (slots f k F (fun _ => I)) =
      Positive.premises d.constructors[k] F I := by
  apply List.map_congr_left
  intro j _
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp only [slots, Fin.cases_succ, Fin.val_succ, Nat.succ_ne_zero, ite_false]

/-- Any old induction proof works at every sort of a refined declaration. -/
theorem ofPositive {G} {d : Declaration G} (f : Family d) (s : Fin f.sorts) {m D C}
    (p : Positive.Derivation d m D C) : Derivation f m s D C := by
  induction p with
  | inductionData I F facts steps use =>
    apply Derivation.inductionFamily (fun _ => I) F facts _ use
    intro k
    rw [uniform]
    exact steps k
  | cut eq _ _ ih jh => exact .cut eq ih jh

abbrev singleSort {G} (d : Declaration G) : Family d where
  sorts := 1
  result := fun _ => 0
  child := fun _ _ => 0

theorem singleSortIff {G} {d : Declaration G} {m D C} :
    Derivation (singleSort d) m 0 D C <-> Positive.Derivation d m D C := by
  constructor
  . intro p
    induction p with
    | inductionFamily I F facts steps use =>
      have constant : I = (fun _ => I 0) := funext fun j => congrArg I (Subsingleton.elim j 0)
      apply Positive.Derivation.inductionData (I 0) F facts _ use
      intro k
      have step := steps k
      have ctx := congrArg (fun inv => Positive.branchPremises d.constructors[k] (slots (singleSort d) k (F k) inv)) constant
      rw [ctx.trans (uniform _ k (F k) (I 0))] at step
      exact step
    | cut eq _ _ ih jh => exact .cut eq ih jh
  . exact ofPositive _ _

end Lucifer.Mutual
