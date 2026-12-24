import Lucifer.Inductive.Positive.Syntax
import Lucifer.FirstOrder.Cut
import Lucifer.Metatheory.Cut

namespace Lucifer.Positive

/-- One finite branch per constructor, with a closed local observation lemma
    and exactly one occurrence of the invariant per recursive field. -/
inductive Derivation {G} (d : Declaration G) (m : FirstOrder.Mode) : Context -> Formula -> Prop where
  | inductionData (I : Formula) (F : Fin d.constructors.length -> Formula) {D C} :
      (forall k, FirstOrder.Derives m [] (Finitary.interpretFO (observation d k) (F k))) ->
      (forall k, Lucifer.Derives (match m with | .free => .free | .full => .full)
        (premises d.constructors[k] (F k) I) (Finitary.replace (unfoldAtom d k) I)) ->
      Lucifer.Derives (match m with | .free => .free | .full => .full) (I :: D) C ->
      Derivation d m D C
  | cut {V D A C} : m = .full -> Derivation d m V A -> Derivation d m (A :: D) C ->
      Derivation d m (V ++ D) C

private theorem pairContexts {T : Type} (slots : List T) (f g : T -> Formula)
    {D C} (p : CutFree (slots.map f ++ (slots.map g ++ D)) C) :
    CutFree (slots.map (fun i => Formula.tensor (f i) (g i)) ++ D) C := by
  induction slots generalizing D with
  | nil => exact p
  | cons i slots ih =>
    apply Derives.tensorL
    have move := Derives.exchange (List.perm_middle.cons (f i)) p
    have before := Derives.exchange
      (List.perm_append_comm_assoc [f i, g i] (slots.map f) (slots.map g ++ D)) move
    apply Derives.exchange (List.perm_append_comm_assoc _ [f i, g i] D)
    apply ih
    exact .exchange ((List.perm_append_comm_assoc [f i, g i] _ D).append_left _) before

theorem pairBranches {c : Constructor} {f g : Fin (c.children + 1) -> Formula} {A B}
    (p : CutFree (branchPremises c f) A) (q : CutFree (branchPremises c g) B) :
    CutFree (branchPremises c (fun j => .tensor (f j) (g j))) (.tensor A B) := by
  have pair := Derives.tensorR p q
  have paired := pairContexts (D := []) (C := .tensor A B) (List.finRange (c.children + 1))
    (fun j => Finitary.replace (branchAtom c j) (f j)) (fun j => Finitary.replace (branchAtom c j) (g j))
    (by simpa only [branchPremises, List.append_nil] using pair)
  simpa only [List.append_nil, branchPremises, Finitary.replace] using paired

theorem cutAdmissible {G} {d : Declaration G} {V D A C}
    (p : Derivation d .free V A) (q : Derivation d .free (A :: D) C) :
    Derivation d .free (V ++ D) C := by
  cases p with
  | cut eq => cases eq
  | inductionData I F facts steps use =>
    generalize ctx : A :: D = W at q
    cases q with
    | cut eq => cases eq
    | inductionData J K facts' steps' use' =>
      rw [<- ctx] at use'
      apply Derivation.inductionData (.tensor I J) (fun k => .tensor (F k) (K k))
      . intro k
        exact FirstOrder.Derives.tensorR (Gamma := []) (Delta := []) (facts k) (facts' k)
      . intro k
        let c := d.constructors[k]
        have pair := pairBranches (c := c)
          (f := fun j => if j.val = 0 then F k else I)
          (g := fun j => if j.val = 0 then K k else J) (steps k) (steps' k)
        have eq : (fun j : Fin (c.children + 1) =>
            Formula.tensor (if j.val = 0 then F k else I) (if j.val = 0 then K k else J)) =
            fun j => if j.val = 0 then .tensor (F k) (K k) else .tensor I J := by
          funext j
          split <;> rfl
        rw [eq] at pair
        exact pair
      . apply Derives.tensorL
        have result := Lucifer.cutAdmissible use (.exchange (.swap _ _ _) use')
        exact .exchange (List.perm_middle.cons _) result

theorem cutElimination {G} {d : Declaration G} {D C} (p : Derivation d .full D C) :
    Derivation d .free D C := by
  induction p with
  | inductionData I F facts steps use =>
    exact .inductionData I F (fun k => FirstOrder.cutElimination (facts k))
      (fun k => Lucifer.cutElimination (steps k)) (Lucifer.cutElimination use)
  | cut _ _ _ ih jh => exact cutAdmissible ih jh

theorem exchange {G} {d : Declaration G} {D V C} (perm : D.Perm V)
    (p : Derivation d .free D C) : Derivation d .free V C := by
  cases p with
  | cut h => cases h
  | inductionData I F facts steps use =>
    exact .inductionData I F facts steps (.exchange (perm.cons I) use)

/-- The unit invariant embeds ordinary linear proofs in any declaration. -/
theorem propositional {G} {d : Declaration G} {m D C}
    (p : Lucifer.Derives (match m with | .free => .free | .full => .full) D C) :
    Derivation d m D C := by
  apply Derivation.inductionData .one (fun _ => .one)
  . intro k; exact .oneR
  . intro k
    unfold premises
    simp only [ite_self, Finitary.replace]
    induction List.finRange (d.constructors[k].children + 1) with
    | nil => exact .oneR
    | cons _ _ ih => exact .oneL ih
  . exact .oneL p

end Lucifer.Positive
