import Logic.Inductive.ListSyntax
import Logic.FirstOrder.Cut

namespace Logic.FirstOrder.Lists

/-- Case analysis covers all finite spines, with arbitrary open element terms.
    The induction rule has a fixed syntactic invariant I. Its step receives
    exactly one head resource and one tail invariant. -/
inductive Proof {G : List Ty} {s : Ty} (m : Mode) :
    List (Assertion G s) -> Assertion G s -> Prop where
  | cases {D C} :
      (forall {H} (sigma : Substitution G H) (xs : List (Term H s)),
        Derives m (D.map (Assertion.expand sigma xs)) (C.expand sigma xs)) -> Proof m D C
  | inductionList {P : Formula (s :: G)} {I : Assertion G s} :
      (forall {H} (sigma : Substitution G H), Derives m [] (I.expand sigma [])) ->
      (forall {H} (sigma : Substitution G H) (x : Term H s) (xs : List (Term H s)),
        Derives m [instantiate s x (substituteFormula (liftSubstitution s sigma) P),
          I.expand sigma xs] (I.expand sigma (x :: xs))) ->
      Proof m [.listOf P .param] I
  | cut {V D A C} : m = .full -> Proof m V A -> Proof m (A :: D) C -> Proof m (V ++ D) C

private theorem eliminateCuts {H : List Ty} {m : Mode} {D : Context H} {C : Formula H}
    (p : Derives m D C) : CutFree D C := by
  cases m with
  | free => exact p
  | full => exact FirstOrder.cutElimination p

/-- Reduce induction by the length of the constructor spine. The step cuts
    the tail result into the second assumption of the invariant step. -/
theorem specializeFree {G H : List Ty} {s : Ty} {m : Mode} {D : List (Assertion G s)}
    {C : Assertion G s} (p : Proof m D C) (sigma : Substitution G H) (xs : List (Term H s)) :
    CutFree (D.map (Assertion.expand sigma xs)) (C.expand sigma xs) := by
  induction p with
  | cases f => exact eliminateCuts (f sigma xs)
  | @inductionList P I base step =>
    change CutFree [unfoldList s _ xs] (I.expand sigma xs)
    induction xs with
    | nil => exact .oneL (eliminateCuts (base sigma))
    | cons x xs ih =>
      apply Derives.tensorL
      have body := eliminateCuts (step sigma x xs)
      exact .exchange (.swap _ _ [])
        (FirstOrder.cutAdmissible ih (.exchange (.swap _ _ []) body))
  | cut eq p q ih jh =>
    rw [List.map_append]
    exact FirstOrder.cutAdmissible ih jh

theorem cutElimination {G : List Ty} {s : Ty} {D : List (Assertion G s)}
    {C : Assertion G s} (p : Proof .full D C) : Proof .free D C :=
  .cases (specializeFree p)

/-- Reorder the linear assumptions, preserving each occurrence. -/
theorem exchange {G : List Ty} {s : Ty} {m : Mode} {D V : List (Assertion G s)} {C}
    (perm : D.Perm V) (p : Proof m D C) : Proof .free V C :=
  .cases (fun sigma xs =>
    .exchange (perm.map (Assertion.expand sigma xs)) (specializeFree p sigma xs))

theorem cutAdmissible {G : List Ty} {s : Ty} {V D : List (Assertion G s)} {A C}
    (p : Proof .free V A) (q : Proof .free (A :: D) C) : Proof .free (V ++ D) C := by
  apply Proof.cases
  intro H sigma xs
  rw [List.map_append]
  exact FirstOrder.cutAdmissible (specializeFree p sigma xs) (specializeFree q sigma xs)

theorem nilRight {G : List Ty} {s : Ty} (P : Formula (s :: G)) :
    Proof .free [] (.listOf P .nil) :=
  .cases (fun _ _ => .oneR)

theorem consRight {G : List Ty} {s : Ty} {V D : List (Assertion G s)} {P : Formula (s :: G)}
    {t : Term G s} {ts : Expr G s} (p : Proof .free V (.base (instantiate s t P)))
    (q : Proof .free D (.listOf P ts)) : Proof .free (V ++ D) (.listOf P (.cons t ts)) := by
  apply Proof.cases
  intro H sigma xs
  rw [List.map_append]
  have h := specializeFree p sigma xs
  change CutFree _ (substituteFormula sigma (instantiate s t P)) at h
  rw [substituteInstantiate] at h
  exact .tensorR h (specializeFree q sigma xs)

/-- A transformation with empty linear context can be used at every cons. -/
theorem mapList {G : List Ty} {s : Ty} {P Q : Formula (s :: G)}
    (f : Provable [] (.all s (.lolli P Q))) :
    Proof .free [.listOf P .param] (.listOf Q .param) := by
  apply Proof.inductionList
  . intro H sigma
    exact .oneR
  . intro H sigma x xs
    have transform := FirstOrder.cutElimination (substituteDerivation f sigma)
    let p := substituteFormula (liftSubstitution s sigma) P
    let q := substituteFormula (liftSubstitution s sigma) Q
    have app : CutFree [Formula.all s (.lolli p q), instantiate s x p] (instantiate s x q) := by
      apply Derives.allL (t := x)
      exact Derives.lolliL (Gamma := [instantiate s x p]) (Delta := []) .id .id
    have head := FirstOrder.cutAdmissible transform app
    exact Derives.tensorR (Gamma := [instantiate s x p]) (Delta := [unfoldList s q xs]) head .id

/-- Any proof between ordinary formulas specializes back to an ordinary
    cut-free proof. Conversely it lifts by typed substitution. -/
theorem conservative {G : List Ty} (s : Ty) {D : Context G} {C : Formula G} :
    Proof .free (D.map (Assertion.base (s := s))) (.base C) <-> CutFree D C := by
  constructor
  . intro p
    have h := specializeFree p (identitySubstitution G) []
    simp only [List.map_map, Function.comp_def, Assertion.expand, substituteFormulaIdentity] at h
    change CutFree (D.map id) C at h
    rwa [List.map_id] at h
  . intro p
    apply Proof.cases
    intro H sigma xs
    exact (by simpa only [List.map_map, Function.comp_def, Assertion.expand, substituteContext]
      using substituteDerivation p sigma)

end Logic.FirstOrder.Lists
