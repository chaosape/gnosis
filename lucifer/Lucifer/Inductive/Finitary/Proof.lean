import Lucifer.Inductive.Finitary.Syntax
import Lucifer.FirstOrder.Cut
import Lucifer.Metatheory.Cut

namespace Lucifer.Finitary
open FirstOrder (Ty)

/-- A finite induction certificate. At nil establish I. At cons, consume
    one tail invariant and a theorem about the generic head to rebuild I.
    The last premise consumes the established invariant with the end context.
    F records the head theorem, whose proof has empty linear context. -/
inductive Derivation {G : List Ty} {s : Ty} (S : Signature G s) (m : FirstOrder.Mode) :
    Context -> Formula -> Prop where
  | inductionList (I F : Formula) {D C} :
      FirstOrder.Derives m [] (interpretFO (nilAtom S) I) ->
      FirstOrder.Derives m [] (interpretFO (headAtom S) F) ->
      Lucifer.Derives (match m with | .free => .free | .full => .full)
        [replace tail I, replace head F] (replace (consAtom S) I) ->
      Lucifer.Derives (match m with | .free => .free | .full => .full) (I :: D) C ->
      Derivation S m D C
  | cut {V D A C} : m = .full -> Derivation S m V A -> Derivation S m (A :: D) C ->
      Derivation S m (V ++ D) C

private theorem app {m} (A B : Formula) : Lucifer.Derives m [.lolli A B, A] B :=
  .lolliL (G := [A]) (D := []) .id .id

/-- Fuse the two inductions. Each old invariant and each head theorem
    goes to precisely one branch. The remaining cuts are propositional. -/
theorem cutAdmissible {G s} {S : Signature G s} {V D A C}
    (p : Derivation S .free V A) (q : Derivation S .free (A :: D) C) :
    Derivation S .free (V ++ D) C := by
  cases p with
  | cut eq => cases eq
  | inductionList I F p0 pf ps pu =>
    generalize ctx : A :: D = W at q
    cases q with
    | cut eq => cases eq
    | inductionList J K q0 qf qs qu =>
      rw [<- ctx] at qu
      apply Derivation.inductionList (.tensor I J) (.tensor F K)
      . exact FirstOrder.Derives.tensorR (Gamma := []) (Delta := []) p0 q0
      . exact FirstOrder.Derives.tensorR (Gamma := []) (Delta := []) pf qf
      . apply Derives.tensorL
        apply Derives.exchange ((@List.perm_middle Formula _ [replace tail I, replace tail J] []).symm :
          [Formula.tensor (replace head F) (replace head K), replace tail I, replace tail J].Perm _)
        apply Derives.tensorL
        apply Derives.exchange _ (Derives.tensorR ps qs)
        -- [i,f,j,k] -> [f,i,j,k] -> [f,k,i,j]
        exact (.swap _ _ _ : List.Perm _ _).trans ((@List.perm_middle Formula _ [replace tail I, replace tail J] []).cons _)
      . apply Derives.tensorL
        have k := Lucifer.cutAdmissible pu (.exchange (.swap _ _ _) qu)
        exact .exchange (List.perm_middle.cons _) k

theorem cutElimination {G s} {S : Signature G s} {D C} (p : Derivation S .full D C) :
    Derivation S .free D C := by
  induction p with
  | inductionList I F n f step use =>
    exact .inductionList I F (FirstOrder.cutElimination n) (FirstOrder.cutElimination f)
      (Lucifer.cutElimination step) (Lucifer.cutElimination use)
  | cut _ _ _ ih jh => exact cutAdmissible ih jh

open FirstOrder in
private theorem openAll {G s} (B : FirstOrder.Formula (s :: G))
    (f : FirstOrder.Provable [] (.all s B)) : FirstOrder.CutFree [] B := by
  have k := substituteDerivation (FirstOrder.cutElimination f) (weakeningSubstitution s)
  apply FirstOrder.cutAdmissible (G := []) (D := []) k
  apply FirstOrder.Derives.allL (t := freshTerm s)
  have cancel : composeSubstitution (liftSubstitution s (weakeningSubstitution (context := G) s))
      (instantiateSubstitution s (freshTerm s)) = identitySubstitution (s :: G) := by
    funext ty i h
    cases i using Fin.cases with
    | zero =>
      have e : s = ty := by simpa using h
      subst ty
      rfl
    | succ j =>
      have e : G[j] = ty := by simpa using h
      unfold composeSubstitution
      rw [liftSubstitutionSucc s _ j e, instantiateWeakenTerm]
      rfl
  change FirstOrder.CutFree [substituteFormula _ (substituteFormula _ B)] B
  rw [substituteFormulaComposition, cancel, substituteFormulaIdentity]
  exact .id

/-- Ordinary propositional reasoning on list assertions uses the unit invariant. -/
theorem propositional {G s} {S : Signature G s} {m D C}
    (p : Lucifer.Derives (match m with | .free => .free | .full => .full) D C) :
    Derivation S m D C :=
  .inductionList .one .one .oneR .oneR (.oneL .id) (.oneL p)

/-- Reordering an end context only reorders the invariant's final use. -/
theorem exchange {G s} {S : Signature G s} {D V C} (e : D.Perm V)
    (p : Derivation S .free D C) : Derivation S .free V C := by
  cases p with
  | cut h => cases h
  | inductionList I F n f step use =>
    exact .inductionList I F n f step (.exchange (e.cons I) use)

/-- Use a first-order element transformation at any two ListOf slots. -/
theorem mapHead {G s m} {S : Signature G s} (i j : Nat) {P Q : FirstOrder.Formula (s :: G)}
    (pi : entry S i = .listOf P) (qj : entry S j = .listOf Q)
    (f : FirstOrder.Derives m [] (.lolli P Q)) :
    Derivation S m [.atom i] (.atom j) := by
  apply Derivation.inductionList (.lolli (.atom i) (.atom j)) (.lolli (.atom i) (.atom j))
  . simp only [interpretFO, nilAtom, pi, qj]
    exact .lolliR .id
  . simp only [interpretFO, headAtom, pi, qj]
    exact f
  . simp only [replace, consAtom, pi, qj]
    apply Derives.lolliR
    apply Derives.tensorL
    have exchangeFour (a b c d : Formula) : [a,b,c,d].Perm [b,d,c,a] :=
      (@List.perm_middle Formula a [b,c,d] []).symm.trans ((List.Perm.swap _ _ _).cons b)
    exact .exchange (exchangeFour _ _ _ _) (.tensorR (app (head i) (head j)) (app (tail i) (tail j)))
  . exact app _ _

theorem mapAt {G s} {S : Signature G s} (i j : Nat) {P Q : FirstOrder.Formula (s :: G)}
    (pi : entry S i = .listOf P) (qj : entry S j = .listOf Q)
    (f : FirstOrder.Provable [] (.all s (.lolli P Q))) :
    Derivation S .free [.atom i] (.atom j) :=
  mapHead i j pi qj (openAll _ f)

theorem mapList {G s} (P Q : FirstOrder.Formula (s :: G))
    (f : FirstOrder.Provable [] (.all s (.lolli P Q))) :
    Derivation [Entry.listOf P, Entry.listOf Q] .free [.atom 0] (.atom 1) :=
  mapAt 0 1 rfl rfl f

end Lucifer.Finitary
