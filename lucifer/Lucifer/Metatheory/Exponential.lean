import Lucifer.Derivation

/-! Structural rules for reusable contexts and simultaneous substitution
    for the copies of one promoted formula in a cut-free consumer. -/
namespace Lucifer
open Formula

/-- Weakening a whole reusable context, one occurrence at a time. -/
theorem weakenReusable {G D C} (g : Reusable G) (d : CutFree D C) : CutFree (G ++ D) C := by
  induction G with
  | nil => exact d
  | cons B G ih =>
    let .intro A eq := g (.head _)
    subst B
    exact .weaken (ih g.tail)

/-- Merge two copies of the same reusable context, preserving the linear tail. -/
theorem contractReusable {G D C} (g : Reusable G) (d : CutFree (G ++ (G ++ D)) C) :
    CutFree (G ++ D) C := by
  induction G generalizing D with
  | nil => exact d
  | cons B G ih =>
    let .intro A eq := g (.head _)
    subst B
    have e : CutFree (bang A :: (G ++ (G ++ D))) C :=
      .contract (.exchange (List.perm_middle.cons (bang A)) d)
    apply Derives.exchange List.perm_middle
    apply ih g.tail
    rw [<- List.append_assoc]
    apply Derives.exchange List.perm_middle.symm
    rw [List.append_assoc]
    exact e

namespace Reduction

/-- Remove all occurrences of the cut formula, never its subformulas.
    The producer's context is kept separate, even when it also contains !X. -/
private def strip (X : Formula) (W : Context) : Context :=
  W.filter (fun B => decide (Not (B = bang X)))

-- Direct permutation induction keeps the syntactic proof independent of Quot.sound.
private theorem stripPerm (X : Formula) {W V : Context} (p : W.Perm V) :
    (strip X W).Perm (strip X V) := by
  unfold strip
  induction p with
  | nil => exact .rfl
  | cons B _ ih =>
    simp only [List.filter_cons]
    split
    . exact ih.cons B
    . exact ih
  | swap B A W =>
    simp only [List.filter_cons]
    split <;> split <;> first | exact .rfl | exact .swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem dropBang (X : Formula) (W : Context) :
    strip X (bang X :: W) = strip X W :=
  List.filter_cons_of_neg (fun h => of_decide_eq_true h rfl)

private theorem keepHead {X B : Formula} (ne : Not (B = bang X)) (W : Context) :
    strip X (B :: W) = B :: strip X W :=
  List.filter_cons_of_pos (decide_eq_true ne)

/-- A premise may introduce a formula equal to the one being removed. Restore
    that particular assumption before reapplying the logical rule. -/
private theorem restoreHead {G W X B C} (d : CutFree (G ++ strip X (B :: W)) C) :
    CutFree (B :: (G ++ strip X W)) C := by
  cases decEq B (bang X) with
  | isTrue eq =>
    subst B
    rw [dropBang] at d
    exact .weaken d
  | isFalse ne =>
    rw [keepHead ne] at d
    exact .exchange List.perm_middle d

private theorem restore {G W X C} (d : CutFree (G ++ strip X W) C) :
    CutFree (G ++ W) C := by
  induction W generalizing G with
  | nil => exact d
  | cons B W ih =>
    exact .exchange List.perm_middle.symm (ih (G := B :: G) (restoreHead d))

/-- Multiplicative rules receive one producer context per premise. -/
private theorem mergeBranches {G W V C} (L : Context) (g : Reusable G)
    (d : CutFree (L ++ ((G ++ W) ++ (G ++ V))) C) :
    CutFree (G ++ (L ++ (W ++ V))) C := by
  rw [List.append_assoc G W] at d
  apply contractReusable g
  apply Derives.exchange ((List.perm_append_comm_assoc L G _).append_left G)
  apply Derives.exchange (List.perm_append_comm_assoc L G _)
  exact .exchange (((List.perm_append_comm_assoc W G V).append_left G).append_left L) d

/-- When contraction creates two copies, both disappear under strip. Only
    dereliction needs a cut, on the strictly smaller body X. -/
private theorem substituteAll {G X W C} (g : Reusable G) (d : CutFree G X)
    (body : forall {D B}, CutFree (X :: D) B -> CutFree (G ++ D) B)
    (e : CutFree W C) : CutFree (G ++ strip X W) C := by
  induction e with
  | @id B =>
    cases decEq B (bang X) with
    | isTrue eq =>
      subst B
      rw [dropBang, show strip X [] = [] from rfl, List.append_nil]
      exact .promote g d
    | isFalse ne =>
      rw [keepHead ne]
      exact weakenReusable g .id
  | exchange p _ ih => exact .exchange ((stripPerm X p).append_left G) ih
  | oneR => exact weakenReusable g .oneR
  | oneL _ ih =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.oneL ih)
  | @tensorR V W A B _ _ ih1 ih2 =>
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [] g (.tensorR (G := G ++ strip X V) (D := G ++ strip X W) ih1 ih2)
  | @tensorL W A B C _ ih =>
    rw [keepHead (by intro eq; cases eq)]
    have h := restoreHead ih
    have k := restoreHead (G := A :: G) (W := W) (X := X) (B := B) h
    exact .exchange List.perm_middle.symm (.tensorL (.exchange (.swap _ _ _) k))
  | lolliR _ ih => exact .lolliR (restoreHead ih)
  | @lolliL V W A B C _ _ ih1 ih2 =>
    rw [keepHead (by intro eq; cases eq)]
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [A -o B] g
      (.lolliL (G := G ++ strip X V) (D := G ++ strip X W) ih1 (restoreHead ih2))
  | withR _ _ ih1 ih2 => exact .withR ih1 ih2
  | withL1 _ ih =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL1 (restoreHead ih))
  | withL2 _ ih =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL2 (restoreHead ih))
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih1 ih2 =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.plusL (restoreHead ih1) (restoreHead ih2))
  | topR => exact .topR
  | zeroL =>
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm .zeroL
  | promote w _ ih =>
    apply Derives.promote _ ih
    exact g.append (fun {_} h => w (List.mem_filter.mp h).left)
  | @derelict W A C _ ih =>
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact contractReusable g (body (restoreHead ih))
    | isFalse ne =>
      rw [keepHead (fun eq => ne (bang.inj eq))]
      exact .exchange List.perm_middle.symm (.derelict (restoreHead ih))
  | @weaken W A C _ ih =>
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact ih
    | isFalse ne =>
      rw [keepHead (fun eq => ne (bang.inj eq))]
      exact .exchange List.perm_middle.symm (.weaken ih)
  | @contract W A C _ ih =>
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang, dropBang] at ih
      rw [dropBang]
      exact ih
    | isFalse ne =>
      have keep : Not (bang A = bang X) := fun eq => ne (bang.inj eq)
      rw [keepHead keep, keepHead keep] at ih
      rw [keepHead keep]
      apply Derives.exchange List.perm_middle.symm
      apply Derives.contract
      exact .exchange (List.perm_middle.trans (List.perm_middle.cons _)) ih
  | cut h => cases h

/-- Recover single-occurrence substitution by weakening back the other copies. -/
theorem promotedCut {G X D C} (g : Reusable G) (d : CutFree G X)
    (body : forall {V B}, CutFree (X :: V) B -> CutFree (G ++ V) B)
    (e : CutFree (bang X :: D) C) : CutFree (G ++ D) C := by
  have h := substituteAll g d body e
  rw [dropBang] at h
  exact restore h

end Reduction
end Lucifer
