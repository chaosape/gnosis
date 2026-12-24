import Lucifer.Certificate.Normalization.Proof

/-! Structural rules for reusable contexts and simultaneous substitution
    for the copies of one promoted formula in a cut-free consumer. -/
namespace Lucifer.Certificate.Normalization
open Formula

/-- Weakening a whole reusable context, one occurrence at a time. -/
def weakenReusable {G D C} (g : Reusable G) (d : Free D C) : Free (G ++ D) C := by
  cases G with
  | nil => exact d
  | cons B G =>
    cases B <;> try (solve | exfalso; let .intro A eq := g (.head _); cases eq)
    rename_i A
    exact .weaken (weakenReusable g.tail d)
termination_by structural G

/-- Merge two copies of the same reusable context, preserving the linear tail. -/
def contractReusable {G D C} (g : Reusable G) (d : Free (G ++ (G ++ D)) C) :
    Free (G ++ D) C := by
  cases G with
  | nil => exact d
  | cons B G =>
    cases B <;> try (solve | exfalso; let .intro A eq := g (.head _); cases eq)
    rename_i A
    have e : Free (bang A :: (G ++ (G ++ D))) C :=
      .contract (.exchange (List.perm_middle.cons (bang A)) d)
    apply Proof.exchange List.perm_middle
    apply contractReusable g.tail
    rw [<- List.append_assoc]
    apply Proof.exchange List.perm_middle.symm
    rw [List.append_assoc]
    exact e

termination_by structural G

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
private def restoreHead {G W X B C} (d : Free (G ++ strip X (B :: W)) C) :
    Free (B :: (G ++ strip X W)) C := by
  cases decEq B (bang X) with
  | isTrue eq =>
    subst B
    rw [dropBang] at d
    exact .weaken d
  | isFalse ne =>
    rw [keepHead ne] at d
    exact .exchange List.perm_middle d

private def restore {G W X C} (d : Free (G ++ strip X W) C) :
    Free (G ++ W) C := by
  cases W with
  | nil => exact d
  | cons B W =>
    exact .exchange List.perm_middle.symm (restore (G := B :: G) (restoreHead d))

termination_by structural W

/-- Multiplicative rules receive one producer context per premise. -/
private def mergeBranches {G W V C} (L : Context) (g : Reusable G)
    (d : Free (L ++ ((G ++ W) ++ (G ++ V))) C) :
    Free (G ++ (L ++ (W ++ V))) C := by
  rw [List.append_assoc G W] at d
  apply contractReusable g
  apply Proof.exchange ((List.perm_append_comm_assoc L G _).append_left G)
  apply Proof.exchange (List.perm_append_comm_assoc L G _)
  exact .exchange (((List.perm_append_comm_assoc W G V).append_left G).append_left L) d

/-- When contraction creates two copies, both disappear under strip. Only
    dereliction needs a cut, on the strictly smaller body X. -/
private def substituteAll {G X W C} (g : Reusable G) (d : Free G X)
    (body : forall {D B}, Free (X :: D) B -> Free (G ++ D) B)
    (e : Free W C) : Free (G ++ strip X W) C :=
  match e with
  | .id => by
    cases decEq C (bang X) with
    | isTrue eq =>
      subst C
      rw [dropBang, show strip X [] = [] from rfl, List.append_nil]
      exact .promote g d
    | isFalse ne =>
      rw [keepHead ne]
      exact weakenReusable g .id
  | .exchange p e => by
    let ih := substituteAll g d body e
    exact .exchange ((stripPerm X p).append_left G) ih
  | .oneR => by exact weakenReusable g .oneR
  | .oneL e => by
    let ih := substituteAll g d body e
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.oneL ih)
  | @Proof.tensorR _ V W A B e f => by
    let ih1 := substituteAll g d body e
    let ih2 := substituteAll g d body f
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [] g (.tensorR (G := G ++ strip X V) (D := G ++ strip X W) ih1 ih2)
  | @Proof.tensorL _ W A B C e => by
    let ih := substituteAll g d body e
    rw [keepHead (by intro eq; cases eq)]
    have h := restoreHead ih
    have k := restoreHead (G := A :: G) (W := W) (X := X) (B := B) h
    exact .exchange List.perm_middle.symm (.tensorL (.exchange (.swap _ _ _) k))
  | .lolliR e => by
    let ih := substituteAll g d body e
    exact .lolliR (restoreHead ih)
  | @Proof.lolliL _ V W A B C e f => by
    let ih1 := substituteAll g d body e
    let ih2 := substituteAll g d body f
    rw [keepHead (by intro eq; cases eq)]
    unfold strip
    rw [List.filter_append]
    exact mergeBranches [A -o B] g
      (.lolliL (G := G ++ strip X V) (D := G ++ strip X W) ih1 (restoreHead ih2))
  | .withR e f => by
    let ih1 := substituteAll g d body e
    let ih2 := substituteAll g d body f
    exact .withR ih1 ih2
  | .withL1 e => by
    let ih := substituteAll g d body e
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL1 (restoreHead ih))
  | .withL2 e => by
    let ih := substituteAll g d body e
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.withL2 (restoreHead ih))
  | .plusR1 e => by
    let ih := substituteAll g d body e
    exact .plusR1 ih
  | .plusR2 e => by
    let ih := substituteAll g d body e
    exact .plusR2 ih
  | .plusL e f => by
    let ih1 := substituteAll g d body e
    let ih2 := substituteAll g d body f
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm (.plusL (restoreHead ih1) (restoreHead ih2))
  | .topR => by exact .topR
  | .zeroL => by
    rw [keepHead (by intro eq; cases eq)]
    exact .exchange List.perm_middle.symm .zeroL
  | .promote w e => by
    let ih := substituteAll g d body e
    apply Proof.promote _ ih
    exact g.append (fun {_} h => w (List.mem_filter.mp h).left)
  | @Proof.derelict _ W A C e => by
    let ih := substituteAll g d body e
    clear_value ih
    clear e
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact contractReusable g (body (restoreHead ih))
    | isFalse ne =>
      rw [keepHead (fun eq => ne (bang.inj eq))]
      exact .exchange List.perm_middle.symm (.derelict (restoreHead ih))
  | @Proof.weaken _ W A C e => by
    let ih := substituteAll g d body e
    clear_value ih
    clear e
    cases decEq A X with
    | isTrue eq =>
      subst A
      rw [dropBang]
      exact ih
    | isFalse ne =>
      rw [keepHead (fun eq => ne (bang.inj eq))]
      exact .exchange List.perm_middle.symm (.weaken ih)
  | @Proof.contract _ W A C e => by
    let ih := substituteAll g d body e
    clear_value ih
    clear e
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
      apply Proof.exchange List.perm_middle.symm
      apply Proof.contract
      exact .exchange (List.perm_middle.trans (List.perm_middle.cons _)) ih
  | .cut h _ _ => by cases h

termination_by structural e

/-- Recover single-occurrence substitution by weakening back the other copies. -/
def promotedCut {G X D C} (g : Reusable G) (d : Free G X)
    (body : forall {V B}, Free (X :: V) B -> Free (G ++ V) B)
    (e : Free (bang X :: D) C) : Free (G ++ D) C := by
  have h := substituteAll g d body e
  rw [dropBang] at h
  exact restore h

end Reduction
end Lucifer.Certificate.Normalization
