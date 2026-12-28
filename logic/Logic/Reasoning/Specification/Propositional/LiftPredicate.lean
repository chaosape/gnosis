import Logic.Reasoning.Specification.Propositional.EvidenceSelection

/-! R18 and T10a. A single Lean construction takes any one-slot R formula
and yields a free-mode R proof. No new R predicate variable is assumed.
All existential witnesses are scoped by the ordinary R rules. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory.LiftPredicate

variable {V W : List Kind} {H : List (Form sig V)}

abbrev Predicate := Form sig [ctx]
abbrev Proves (H : List (Form sig V)) := JointDerives evidenceFamily .free H

private def put {U : List Kind} (x : Expr V ctx) (sigma : Sub sig U V) :
    Sub sig (ctx :: U) V :=
  fun sort v => match v with
    | .head _ => x
    | .tail _ i => sigma sort i

private def empty : Sub sig [] V := fun s x => False.elim (Var.empty s x)

def instanceOf (P : Predicate) (x : Expr V ctx) : Form sig V :=
  Form.subst (put x empty) P

theorem rename_instance (rho : Ren V W) (P : Predicate) (x : Expr V ctx) :
    Form.rename rho (instanceOf P x) = instanceOf P (Term.rename rho x) := by
  unfold instanceOf
  rw [Form.rename_subst]
  apply Form.subst_congr
  intro sort i
  cases i with
  | head => rfl
  | tail _ j => cases j

theorem subst_instance (sigma : Sub sig V W) (P : Predicate) (x : Expr V ctx) :
    Form.subst sigma (instanceOf P x) = instanceOf P (Term.subst sigma x) := by
  unfold instanceOf
  rw [Form.subst_comp]
  apply Form.subst_congr
  intro sort i
  cases i with
  | head => rfl
  | tail _ j => cases j

private abbrev freshList {V : List Kind} : Expr (ctx :: V) ctx := .var (.head ctx)

def body (P : Predicate) (g : Expr V ctx) : Form sig (ctx :: V) :=
  .conj (perm (Term.rename (Ren.weaken ctx) g) freshList) (instanceOf P freshList)

def lift (P : Predicate) (g : Expr V ctx) : Form sig V := .ex ctx (body P g)

theorem rename_lift (rho : Ren V W) (P : Predicate) (g : Expr V ctx) :
    Form.rename rho (lift P g) = lift P (Term.rename rho g) := by
  unfold lift body
  simp only [Form.rename, rename_perm, rename_instance]
  have eq : Term.rename (Ren.lift ctx rho) (Term.rename (Ren.weaken ctx) g) =
      Term.rename (Ren.weaken ctx) (Term.rename rho g) := by
    rw [Term.rename_comp, Term.rename_comp]
    apply Term.rename_congr
    intro s v
    rfl
  rw [eq]
  rfl

theorem liftIntro {P : Predicate} {g l : Expr V ctx}
    (p : Proves H (perm g l)) (a : Proves H (instanceOf P l)) :
    Proves H (lift P g) := by
  apply JointDerives.exIntro (body P g) l
  unfold Form.openBinder body
  simp only [Form.subst, subst_permEvidence, subst_instance]
  rw [show Term.subst (Sub.head ctx l) (Term.rename (Ren.weaken ctx) g) = g from
    Term.open_weaken ctx l g]
  exact .conjIntro p a

theorem liftPerm {P : Predicate} {g d : Expr V ctx}
    (p : Proves H (perm g d)) (a : Proves H (lift P g)) :
    Proves H (lift P d) := by
  apply JointDerives.exElim (body P g) (lift P d) a
  rw [rename_lift]
  have step := JointDerives.rename (Ren.weaken ctx) p
  rw [rename_perm] at step
  have b : Proves (body P g :: Form.renameList (Ren.weaken ctx) H) (body P g) :=
    .hyp (.head _)
  exact liftIntro (evidencePermTrans (evidenceSymmetricApply (.weaken step))
    (.conjElimLeft b)) (.conjElimRight b)

/-- A list lemma may use two membership facts about the same list.
Both occurrences must travel to the same existential witness. -/
theorem withMembers {P : Predicate} {g : Expr V ctx} {i j : Expr V item}
    {goal : Form sig V} (a : Proves H (lift P g))
    (mi : Proves H (member i g)) (mj : Proves H (member j g))
    (useList : forall (l : Expr (ctx :: V) ctx) (K : List (Form sig (ctx :: V))),
      Proves K (instanceOf P l) ->
      Proves K (member (Term.rename (Ren.weaken ctx) i) l) ->
      Proves K (member (Term.rename (Ren.weaken ctx) j) l) ->
      Proves K (Form.rename (Ren.weaken ctx) goal)) :
    Proves H goal := by
  apply JointDerives.exElim (body P g) goal a
  have witness : Proves (body P g :: Form.renameList (Ren.weaken ctx) H) (body P g) :=
    .hyp (.head _)
  have mi' := JointDerives.rename (Ren.weaken ctx) mi
  have mj' := JointDerives.rename (Ren.weaken ctx) mj
  rw [rename_member] at mi' mj'
  have p := JointDerives.conjElimLeft witness
  exact useList freshList _ (.conjElimRight witness)
    (memberPermForward _ _ _ p (.weaken mi'))
    (memberPermForward _ _ _ p (.weaken mj'))

private abbrev scope (V : List Kind) := ctx :: ctx :: ctx :: V
private abbrev source : Expr (scope V) ctx := .var (.tail ctx (.tail ctx (.head ctx)))
private abbrev left : Expr (scope V) ctx := .var (.tail ctx (.head ctx))
private abbrev right : Expr (scope V) ctx := .var (.head ctx)

def orderedLaw (P : Predicate) : Form sig V :=
  .all ctx (.all ctx (.all ctx
    (.imp (instanceOf P source) (.imp (part source left right)
      (.conj (instanceOf P left) (instanceOf P right))))))

theorem rename_orderedLaw (rho : Ren V W) (P : Predicate) :
    Form.rename rho (orderedLaw P) = orderedLaw P := by
  unfold orderedLaw
  simp only [Form.rename, rename_instance, rename_part]
  rfl

private theorem head_weaken (a b : Expr V ctx) :
    Term.subst (Sub.head ctx a) (Term.rename (Ren.weaken ctx) b) = b :=
  Term.open_weaken ctx a b

theorem orderedAt {P : Predicate} (law : Proves H (orderedLaw P))
    {l x y : Expr V ctx} (a : Proves H (instanceOf P l)) (b : Proves H (part l x y)) :
    Proves H (.conj (instanceOf P x) (instanceOf P y)) := by
  have specialized := JointDerives.allElim _ y (JointDerives.allElim _ x
    (JointDerives.allElim _ l law))
  unfold Form.openBinder at specialized
  simp only [Form.subst, subst_instance, subst_part, source, left, right, Term.subst,
    Sub.lift, Sub.head, Term.subst_lift_weaken, head_weaken] at specialized
  exact .impElim (.impElim specialized a) b

theorem split {P : Predicate} (law : Proves H (orderedLaw P))
    {g x y : Expr V ctx} (a : Proves H (lift P g))
    (b : Proves H (perm g (appendExpr x y))) :
    Proves H (.conj (lift P x) (lift P y)) := by
  apply JointDerives.exElim (body P g) _ a
  let K := body P g :: Form.renameList (Ren.weaken ctx) H
  have witness : Proves K (body P g) := .hyp (.head _)
  have b' := JointDerives.rename (Ren.weaken ctx) b
  rw [rename_perm, rename_appendEvidence] at b'
  have p := evidencePermTrans (evidenceSymmetricApply (.conjElimLeft witness))
    (.weaken b')
  apply splitPartElim _ _ _ _ (permSplitPartFree _ _ _ p)
  intro first second partition px py
  have old : Proves K (instanceOf P freshList) := .conjElimRight witness
  have under := JointDerives.weaken (extra := body P g)
    (JointDerives.rename (Ren.weaken ctx) law)
  rw [rename_orderedLaw] at under
  have moved := JointDerives.rename (Ren.weaken ctx)
    (JointDerives.weaken (extra := .ex ctx (splitPartBody
      (freshList (V := V)) (Term.rename (Ren.weaken ctx) x)
        (Term.rename (Ren.weaken ctx) y)))
      (JointDerives.rename (Ren.weaken ctx) (.conjIntro under old)))
  simp only [Form.rename, rename_orderedLaw, rename_instance] at moved
  have both := orderedAt (.weaken (.conjElimLeft moved))
    (.weaken (.conjElimRight moved)) partition
  simp only [Form.rename, rename_lift]
  exact .conjIntro (liftIntro px (.conjElimLeft both))
    (liftIntro py (.conjElimRight both))

def liftedLaw (P : Predicate) : Form sig [] :=
  .all ctx (.all ctx (.all ctx
    (.imp (lift P source) (.imp (perm source (appendExpr left right))
      (.conj (lift P left) (lift P right))))))

theorem liftOrderedLaw (P : Predicate) :
    Proves [] (.imp (orderedLaw P) (liftedLaw P)) := by
  apply JointDerives.impIntro
  apply JointDerives.allIntro ctx
  apply JointDerives.allIntro ctx
  apply JointDerives.allIntro ctx
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  simp only [Form.renameList, rename_orderedLaw]
  exact split (.hyp (.tail _ (.tail _ (.head _))))
    (.hyp (.tail _ (.head _))) (.hyp (.head _))

end Logic.Reasoning.Specification.Propositional.PermutationTheory.LiftPredicate
