import Lucifer.Nominal.Certificate.Reference.Tree

namespace Lucifer.Nominal.Prefix.Certificate.Reference
open FirstOrder

/-- Export component proofs too: first-order premises and freshness evidence
    become ordinary nodes, so the reference table can share all of them. -/
def exportFirstOrder : FirstOrder.Certificate.Tree -> Tree
  | .node r cs => .node (.fo r) (cs.map exportFirstOrder)

def exportFresh {k G} {g : History k G} : FreshTree g -> Tree
  | .newest g t => .node (.newest g t) []
  | .transport m p => .node (.transport m p.conclusion) [exportFresh p]
  | .restrict o n t p => .node (.restrict o n t) [exportFresh p]

def exportGoal {k G} {g : History k G} : Certificate.Tree g -> Tree
  | .fo D A p => .node (.goalFo g D A) [exportFirstOrder p]
  | .freshR D n t e p => .node (.freshR g D n t) [exportFresh e,exportFirstOrder p]
  | .reflR D t p => .node (.reflR g D t) [exportFirstOrder p]
  | .nablaR D B p => .node (.nablaR g D B) [exportGoal p]
  | .cut V D A B p q => .node (.goalCut g V D A B) [exportFirstOrder p,exportGoal q]

def exportUse {k G} {g : History k G} : UseTree g -> Tree
  | .identity A => .node (.identity g A) []
  | .foL A D B p => .node (.foL g A D B) [exportGoal p]
  | .freshL n t D B p => .node (.freshL g n t D B) [exportGoal p]
  | .equalL t u D B p => .node (.equalL g t u D B) [exportGoal p]
  | .rewriteForward t u F D V B p => .node (.rewriteForward g t u F D V B) [exportGoal p]
  | .rewriteBackward t u F D V B p => .node (.rewriteBackward g t u F D V B) [exportGoal p]
  | .nablaL A D B p => .node (.nablaL g A D B) [exportUse p]
  | .generic A B D p => .node (.generic g A B D) [exportUse p]
  | .cut A B C V D p q => .node (.useCut g A B C V D) [exportUse p,exportUse q]

def exportPlan {k G} {g : History k G} : Plan g -> Tree
  | .proof t => exportGoal t
  | .apply p q => .node (.apply g p.conclusion.1 q.conclusion.2.1 p.conclusion.2 q.conclusion.2.2)
      [exportPlan p,exportUse q]
  | .instantiate m p => .node (.instantiate m p.conclusion) [exportPlan p]

@[simp] theorem firstOrderConclusion (t : FirstOrder.Certificate.Tree) :
    (exportFirstOrder t).conclusion = .fo t.conclusion := by cases t; simp [exportFirstOrder, Tree.conclusion, Rule.conclusion, FirstOrder.Certificate.Tree.conclusion]

@[simp] theorem freshConclusion {k G} {g : History k G} (t : FreshTree g) :
    (exportFresh t).conclusion = .fresh g t.conclusion := by cases t <;> rfl

@[simp] theorem goalConclusion {k G} {g : History k G} (t : Certificate.Tree g) :
    (exportGoal t).conclusion = .goal g t.conclusion := by cases t <;> rfl

@[simp] theorem useConclusion {k G} {g : History k G} (t : UseTree g) :
    (exportUse t).conclusion = .use g t.conclusion := by cases t <;> rfl

@[simp] theorem planConclusion {k G} {g : History k G} (t : Plan g) :
    (exportPlan t).conclusion = .goal g t.conclusion := by
  cases t with
  | proof t => exact goalConclusion t
  | apply p q => rfl
  | instantiate m p => rfl

theorem firstOrderCheck (t : FirstOrder.Certificate.Tree) (h : t.check = true) :
    (exportFirstOrder t).check = true := by
  cases ht : t with
  | node r cs =>
    simp only [ht, FirstOrder.Certificate.Tree.check, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    have checks : (cs.map exportFirstOrder).all Tree.check = true := by
      rw [List.all_map, List.all_eq_true]
      intro c mem
      exact firstOrderCheck c (h.2 c mem)
    have eq : (cs.map exportFirstOrder).map Tree.conclusion = r.premises.map Judgment.fo := by
      simp only [List.map_map, Function.comp_def, firstOrderConclusion]
      simpa only [List.map_map, Function.comp_def] using congrArg (List.map Judgment.fo) h.1.2
    simp only [exportFirstOrder, Tree.check, Rule.allowed, Rule.premises, h.1.1, eq, checks,
      decide_true, Bool.and_self]
termination_by sizeOf t
decreasing_by
  rw [ht]
  have lt := List.sizeOf_lt_of_mem mem
  simp only [FirstOrder.Certificate.Tree.node.sizeOf_spec]
  omega

theorem freshCheck {k G} {g : History k G} (t : FreshTree g) (h : t.check = true) :
    (exportFresh t).check = true := by
  induction t with
  | newest g t => simp [exportFresh, Tree.check, Rule.allowed, Rule.premises]
  | transport m t ih =>
    simp [exportFresh, Tree.check, Rule.allowed, Rule.premises, freshConclusion, ih h]
  | restrict o n t p ih =>
    simp only [FreshTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportFresh, Tree.check, Rule.allowed, Rule.premises, freshConclusion, h.1, ih h.2]

theorem goalCheck {k G} {g : History k G} (t : Certificate.Tree g) (h : t.check = true) :
    (exportGoal t).check = true := by
  induction t with
  | fo D A p =>
    simp only [Certificate.Tree.check, FirstOrder.Certificate.accepts,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportGoal, Tree.check, Rule.allowed, Rule.premises, firstOrderConclusion, h.1, firstOrderCheck p h.2]
  | freshR D n t e p =>
    simp only [Certificate.Tree.check, FreshTree.accepts, FirstOrder.Certificate.accepts,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportGoal, Tree.check, Rule.allowed, Rule.premises, freshConclusion, firstOrderConclusion,
      h.1.1, h.2.1, freshCheck e h.1.2, firstOrderCheck p h.2.2]
  | reflR D t p =>
    simp only [Certificate.Tree.check, FirstOrder.Certificate.accepts,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportGoal, Tree.check, Rule.allowed, Rule.premises, firstOrderConclusion, h.1, firstOrderCheck p h.2]
  | nablaR D B p ih =>
    simp only [Certificate.Tree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportGoal, Tree.check, Rule.allowed, Rule.premises, goalConclusion, h.1, ih h.2]
  | cut V D A B p q ih =>
    simp only [Certificate.Tree.check, FirstOrder.Certificate.accepts,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportGoal, Tree.check, Rule.allowed, Rule.premises, firstOrderConclusion, goalConclusion,
      h.1.1, h.2.1, firstOrderCheck p h.1.2, ih h.2.2]

theorem useCheck {k G} {g : History k G} (t : UseTree g) (h : t.check = true) :
    (exportUse t).check = true := by
  induction t with
  | identity A => simp [exportUse, Tree.check, Rule.allowed, Rule.premises]
  | foL A D B p | freshL n t D B p | equalL t u D B p =>
    simp only [UseTree.check, Certificate.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportUse, Tree.check, Rule.allowed, Rule.premises, goalConclusion, h.1, goalCheck p h.2]
  | rewriteForward t u F D V B p | rewriteBackward t u F D V B p =>
    simp only [UseTree.check, Certificate.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportUse, Tree.check, Rule.allowed, Rule.premises, goalConclusion, h.1, h.2.1, goalCheck p h.2.2]
  | nablaL A D B p ih | generic A B D p ih =>
    simp only [UseTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportUse, Tree.check, Rule.allowed, Rule.premises, useConclusion, h.1, ih h.2]
  | cut A B C V D p q ih jh =>
    simp only [UseTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [exportUse, Tree.check, Rule.allowed, Rule.premises, useConclusion, h.1.1, h.2.1, ih h.1.2, jh h.2.2]

theorem planCheck {k G} {g : History k G} (t : Plan g) (h : t.check = true) :
    (exportPlan t).check = true := by
  induction t with
  | proof t => exact goalCheck t h
  | apply p q ih =>
    simp only [Plan.check, Bool.and_eq_true, decide_eq_true_eq] at h
    have pair : p.conclusion = (p.conclusion.1,q.conclusion.1) := Prod.ext rfl h.1.1
    simpa [exportPlan, Tree.check, Rule.allowed, Rule.premises, planConclusion, useConclusion,
      h.1.1, ih h.1.2, useCheck q h.2] using pair
  | instantiate m p ih =>
    simp [exportPlan, Tree.check, Rule.allowed, Rule.premises, planConclusion, ih h]

theorem firstOrderHasCut (t : FirstOrder.Certificate.Tree) :
    (exportFirstOrder t).hasCut = t.hasCut := by
  induction t using FirstOrder.Certificate.Tree.rec
    (motive_2 := fun cs => (cs.map exportFirstOrder).any Tree.hasCut = cs.any FirstOrder.Certificate.Tree.hasCut) with
  | node r cs ih => simp only [exportFirstOrder, Tree.hasCut, Rule.isCut, FirstOrder.Certificate.Tree.hasCut, ih]
  | nil => rfl
  | cons c cs ih jh => simp only [List.map_cons, List.any_cons, ih, jh]

theorem freshHasCut {k G} {g : History k G} (t : FreshTree g) :
    (exportFresh t).hasCut = false := by
  induction t <;> simp_all [exportFresh, Tree.hasCut, Rule.isCut]

theorem goalHasCut {k G} {g : History k G} (t : Certificate.Tree g) :
    (exportGoal t).hasCut = t.hasCut := by
  induction t <;> simp_all [exportGoal, Tree.hasCut, Rule.isCut, Certificate.Tree.hasCut,
    firstOrderHasCut, freshHasCut]

theorem useHasCut {k G} {g : History k G} (t : UseTree g) :
    (exportUse t).hasCut = t.hasCut := by
  induction t <;> simp_all [exportUse, Tree.hasCut, Rule.isCut, UseTree.hasCut, goalHasCut]

theorem firstOrderAccepted {t : FirstOrder.Certificate.Tree} {c}
    (h : FirstOrder.Certificate.accepts t c = true) : accepts (exportFirstOrder t) (.fo c) = true := by
  simp only [FirstOrder.Certificate.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [accepts, firstOrderConclusion, h.1, decide_true, Bool.true_and]
  exact firstOrderCheck t h.2

theorem freshAccepted {k G} {g : History k G} {t : FreshTree g} {c}
    (h : t.accepts c = true) : accepts (exportFresh t) (.fresh g c) = true := by
  simp only [FreshTree.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [accepts, freshConclusion, h.1, decide_true, Bool.true_and]
  exact freshCheck t h.2

theorem goalAccepted {k G} {g : History k G} {t : Certificate.Tree g} {c}
    (h : Certificate.accepts t c = true) : accepts (exportGoal t) (.goal g c) = true := by
  simp only [Certificate.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [accepts, goalConclusion, h.1, decide_true, Bool.true_and]
  exact goalCheck t h.2

theorem useAccepted {k G} {g : History k G} {t : UseTree g} {c}
    (h : t.accepts c = true) : accepts (exportUse t) (.use g c) = true := by
  simp only [UseTree.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [accepts, useConclusion, h.1, decide_true, Bool.true_and]
  exact useCheck t h.2

theorem planAccepted {k G} {g : History k G} {t : Plan g} {c}
    (h : t.accepts c = true) : accepts (exportPlan t) (.goal g c) = true := by
  simp only [Plan.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [accepts, planConclusion, h.1, decide_true, Bool.true_and]
  exact planCheck t h.2

end Lucifer.Nominal.Prefix.Certificate.Reference
