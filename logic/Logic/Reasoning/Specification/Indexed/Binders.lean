import Logic.Reasoning.Specification.Indexed.Sequents
import Logic.Reasoning.Specification.Propositional.Internal.Statement

/-! Uniform, closed theorems inside higher-order R. Each premise hides
its proof tree with R existential quantification. The universal variables
include the unselected context and the histories, independently of any
concrete SL certificate. -/
namespace Logic.Reasoning.Specification.Indexed.Binders
open Higher Higher.Subst Higher.Horn BinderTrial
open Propositional.Internal (Statement)
open Sequents
open Basics (binary)
open Traversal (listAction terms slots)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def quantify : (n : Nat) -> Statement n -> Statement 0
  | 0, p => p
  | n + 1, p => quantify n (.all p)

theorem generalizeAll {n : Nat} (p : Statement n)
    (d : forall {V} (e : Fin n -> Code V), Higher.Derives .free [] (p.run e)) :
    Higher.Derives (V := []) .free [] ((quantify n p).run Fin.elim0) := by
  induction n with
  | zero => exact d _
  | succ n ih => exact ih (.all p) (fun e => .allI _ _ (d (raiseArgs e)))

private theorem base {V : List Ty} (ds : List Bits) (p : Code V -> Prop)
    (h : Closed (Theory.supply program ds) p) : Closed program p := by
  induction ds with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

private theorem laws {V : List Ty} (ds : List Bits) (H : Higher.Context V) :
    Local.Laws (fun x => Higher.Derives .free H (query (Theory.supply program ds) x)) :=
  (Local.laws_iff _).mp (base ds _ (Higher.Horn.rules (Theory.supply program ds) .free H)).2.2.2.2.2

private theorem useWitness {V : List Ty} {n : Nat} {d : Program}
    {child : Pattern (n+1)} {rest : Statement n} (e : Fin n -> Code V)
    (h : forall H : Higher.Context (dataTy :: V),
      Higher.Derives .free H (query d (child.eval (raiseArgs e))) ->
      Higher.Derives .free H (rest.run (fun i => image (wk dataTy) (e i)))) :
    Higher.Derives .free [] ((Statement.imp (.ex (.atom d child)) rest).run e) := by
  iterate 1 refine .introImp _ _ ?_
  refine Statement.openEx (p := .atom d child) (e := e) (C := rest.run e) (.hyp _ (.head _)) ?_
  rw [Higher.Formula.up, Statement.sub_run]
  exact h _ (.hyp _ (.head _))

def allRBody (d : Program) : Statement 9 :=
  .imp (.ex (.atom d (node (key (.var 1) (.var 2) (Mixed.decl 1 (.var 5) (.var 6) (.var 3)) (.var 4)
      (fork (.var 6) (.var 5))) (.var 9) (.var 8) (.var 0))))
    (.imp (.atom d (validHistory (.var 1) (.var 2) (.var 3) (.var 4)))
    (.imp (.atom d (formedList (.var 1) (.var 3) (.var 4) (.var 6)))
    (.imp (.atom d (formed (.var 1) (.var 3) (.var 4) (binary 7 (.var 5) (.var 7))))
    (.imp (.atom d (compute (listAction (terms Action.shift) (.var 6)) (.var 8)))
      (.atom d (derivable (key (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (.var 6) (binary 7 (.var 5) (.var 7))))))))

def allRClaim (ds : List Bits) : Higher.Formula [] :=
  (quantify 9 (allRBody (Theory.supply program ds))).run Fin.elim0

theorem allR (ds : List Bits) : Higher.Derives .free [] (allRClaim ds) := by
  apply generalizeAll
  intro V e
  unfold allRBody
  apply useWitness e
  intro H child
  iterate 4 refine .introImp _ _ ?_
  let arg := fun i => image (wk dataTy) (e i)
  exact (laws ds _).hide _ _ _ _ _ _ _ _ (.hyp _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.hyp _ (.tail _ (.tail _ (.head _))))
    (.hyp _ (.tail _ (.head _)))
    ((laws ds _).allR (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)
      (arg 6) (arg 7) (arg 8) (.var (.head dataTy))
    (.hyp _ (.head _))
      (Higher.Inclusion.transport child (by
        intro _ mem
        iterate 4 apply List.Mem.tail
        exact mem)))

def allPredRBody (d : Program) : Statement 9 :=
  .imp (.ex (.atom d (node (key (.var 1) (.var 2) (Mixed.decl 3 (.var 4) (.var 6) (.var 3)) (fork (.var 6) (.var 4)) (.var 5)) (.var 9) (.var 8) (.var 0))))
    (.imp (.atom d (validHistory (.var 1) (.var 2) (.var 3) (.var 4)))
    (.imp (.atom d (formedList (.var 1) (.var 3) (.var 4) (.var 6)))
    (.imp (.atom d (formed (.var 1) (.var 3) (.var 4) (binary 10 (.var 5) (.var 7))))
    (.imp (.atom d (compute (listAction (slots Action.shift) (.var 6)) (.var 8)))
      (.atom d (derivable (key (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (.var 6) (binary 10 (.var 5) (.var 7))))))))

def allPredRClaim (ds : List Bits) : Higher.Formula [] :=
  (quantify 9 (allPredRBody (Theory.supply program ds))).run Fin.elim0

theorem allPredR (ds : List Bits) : Higher.Derives .free [] (allPredRClaim ds) := by
  apply generalizeAll
  intro V e
  unfold allPredRBody
  apply useWitness e
  intro H child
  iterate 4 refine .introImp _ _ ?_
  let arg := fun i => image (wk dataTy) (e i)
  exact (laws ds _).hide _ _ _ _ _ _ _ _ (.hyp _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.hyp _ (.tail _ (.tail _ (.head _))))
    (.hyp _ (.tail _ (.head _)))
    ((laws ds _).allPredR (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)
      (arg 6) (arg 7) (arg 8) (.var (.head dataTy))
    (.hyp _ (.head _))
      (Higher.Inclusion.transport child (by
        intro _ mem
        iterate 4 apply List.Mem.tail
        exact mem)))

def blockRBody (d : Program) : Statement 13 :=
  .imp (.ex (.atom d (node (key (.var 1) (.var 2) (Mixed.decl 2 (.var 5) (.var 6) (.var 3)) (.var 4)
      (fork (.var 6) (.var 5))) (.var 13) (.var 9) (.var 0))))
    (.imp (.atom d (validHistory (.var 1) (.var 2) (.var 3) (.var 4)))
    (.imp (.atom d (formedList (.var 1) (.var 3) (.var 4) (.var 10)))
    (.imp (.atom d (formed (.var 1) (.var 3) (.var 4) (binary 9 (.var 5) (.var 8))))
    (.imp (.atom d (allowed (.var 1) (.var 5)))
    (.imp (.atom d (formedList (.var 1) (.var 3) (fork (.var 5) (.var 4)) (.var 6)))
    (.imp (.atom d (bindNames (.var 5) (.var 6) (.var 9)))
    (.imp (.atom d (merge (.var 9) (.var 7) (.var 10)))
    (.imp (.atom d (compute (listAction (terms Action.shift) (.var 7)) (.var 11)))
    (.imp (.atom d (merge (.var 6) (.var 11) (.var 12)))
      (.atom d (derivable (key (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (.var 10) (binary 9 (.var 5) (.var 8)))))))))))))

def blockRClaim (ds : List Bits) : Higher.Formula [] :=
  (quantify 13 (blockRBody (Theory.supply program ds))).run Fin.elim0

theorem blockR (ds : List Bits) : Higher.Derives .free [] (blockRClaim ds) := by
  apply generalizeAll
  intro V e
  unfold blockRBody
  apply useWitness e
  intro H child
  iterate 9 refine .introImp _ _ ?_
  let arg := fun i => image (wk dataTy) (e i)
  exact (laws ds _).hide _ _ _ _ _ _ _ _ (.hyp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.hyp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.hyp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    ((laws ds _).blockR (arg 0) (arg 1) (arg 2) (arg 3) (arg 4) (arg 5)
      (arg 6) (arg 7) (arg 8) (.var (.head dataTy))
      (arg 9) (arg 10) (arg 11) (arg 12)
    (.hyp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.hyp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.hyp _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.hyp _ (.tail _ (.tail _ (.head _))))
    (.hyp _ (.tail _ (.head _)))
    (.hyp _ (.head _))
      (Higher.Inclusion.transport child (by
        intro _ mem
        iterate 9 apply List.Mem.tail
        exact mem)))

end Logic.Reasoning.Specification.Indexed.Binders
