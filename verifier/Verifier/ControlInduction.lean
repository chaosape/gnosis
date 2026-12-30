import Verifier.ControlPlan

/-! R induction over all five control layers, for any fixed source
program and routes. The local laws mention only instruction rows,
protocol edges and local entry and exit predicates. -/
namespace Gnosis.Verifier.Stream.Copy.ControlPlan
open Gnosis.Libraries Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code dataTy encode read)
open Horn.Algebra (pair)
open Protocol (Layer)
open Subst
open Flow.Uniform (v0 v1 v2 v3 v4 pack expand expanded liftData weaken openRaised)
open ApiEmbedding (bits)

variable {A : Type} {d : Program A}

def noneAt {V} : Empty -> Code V := fun i => nomatch i
def two {V} (l r : Code V) : Bool -> Code V
  | false => l
  | true => r

structure Plans (d : Program A) where
  base : Bool -> (l : Layer) -> Routes d Empty l
  next : Bool -> (l : Layer) -> Routes d Unit l
  join : (l : Layer) -> Routes d Bool l

variable (P : Plans d)

def casesAt : Formula [dataTy] :=
  .conj (.imp (.rel 0 v0) (localCase (P.base false) noneAt v0))
  (.conj (.imp (.rel 1 v0) (localCase (P.base true) noneAt v0))
  (.conj (.all dataTy (.imp (.rel 2 (pair v1 v0)) (localCase (P.next false) (fun _ => v0) v1)))
  (.conj (.all dataTy (.imp (.rel 3 (pair v1 v0)) (localCase (P.next true) (fun _ => v0) v1)))
    (.all dataTy (.all dataTy (.imp (.rel 4 (pack v2 v1 v0)) (localCase P.join (two v1 v0) v2)))))))

def localLaws : Formula [] := .all dataTy (casesAt P)
def motive (d : Program A) : Protocol.Predicate := inv d v0

theorem closure : Derives .free [localLaws P] (Protocol.laws (motive d)) := by
  apply Derives.allI
  have rules : Derives .free (raise dataTy [localLaws P]) (casesAt P) :=
    openRaised (.hyp _ (.head _))
  simp only [Protocol.conditions, instanceAt, motive, sub_inv]
  refine .pair _ _ ?_ (.pair _ _ ?_ (.pair _ _ ?_ (.pair _ _ ?_ ?_)))
  . apply Derives.introImp
    exact derive (rs := P.base false) (b := noneAt) (fun i => nomatch i)
      (.applyImp _ _ (weaken (.first _ _ rules)) (.hyp _ (.head _)))
  . apply Derives.introImp
    exact derive (rs := P.base true) (b := noneAt) (fun i => nomatch i)
      (.applyImp _ _ (weaken (.first _ _ (.second _ _ rules))) (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    simp only [Formula.up, sub_inv]
    refine derive (rs := P.next false) (a := v1) (b := fun _ => v0)
      (fun _ => .second _ _ (.hyp _ (.head _))) ?_
    have step := openRaised (Derives.first _ _ (.second _ _ (.second _ _ rules)))
    exact .applyImp _ _ (Inclusion.transport step (fun m => .tail _ (.tail _ m)))
      (.first _ _ (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    simp only [Formula.up, sub_inv]
    refine derive (rs := P.next true) (a := v1) (b := fun _ => v0)
      (fun _ => .second _ _ (.hyp _ (.head _))) ?_
    have step := openRaised (Derives.first _ _ (.second _ _ (.second _ _ (.second _ _ rules))))
    exact .applyImp _ _ (Inclusion.transport step (fun m => .tail _ (.tail _ m)))
      (.first _ _ (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    simp only [Formula.up, sub_inv]
    refine derive (rs := P.join) (a := v2) (b := two v1 v0) ?_ ?_
    . intro i
      cases i
      . exact .first _ _ (.second _ _ (.hyp _ (.head _)))
      . exact .second _ _ (.second _ _ (.hyp _ (.head _)))
    . have step := openRaised (openRaised
        (Derives.second _ _ (.second _ _ (.second _ _ (.second _ _ rules)))))
      exact .applyImp _ _ (Inclusion.transport step (fun m => .tail _ (.tail _ (.tail _ m))))
        (.first _ _ (.hyp _ (.head _)))

theorem inductionProof (l : Protocol.Layer) :
    Derives .free [] (.imp (localLaws P) (Protocol.conclusion (motive d) l)) :=
  .introImp _ _ (.applyImp _ _
    (Inclusion.transport (Protocol.inductionProof (motive d) l) (fun m => nomatch m)) (closure P))

end Gnosis.Verifier.Stream.Copy.ControlPlan
