import Verifier.ResourcePlan

/-! Compile each protocol edge to a bounded plan of ticks and calls
to its immediate children. R handles the joins and iteration. -/
namespace Gnosis.Verifier.Stream.Copy.ResourcePlan
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code dataTy)
open Horn.Algebra (pair)
open Flow.Uniform (v0 v1 v2 v3 pack weaken openRaised)

def emptyPlan : Plan Empty := .alt .finish (.tick .finish)
def stopPlan : Plan Empty := .tick (.tick .finish)
def emitPlan : Plan Unit :=
  .alt (.child () .finish)
    (.alt (.tick (.child () .finish)) (.tick (.child () (.tick .finish))))
def faultPlan : Plan Unit :=
  .alt (.tick (.tick .finish)) (.tick (.child () (.tick (.tick .finish))))
def joinPlan : Plan Bool :=
  let both : Plan Bool := .child false (.child true .finish)
  .alt both (.tick both)

def noneAt {V} : Empty -> Code V := fun i => nomatch i
def two {V} (l r : Code V) : Bool -> Code V
  | false => l
  | true => r

def casesAt : Formula [dataTy] :=
  .conj (.imp (.rel 0 v0) (planAt emptyPlan noneAt v0))
  (.conj (.imp (.rel 1 v0) (planAt stopPlan noneAt v0))
  (.conj (.all dataTy (.imp (.rel 2 (pair v1 v0)) (planAt emitPlan (fun _ => v0) v1)))
  (.conj (.all dataTy (.imp (.rel 3 (pair v1 v0)) (planAt faultPlan (fun _ => v0) v1)))
    (.all dataTy (.all dataTy (.imp (.rel 4 (pack v2 v1 v0)) (planAt joinPlan (two v1 v0) v2)))))))

def localLaws : Formula [] := .all dataTy casesAt
def motive : Protocol.Predicate := effect v0

theorem closure : Derives .free [localLaws] (Protocol.laws motive) := by
  apply Derives.allI
  have rules : Derives .free (raise dataTy [localLaws]) casesAt :=
    openRaised (.hyp _ (.head _))
  refine .pair _ _ ?_ (.pair _ _ ?_ (.pair _ _ ?_ (.pair _ _ ?_ ?_)))
  . apply Derives.introImp
    exact discharge emptyPlan noneAt (fun i => nomatch i)
      (.applyImp _ _ (weaken (.first _ _ rules)) (.hyp _ (.head _)))
  . apply Derives.introImp
    exact discharge stopPlan noneAt (fun i => nomatch i)
      (.applyImp _ _ (weaken (.first _ _ (.second _ _ rules))) (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    refine discharge (a := v1) emitPlan (fun _ => v0)
      (fun _ => .second _ _ (.hyp _ (.head _))) ?_
    have step := openRaised (Derives.first _ _ (.second _ _ (.second _ _ rules)))
    exact .applyImp _ _ (Inclusion.transport step (fun m => .tail _ (.tail _ m)))
      (.first _ _ (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    refine discharge (a := v1) faultPlan (fun _ => v0)
      (fun _ => .second _ _ (.hyp _ (.head _))) ?_
    have step := openRaised (Derives.first _ _ (.second _ _ (.second _ _ (.second _ _ rules))))
    exact .applyImp _ _ (Inclusion.transport step (fun m => .tail _ (.tail _ m)))
      (.first _ _ (.hyp _ (.head _)))
  . apply Derives.introImp
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    apply Derives.exE _ _ _ (.hyp _ (.head _))
    refine discharge (a := v2) joinPlan (two v1 v0) ?_ ?_
    . intro i
      cases i
      . exact .first _ _ (.second _ _ (.hyp _ (.head _)))
      . exact .second _ _ (.second _ _ (.hyp _ (.head _)))
    . have step := openRaised (openRaised
        (Derives.second _ _ (.second _ _ (.second _ _ (.second _ _ rules)))))
      exact .applyImp _ _ (Inclusion.transport step (fun m => .tail _ (.tail _ (.tail _ m))))
        (.first _ _ (.hyp _ (.head _)))

theorem inductionProof (l : Protocol.Layer) :
    Derives .free [] (.imp localLaws (Protocol.conclusion motive l)) :=
  .introImp _ _ (.applyImp _ _
    (Inclusion.transport (Protocol.inductionProof motive l) (fun m => nomatch m)) closure)

/-- The caller supplies an initial cursor and a terminal marker for
every permitted final cursor. The marker is a single resource row. -/
def boundary {V} (a x z : Code V) : Formula V :=
  .conj (pre a x) (.all dataTy (.imp (post (up a) (up x) v0) (action v0 (up z))))

def entry : Formula [] :=
  .imp localLaws (.all dataTy (.all dataTy (.all dataTy
    (.imp (Protocol.query .session v2) (.imp (boundary v2 v1 v0) (travel v1 v0))))))

/-- The session index and both endpoint cursors are bound inside R. -/
theorem entryProof : Derives .free [] entry := by
  apply Derives.introImp
  have allNodes : Derives .free [localLaws] (Protocol.conclusion motive .session) :=
    .applyImp _ _ (weaken (inductionProof .session)) (.hyp _ (.head _))
  have instanceProof := ((openRaised allNodes).sub (Subst.wk dataTy)).sub (Subst.wk dataTy)
  iterate 3 apply Derives.allI
  apply Derives.introImp
  apply Derives.introImp
  refine applyEffect (a := v2)
    (.applyImp _ _ (weaken (weaken instanceProof)) (.hyp _ (.tail _ (.head _))))
    (.first _ _ (.hyp _ (.head _))) ?_
  apply Derives.allI
  apply Derives.introImp
  refine Flow.Uniform.more (s := Flow.Uniform.single Horn.emptyTree)
    (y := v1) (Flow.Uniform.atom ?_) Flow.Uniform.stop
  have final : Derives .free
      (boundary (v2 (V := [])) v1 v0 :: Protocol.query .session v2 ::
        raise dataTy (raise dataTy (raise dataTy [localLaws]))) (boundary v2 v1 v0) :=
    .hyp _ (.head _)
  exact .applyImp _ _ (weaken (openRaised (Derives.second _ _ final))) (.hyp _ (.head _))

end Gnosis.Verifier.Stream.Copy.ResourcePlan
