import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Local

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)} {s : Ty S.arity}

theorem everyHere {x : Predicate S N (s :: K)} {w : World S N G} {a : Substitution S K G} {g}
    (h : every x w a g) (t : Term S G s) : x w (extend a t) g := by
  have result := h w (identitySubstitution G) (Admissible.identity w) t
  simpa only [argsIdentity, contextIdentity] using result

theorem everyClosed {x : Predicate S N (s :: K)} (hx : Closed x) : Closed (every x) := by
  intro G w a g hg H v sigma legal t
  apply hx
  intro J u tau permitted d c test
  have transported : close (every x) v (composeSubstitution a sigma) (substituteContext sigma g) :=
    closeNatural _ a sigma legal g hg
  apply transported u tau permitted d c
  intro L z rho admitted e he
  have value := everyHere he (subst rho (subst tau t))
  apply test z rho admitted e
  simpa only [extendComposition, argsAssociative, substComposition] using value

/-- Empty blocks introduce a generic quantifier without capturing resources. -/
theorem nablaEmpty {x : Predicate S N (s :: K)} (nx : Natural x) (allowed : List.Mem s N)
    {w : World S N G} {a : Substitution S K G} {d}
    (h : x (w.fresh s allowed) (liftSubstitution s a) (weakenContext s d)) :
    nabla allowed x w a d :=
  enter (blockNatural allowed nx) w a d (.intro [] (.intro d (.intro rfl h)))

theorem blockProduct {x y : Predicate S N (s :: K)} (nx : Natural x) (ny : Natural y)
    (allowed : List.Mem s N) : Included (product (block allowed x) (block allowed y))
      (nabla allowed (tensor x y)) := by
  intro G w a g hg
  let .intro d (.intro e (.intro eq (.intro hd he))) := hg
  let .intro b (.intro r (.intro eqd hb)) := hd
  let .intro c (.intro t (.intro eqe hc)) := he
  subst g d e
  have combined : tensor x y (w.fresh s allowed) (liftSubstitution s a)
      ((b ++ weakenContext s r) ++ (c ++ weakenContext s t)) := tensorIntro nx ny hb hc
  have opened : tensor x y (w.fresh s allowed) (liftSubstitution s a)
      ((b ++ c) ++ weakenContext s (r ++ t)) := by
    refine closedPerm (x := tensor x y) (closeClosed _) (closeNatural _) ?_ @combined
    simp only [weakenContext, List.map_append, List.append_assoc]
    exact List.Perm.append_left b (by
      simpa only [List.append_assoc, weakenContext] using
        (@List.perm_append_comm _ (weakenContext s r) c).append_right (weakenContext s t))
  refine @closedPerm S N K G (nabla allowed (tensor x y)) (closeClosed _) (closeNatural _) w a _ _ ?_
    (enter (blockNatural allowed (closeNatural _)) w a _
      (.intro (b ++ c) (.intro (r ++ t) (.intro rfl @opened))))
  simp only [List.map_append, List.append_assoc]
  exact List.Perm.append_left _ (by
    simpa only [List.append_assoc] using
      (@List.perm_append_comm _ (c.map (.nabla s allowed)) r).append_right t)

theorem nablaMul {x y : Predicate S N (s :: K)} (nx : Natural x) (ny : Natural y)
    (allowed : List.Mem s N) : Included (tensor (nabla allowed x) (nabla allowed y))
      (nabla allowed (tensor x y)) := by
  apply tensorElim (closeClosed _)
  intro G w a d e hd he
  refine @appendBoth S N K G (block allowed x) (block allowed y) (nabla allowed (tensor x y))
    (closeClosed _) (closeNatural _) w a d e ?_ (blockNatural allowed nx) hd he
  intro H v sigma legal g h hg hh
  exact @blockProduct S N K s x y nx ny allowed H v _ _
    (.intro g (.intro h (.intro rfl (.intro hg hh))))

theorem weakenLift (a : Substitution S K G) :
    @Eq (Substitution S K (s :: G)) (composeSubstitution (weakeningSubstitution s) (liftSubstitution s a))
      (composeSubstitution a (weakeningSubstitution s)) := by
  funext t i
  exact (Quantified.substituteByWeakening s (a i)).symm

theorem nablaWeaken {x : Predicate S N K} (nx : Natural x) (allowed : List.Mem s N) :
    Included x (nabla allowed (reindex (weakeningSubstitution s) x)) := by
  intro G w a g h
  refine @nablaEmpty S N K G s (reindex (weakeningSubstitution s) x)
    (reindexNatural _ nx) allowed w a g ?_
  simp only [reindex, weakenLift]
  exact nx a (weakeningSubstitution s) (Admissible.fresh w s allowed) g h

theorem contextNabla (bodies : Context S N (s :: K)) (allowed : List.Mem s N) :
    Included (context (bodies.map (.nabla s allowed))) (nabla allowed (context bodies)) := by
  induction bodies with
  | nil =>
    apply closeLeast (closeClosed _)
    intro G w a g h
    subst g
    exact @nablaEmpty S N K G s unit unitCandidate.natural allowed w a []
      (enter emptyNatural _ _ [] rfl)
  | cons b bodies ih =>
    intro G w a g h
    exact @nablaMul S N K s (interpretFormula b) (context bodies) (formulaCandidate b).natural
      (contextNatural bodies) allowed G w a g
      (tensorMono (fun _ _ _ h => h) ih w a g h)

theorem contextBlock (bodies : Context S N (s :: K)) (g : Context S N K) (allowed : List.Mem s N) :
    Included (context (bodies.map (.nabla s allowed) ++ g))
      (nabla allowed (context (bodies ++ weakenContext s g))) := by
  have eq : @Eq (Predicate S N (s :: K)) (context (bodies ++ weakenContext s g))
      (tensor (context bodies) (reindex (weakeningSubstitution s) (context g))) := by
    rw [contextAppend]
    change @Eq (Predicate S N (s :: K))
      (tensor (context bodies) (context (substituteContext (weakeningSubstitution s) g))) _
    rw [contextSubstitution]
  rw [eq, contextAppend]
  intro G w a r h
  exact @nablaMul S N K s (context bodies) (reindex (weakeningSubstitution s) (context g))
    (contextNatural bodies) (reindexNatural _ (contextNatural g)) allowed G w a r
    (tensorMono (contextNabla bodies allowed) (nablaWeaken (contextNatural g) allowed) w a r h)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
