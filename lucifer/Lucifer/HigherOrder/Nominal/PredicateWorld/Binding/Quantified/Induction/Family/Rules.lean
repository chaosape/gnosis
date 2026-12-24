import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Variance

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

def eigenValues : Replacement S N R (R ++ P) G := fun i => .pred (Slots.left P i) (formalArguments _ G)

theorem fillEigen (b : Bodies S N R P G) :
    @Eq (Replacement S N R (R ++ P) G) (fill (rename b (Slots.right R)) eigenValues) b := by
  funext K i
  change ((b i).rename _).replace _ = _
  rw [Formula.renameReplace, Replacement.precomposeMapTerms]
  have same : @Eq (Replacement S N (R ++ P) (R ++ P) G)
      (Replacement.precompose (liftBlock R (Slots.right R)) (instantiate (eigenValues (S := S) (N := N))))
      (Replacement.identity (R ++ P) G) := by
    funext J j
    apply Slots.cases (P := R) (Q := P) (k := j)
    . intro L j
      change instantiate eigenValues (liftBlock R (Slots.right R) (Slots.left P j)) = _
      rw [liftBlockLeft, instantiate, Slots.joinLeft]
      rfl
    . intro L j
      change instantiate eigenValues (liftBlock R (Slots.right R) (Slots.right R j)) = _
      rw [liftBlockRight, instantiate, Slots.joinRight]
  rw [same, Replacement.identityMapTerms, Formula.replaceIdentity]

theorem obligationEigen (b : Bodies S N R P G) : obligation (rename b (Slots.right R)) eigenValues = step b := by
  exact congrArg (fun f : Replacement S N R (R ++ P) G =>
    bundle R (fun i => allArguments _ (.lolli (f i) (eigenValues i)))) (fillEigen b)

theorem eliminateTemplateWithStep {h : History S N P G} (b : Bodies S N R P G)
    (values : Replacement S N R P G) (i : Slot R K) :
    CutFree (Binding.History.arguments K h)
      [(Formula.bang (obligation b values)).substitute (captureArguments K G), least b i] (values i) := by
  have result := eliminateWithStep (h := Binding.History.arguments K h)
    (substitute b (captureArguments K G)) (values.mapTerms (captureArguments K G)) i (formalArguments K G)
  simp only [Replacement.mapTerms] at result
  rw [Formula.openRaised, <- obligationSubstitute] at result
  exact result

theorem closureAt {h : History S N P G} (b : Bodies S N R P G) (values : Replacement S N R P G)
    (i : Slot R K) (args : Substitution S K G) :
    CutFree h [.bang (obligation b values), (fill b values i).openArguments args] ((values i).openArguments args) := by
  have select := bundleLeft (h := h) (fun i => allArguments _ (.lolli (fill b values i) (values i))) i
  have closed := cutAdmissible select (allArgumentsLeft (h := h) K (.lolli (fill b values i) (values i)) args)
  have app : CutFree h [.lolli ((fill b values i).openArguments args) ((values i).openArguments args),
      (fill b values i).openArguments args] ((values i).openArguments args) := .lolliL .id .id
  exact .derelict (cutAdmissible closed app)

theorem inductionUnder {h : History S N P G} (b : Bodies S N R P G) (values : Replacement S N R P G)
    {d : Context S N P G} (reuse : Reusable d)
    (closed : forall {J} (i : Slot R J), CutFree (Binding.History.arguments J h)
      (d.map (Formula.substitute (captureArguments J G)) ++ [fill b values i]) (values i))
    (i : Slot R K) (args : Substitution S K G) : CutFree h (d ++ [leastAt b i args]) ((values i).openArguments args) := by
  have step : CutFree h d (obligation b values) := by
    apply bundleRight
    intro J j
    apply allArgumentsRight J
    apply Derives.lolliR
    exact .exchange List.perm_append_comm (closed j)
  exact cutAdmissible (.promote reuse step) (eliminateWithStep b values i args)

theorem induction {h : History S N P G} (b : Bodies S N R P G) (values : Replacement S N R P G)
    (closed : forall {J} (i : Slot R J), CutFree (Binding.History.arguments J h) [fill b values i] (values i))
    (i : Slot R K) (args : Substitution S K G) : CutFree h [leastAt b i args] ((values i).openArguments args) :=
  inductionUnder b values (d := []) Reusable.nil closed i args

theorem filledLeastRename {Q} (b : Bodies S N R P G) (rho : Renaming P Q) (i : Slot R K) :
    (fill b (least b) i).rename rho = fill (rename b rho) (least (rename b rho)) i := by
  have same : @Eq (Replacement S N R Q G) (Replacement.rename rho (fill b (least b)))
      (fill (rename b rho) (least (rename b rho))) := by
    rw [fillRename, leastRename]
  exact congrArg (fun f : Replacement S N R Q G => f i) same

/-- Every recursive coordinate is mapped under the same boxed family closure.
    The selected body occurrence remains a single linear resource. -/
theorem Positive.constructor {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [(fill b (least b) i).openArguments args] (leastAt b i args) := by
  apply allPredicatesRight R
  apply Derives.lolliR
  let w := predicateHistory R h
  let lifted : Bodies S N R (R ++ P) G := Family.rename b (Slots.right R)
  let x : Replacement S N R (R ++ P) G := eigenValues
  let d : Context S N (R ++ P) G := [.bang (step b)]
  have elim : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J w)
      (d.map (Formula.substitute (captureArguments J G)) ++ [least lifted j]) (x j) := by
    intro J j
    have proof := eliminateTemplateWithStep (h := w) lifted x j
    rw [obligationEigen] at proof
    exact proof
  have mapped := Positive.maps (Positive.rename positive (Slots.right R)) w (least lifted) x d (Reusable.cons Reusable.nil) elim i
  have opened := Induction.openProof args mapped
  have close := closureAt (h := w) lifted x i args
  rw [obligationEigen] at close
  have result := Induction.composeUnder (Reusable.cons Reusable.nil) opened close
  dsimp only [x, lifted] at result
  change CutFree w [.bang (step b), ((fill b (least b) i).openArguments args).rename (Slots.right R)]
    (.pred (Slots.left P i) args)
  rw [Formula.renameOpen, filledLeastRename]
  have openX : (eigenValues (S := S) (N := N) (P := P) (G := G) i).openArguments args = .pred (Slots.left P i) args :=
    formalOpen _ args
  rw [openX] at result
  exact result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
