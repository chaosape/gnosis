import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Mapping
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.VarianceSoundness

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Candidates
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def recursiveMask {P : List (List (Ty S.arity))} {K : List (Ty S.arity)} : Mask (K :: P) := fun i => match i with
  | .here => true
  | .there _ => false

abbrev Positive {P G K} (body : Operator S N P G K) := Variance recursiveMask true body

theorem Variance.rename {P G mask sign} {a : Formula S N P G} (v : Variance mask sign a)
    {Q} (rho : Renaming P Q) (target : Mask Q)
    (preserve : forall {K} (i : Slot P K), target (rho i) = mask i) : Variance target sign (a.rename rho) := by
  induction v generalizing Q with
  | fixed a => exact .fixed a
  | inactive i args hi => exact .inactive _ _ ((preserve i).trans hi)
  | active i args hi => exact .active _ _ ((preserve i).trans hi)
  | tensor _ _ ih jh => exact .tensor (ih rho target preserve) (jh rho target preserve)
  | lolli _ _ ih jh => exact .lolli (ih rho target preserve) (jh rho target preserve)
  | conj _ _ ih jh => exact .conj (ih rho target preserve) (jh rho target preserve)
  | plus _ _ ih jh => exact .plus (ih rho target preserve) (jh rho target preserve)
  | bang _ ih => exact .bang (ih rho target preserve)
  | all _ ih => exact .all (ih rho target preserve)
  | ex _ ih => exact .ex (ih rho target preserve)
  | nabla allowed _ ih => exact .nabla allowed (ih rho target preserve)
  | allPred _ ih =>
    exact .allPred (ih (liftRenaming _ rho) (extendMask _ target) (by intro K i; cases i with
      | here => rfl
      | there i => exact preserve i))
  | exPred _ ih =>
    exact .exPred (ih (liftRenaming _ rho) (extendMask _ target) (by intro K i; cases i with
      | here => rfl
      | there i => exact preserve i))

theorem Variance.substitute {P G mask sign} {a : Formula S N P G} (v : Variance mask sign a)
    {H} (sigma : Substitution S G H) : Variance mask sign (a.substitute sigma) := by
  induction v generalizing H with
  | fixed a => exact .fixed _
  | inactive i args hi => exact .inactive _ _ hi
  | active i args hi => exact .active _ _ hi
  | tensor _ _ ih jh => exact .tensor (ih sigma) (jh sigma)
  | lolli _ _ ih jh => exact .lolli (ih sigma) (jh sigma)
  | conj _ _ ih jh => exact .conj (ih sigma) (jh sigma)
  | plus _ _ ih jh => exact .plus (ih sigma) (jh sigma)
  | bang _ ih => exact .bang (ih sigma)
  | all _ ih => exact .all (ih _)
  | ex _ ih => exact .ex (ih _)
  | nabla allowed _ ih => exact .nabla allowed (ih _)
  | allPred _ ih => exact .allPred (ih sigma)
  | exPred _ ih => exact .exPred (ih sigma)

theorem Positive.lift {P G K} {body : Operator S N P G K} (v : Positive body) : Positive (liftOperator body) :=
  v.rename (liftRenaming K (fun i => .there i)) recursiveMask (by intro J i; cases i <;> rfl)

theorem dropArgumentsContext {P G} (h : History S N P G) (K : List (Ty S.arity)) (es : Context S N P G) :
    (Action.dropArguments h K).context es = es.map (Formula.substitute (captureArguments K G)) := by
  change es.map (fun a => (a.substitute (captureArguments K G)).replace (Replacement.identity P (K ++ G))) = _
  simp only [Formula.replaceIdentity]

/-- This bridge is a derived proof operation over the already checked core.
    It explicitly uses core cut admissibility; candidate variance above does not. -/
theorem proofOrder {P G} {h : History S N P G} {es : Context S N P G} {a b : Formula S N P G}
    (p : CutFree h (es ++ [a]) b) : UnderContext es (proofCandidate (h := h) a).predicate (proofCandidate b).predicate := by
  intro Q H k m g member
  have transported := p.action m
  rw [Action.contextAppend] at transported
  change CutFree k (m.context es ++ [m.apply a]) (m.apply b) at transported
  have consumer : CutFree k (m.apply a :: m.context es) (m.apply b) := .exchange List.perm_append_comm transported
  exact .exchange List.perm_append_comm (cutAdmissible member consumer)

def proofParameter {P G K} {h : History S N P G} (value : Formula S N P (K ++ G)) : Parameter h K where
  label := value
  candidate := proofCandidate value
  represents := proofRepresents value
  respectful := proofRespectsArguments value

def assign {P G K} (h : History S N P G) (value : Formula S N P (K ++ G)) : Candidates.Assignment h (K :: P) G :=
  (Candidates.Assignment.identity h).predicate (proofParameter value)

theorem assignRepresented {P G K} (h : History S N P G) (value : Formula S N P (K ++ G)) :
    (assign h value).Represented := Candidates.Assignment.representedPredicate (Candidates.Assignment.identityRepresented h) _

theorem assignLabel {P G K} (h : History S N P G) (body : Operator S N P G K) (value : Formula S N P (K ++ G)) :
    ((assign h value).arguments K).apply body = fill body value := by
  change (body.substitute (underArguments K (identitySubstitution G))).replace _ = _
  rw [underIdentity, Formula.substituteIdentity]
  rfl

theorem assignOrdered {P G K} {h : History S N P G} {es : Context S N P G}
    {x y : Formula S N P (K ++ G)}
    (p : CutFree (Binding.History.arguments K h) (es.map (Formula.substitute (captureArguments K G)) ++ [x]) y) :
    Assignment.Ordered recursiveMask es (assign h x) (assign h y) where
  terms := rfl
  inactive := by intro J i hi; cases i with
    | here => cases hi
    | there i => rfl
  active := by intro J i hi; cases i with
    | here => rw [dropArgumentsContext]; exact proofOrder p
    | there i => cases hi

theorem Positive.maps {P G K} {body : Operator S N P G K} (positive : Positive body) (h : History S N P G) :
    Maps h body := by
  intro x y es reuse p
  let e := (assign h x).arguments K
  let f := (assign h y).arguments K
  have relation : UnderContext ((Action.dropArguments h K).context es)
      ((interpretation body).eval e).predicate ((interpretation body).eval f).predicate :=
    positive.candidates e f _ ((Action.dropArguments h K).reusable reuse) ((assignOrdered p).arguments K)
  have left := interpretationRepresents body e (Candidates.Assignment.argumentsRepresented K (assignRepresented h x))
  have right := interpretationRepresents body f (Candidates.Assignment.argumentsRepresented K (assignRepresented h y))
  have member := left.identity (Binding.History.arguments K h) (Action.identity _)
  have result := relation (Binding.History.arguments K h) (Action.identity _) _ member
  rw [Action.contextIdentity, dropArgumentsContext] at result
  have proof := right.reflects _ (Action.identity _) _ result
  change CutFree (Binding.History.arguments K h)
    (es.map (Formula.substitute (captureArguments K G)) ++ [(Action.identity _).apply (e.apply body)])
    ((Action.identity _).apply (f.apply body)) at proof
  rw [Action.applyIdentity, Action.applyIdentity] at proof
  dsimp only [e, f] at proof
  rw [assignLabel, assignLabel] at proof
  exact proof

/-- Signed positivity discharges the monotonicity premise of constructor
    introduction, including recursion underneath all existing binders. -/
theorem Positive.constructor {P G K} {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) (args : Substitution S K G) :
    CutFree h [(fill body (least body)).openArguments args] (leastAt body args) :=
  Induction.constructor body (positive.lift.maps _) args

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
