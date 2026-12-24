import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Naturality

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
open Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P Q : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

def familyMask (R P : List (List (Ty S.arity))) : Mask (R ++ P) := Slots.join (fun _ => true) (fun _ => false)

def Positive (b : Bodies S N R P G) : Prop := forall {K} (i : Slot R K), Variance (familyMask R P) true (b i)

def valueAssignment (h : History S N P G) (r : Replacement S N Q P G) : Candidates.Assignment h Q G where
  terms := identitySubstitution G
  predicates := r
  values := fun i => proofCandidate (r i)
  respectful := fun i => proofRespectsArguments (r i)

theorem valueAssignmentRepresented (h : History S N P G) (r : Replacement S N Q P G) :
    (valueAssignment h r).Represented := fun i => proofRepresents (r i)

theorem valueAssignmentLabel (h : History S N P G) (r : Replacement S N Q P G) (a : Formula S N Q (K ++ G)) :
    ((valueAssignment h r).arguments K).apply a = a.replace (r.mapTerms (captureArguments K G)) := by
  change (a.substitute (underArguments K (identitySubstitution G))).replace _ = _
  rw [underIdentity, Formula.substituteIdentity]
  rfl

theorem replaceOrder {mask : Mask Q} {a : Formula S N Q (K ++ G)}
    (positive : Variance mask true a) (h : History S N P G) (es : Context S N P G) (reuse : Reusable es)
    (x y : Replacement S N Q P G)
    (inactive : forall {J} (i : Slot Q J), mask i = false -> x i = y i)
    (active : forall {J} (i : Slot Q J), mask i = true ->
      CutFree (Binding.History.arguments J h) (es.map (Formula.substitute (captureArguments J G)) ++ [x i]) (y i)) :
    CutFree (Binding.History.arguments K h)
      (es.map (Formula.substitute (captureArguments K G)) ++ [a.replace (x.mapTerms (captureArguments K G))])
      (a.replace (y.mapTerms (captureArguments K G))) := by
  let e := valueAssignment h x
  let f := valueAssignment h y
  have ordered : Induction.Assignment.Ordered mask es e f := {
    terms := rfl
    inactive := fun i hi => congrArg (fun a : Formula S N P (_ ++ G) => proofCandidate (h := Binding.History.arguments _ h) a) (inactive i hi)
    active := by intro J i hi; rw [dropArgumentsContext]; exact proofOrder (active i hi) }
  have relation : UnderContext ((Action.dropArguments h K).context es)
      ((interpretation a).eval (e.arguments K)).predicate ((interpretation a).eval (f.arguments K)).predicate :=
    positive.candidates _ _ _ ((Action.dropArguments h K).reusable reuse) (ordered.arguments K)
  have left := interpretationRepresents a (e.arguments K)
    (Candidates.Assignment.argumentsRepresented K (valueAssignmentRepresented h x))
  have right := interpretationRepresents a (f.arguments K)
    (Candidates.Assignment.argumentsRepresented K (valueAssignmentRepresented h y))
  have member := left.identity (Binding.History.arguments K h) (Action.identity _)
  have result := relation (Binding.History.arguments K h) (Action.identity _) _ member
  rw [Action.contextIdentity, dropArgumentsContext] at result
  have proof := right.reflects _ (Action.identity _) _ result
  change CutFree (Binding.History.arguments K h)
    (es.map (Formula.substitute (captureArguments K G)) ++ [(Action.identity _).apply ((e.arguments K).apply a)])
    ((Action.identity _).apply ((f.arguments K).apply a)) at proof
  rw [Action.applyIdentity, Action.applyIdentity] at proof
  dsimp only [e, f] at proof
  rw [valueAssignmentLabel, valueAssignmentLabel] at proof
  exact proof

theorem Positive.maps {b : Bodies S N R P G} (positive : Positive b) (h : History S N P G)
    (x y : Replacement S N R P G) (es : Context S N P G) (reuse : Reusable es)
    (p : forall {J} (i : Slot R J), CutFree (Binding.History.arguments J h)
      (es.map (Formula.substitute (captureArguments J G)) ++ [x i]) (y i)) (i : Slot R K) :
    CutFree (Binding.History.arguments K h)
      (es.map (Formula.substitute (captureArguments K G)) ++ [fill b x i]) (fill b y i) := by
  apply replaceOrder (positive i) h es reuse (instantiate x) (instantiate y)
  . intro J j
    apply Slots.cases (P := R) (Q := P) (k := j)
    . intro L i hi
      simp only [familyMask, Slots.joinLeft] at hi
      cases hi
    . intro L i _
      simp only [instantiate, Slots.joinRight]
  . intro J j
    apply Slots.cases (P := R) (Q := P) (k := j)
    . intro L i _
      simpa only [instantiate, Slots.joinLeft] using p i
    . intro L i hi
      simp only [familyMask, Slots.joinRight] at hi
      cases hi

theorem Positive.rename {b : Bodies S N R P G} (positive : Positive b) (rho : Renaming P Q) :
    Positive (rename b rho) := by
  intro K i
  apply (positive i).rename (liftBlock R rho) (familyMask R Q)
  intro J j
  apply Slots.cases (P := R) (Q := P) (k := j)
  . intro L j
    simp only [liftBlockLeft, familyMask, Slots.joinLeft]
  . intro L j
    simp only [liftBlockRight, familyMask, Slots.joinRight]

theorem Positive.substitute {b : Bodies S N R P G} (positive : Positive b) {H} (sigma : Substitution S G H) :
    Positive (substitute b sigma) := fun i => (positive i).substitute (underArguments _ sigma)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
