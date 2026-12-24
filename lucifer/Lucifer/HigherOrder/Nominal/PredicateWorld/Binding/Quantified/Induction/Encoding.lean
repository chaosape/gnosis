import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Arguments

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

/-- One recursive predicate, with arbitrary captured ordinary and predicate
    parameters. Positivity is a separate obligation for constructor closure. -/
abbrev Operator (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity)))
    (G K : List (Ty S.arity)) := Formula S N (K :: P) (K ++ G)

def fill (body : Operator S N P G K) (value : Formula S N P (K ++ G)) : Formula S N P (K ++ G) :=
  body.replace (Replacement.mapTerms (Replacement.single value) (captureArguments K G))

def step (body : Operator S N P G K) : Formula S N (K :: P) G :=
  allArguments K (.lolli body (.pred .here (formalArguments K G)))

/-- The impredicative encoding quantifies over every predicate invariant.
    Its closure obligation is reusable; the represented resource is linear. -/
def leastAt (body : Operator S N P G K) (args : Substitution S K G) : Formula S N P G :=
  .allPred K (.lolli (.bang (step body)) (.pred .here args))

def least (body : Operator S N P G K) : Formula S N P (K ++ G) :=
  leastAt (body.substitute (underArguments K (captureArguments K G))) (formalArguments K G)

def obligation (body : Operator S N P G K) (value : Formula S N P (K ++ G)) : Formula S N P G :=
  allArguments K (.lolli (fill body value) value)

theorem stepInstantiate (body : Operator S N P G K) (value : Formula S N P (K ++ G)) :
    (step body).instantiatePredicate value = obligation body value := by
  rw [step, Formula.instantiatePredicate, allArgumentsReplace]
  change allArguments K (.lolli (fill body value)
    ((value.substitute (underArguments K (captureArguments K G))).openArguments (formalArguments K G))) = _
  rw [Formula.openRaised]
  rfl

theorem leastAtInstance (body : Operator S N P G K) (args : Substitution S K G)
    (value : Formula S N P (K ++ G)) :
    (Formula.lolli (.bang (step body)) (.pred .here args)).instantiatePredicate value =
      .lolli (.bang (obligation body value)) (value.openArguments args) := by
  change Formula.lolli (.bang ((step body).instantiatePredicate value)) (value.openArguments args) = _
  rw [stepInstantiate]

theorem leastAtSubstitute {H} (body : Operator S N P G K) (args : Substitution S K G)
    (sigma : Substitution S G H) :
    (leastAt body args).substitute sigma =
      leastAt (body.substitute (underArguments K sigma)) (composeSubstitution args sigma) := by
  unfold leastAt step
  simp only [Formula.substitute, allArgumentsSubstitute]
  have formal : @Eq (Substitution S K (K ++ H))
      (composeSubstitution (formalArguments K G) (underArguments K sigma)) (formalArguments K H) := by
    funext s v
    exact underFormal sigma v
  rw [formal]

theorem leastOpen (body : Operator S N P G K) (args : Substitution S K G) :
    (least body).openArguments args = leastAt body args := by
  rw [least, Formula.openArguments, leastAtSubstitute, Formula.substituteComposition,
    underComposition, captureOpen, underIdentity, Formula.substituteIdentity]
  have formal : @Eq (Substitution S K G)
      (composeSubstitution (formalArguments K G) (appendSubstitution args (identitySubstitution G))) args := by
    funext s v
    exact appendFormal args (identitySubstitution G) v
  rw [formal]

/-- An explicit reusable closure obligation yields invariant elimination.
    Constructor introduction additionally requires a monotonicity proof. -/
theorem eliminateWithStep {h : History S N P G} (body : Operator S N P G K)
    (value : Formula S N P (K ++ G)) (args : Substitution S K G) :
    CutFree h [.bang (obligation body value), leastAt body args] (value.openArguments args) := by
  apply Derives.exchange (.swap _ _ [])
  apply Derives.allPredL value
  rw [leastAtInstance]
  exact .lolliL .id .id

theorem induction {h : History S N P G} (body : Operator S N P G K)
    (value : Formula S N P (K ++ G))
    (closed : CutFree (Binding.History.arguments K h) [fill body value] value)
    (args : Substitution S K G) : CutFree h [leastAt body args] (value.openArguments args) := by
  have proof : CutFree h [] (obligation body value) := allArgumentsRight K _ (.lolliR closed)
  exact cutAdmissible (.promote Reusable.nil proof) (eliminateWithStep body value args)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
