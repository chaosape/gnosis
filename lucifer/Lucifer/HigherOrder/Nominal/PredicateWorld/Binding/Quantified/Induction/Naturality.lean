import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Encoding

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

theorem fillSubstitute {H} (body : Operator S N P G K) (value : Formula S N P (K ++ G))
    (sigma : Substitution S G H) :
    (fill body value).substitute (underArguments K sigma) =
      fill (body.substitute (underArguments K sigma)) (value.substitute (underArguments K sigma)) := by
  rw [fill, Formula.replaceSubstitute, Replacement.mapTermsComposition, captureUnder,
    <- Replacement.mapTermsComposition, Replacement.mapTermsSingle]
  rfl

theorem fillRename {Q} (body : Operator S N P G K) (value : Formula S N P (K ++ G)) (rho : Renaming P Q) :
    (fill body value).rename rho = fill (body.rename (liftRenaming K rho)) (value.rename rho) := by
  rw [fill, Formula.replaceRename, fill, Formula.renameReplace,
    Replacement.precomposeMapTerms, Replacement.renameMapTerms]
  have same : @Eq (Replacement S N (K :: P) Q G)
      (Replacement.rename rho (Replacement.single value))
      (Replacement.precompose (liftRenaming K rho) (Replacement.single (value.rename rho))) := by
    funext J i
    cases i <;> rfl
  rw [same]

theorem leastAtRename {Q} (body : Operator S N P G K) (args : Substitution S K G) (rho : Renaming P Q) :
    (leastAt body args).rename rho = leastAt (body.rename (liftRenaming K rho)) args := by
  unfold leastAt step
  simp only [Formula.rename, allArgumentsRename, liftRenaming]

theorem leastRename {Q} (body : Operator S N P G K) (rho : Renaming P Q) :
    (least body).rename rho = least (body.rename (liftRenaming K rho)) := by
  rw [least, leastAtRename, <- Formula.renameSubstitute]
  rfl

theorem obligationSubstitute {H} (body : Operator S N P G K) (value : Formula S N P (K ++ G))
    (sigma : Substitution S G H) :
    (obligation body value).substitute sigma =
      obligation (body.substitute (underArguments K sigma)) (value.substitute (underArguments K sigma)) := by
  rw [obligation, allArgumentsSubstitute]
  change allArguments K (.lolli ((fill body value).substitute (underArguments K sigma)) _) = _
  rw [fillSubstitute]
  rfl

def eigenValue : Formula S N (K :: P) (K ++ G) := .pred .here (formalArguments K G)

def liftOperator (body : Operator S N P G K) : Operator S N (K :: P) G K :=
  body.rename (liftRenaming K (fun i => .there i))

theorem fillEigen (body : Operator S N P G K) : fill (liftOperator body) eigenValue = body := by
  rw [fill, liftOperator, Formula.renameReplace, Replacement.precomposeMapTerms]
  have same : @Eq (Replacement S N (K :: P) (K :: P) G)
      (Replacement.precompose (liftRenaming K (fun i => .there i)) (Replacement.single (eigenValue (S := S) (N := N))))
      (Replacement.identity (K :: P) G) := by
    funext J i
    cases i <;> rfl
  rw [same, Replacement.identityMapTerms, Formula.replaceIdentity]

theorem obligationEigen (body : Operator S N P G K) : obligation (liftOperator body) eigenValue = step body := by
  rw [obligation, fillEigen]
  rfl

theorem eliminateTemplateWithStep {h : History S N P G} (body : Operator S N P G K)
    (value : Formula S N P (K ++ G)) :
    CutFree (Binding.History.arguments K h)
      [(Formula.bang (obligation body value)).substitute (captureArguments K G), least body] value := by
  have result := eliminateWithStep (h := Binding.History.arguments K h)
    (body.substitute (underArguments K (captureArguments K G)))
    (value.substitute (underArguments K (captureArguments K G))) (formalArguments K G)
  rw [Formula.openRaised, <- obligationSubstitute] at result
  exact result

theorem closureAt {h : History S N P G} (body : Operator S N P G K)
    (value : Formula S N P (K ++ G)) (args : Substitution S K G) :
    CutFree h [.bang (obligation body value), (fill body value).openArguments args] (value.openArguments args) := by
  have closed := allArgumentsLeft (h := h) K (.lolli (fill body value) value) args
  have applyProof : CutFree h [Formula.lolli ((fill body value).openArguments args) (value.openArguments args),
      (fill body value).openArguments args] (value.openArguments args) := .lolliL .id .id
  exact .derelict (cutAdmissible closed applyProof)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
