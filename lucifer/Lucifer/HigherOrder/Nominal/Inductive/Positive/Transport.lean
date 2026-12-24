import Lucifer.HigherOrder.Nominal.Inductive.Positive.FormulaConversion

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
variable {S : Signature} {N : List (Ty S.arity)}

theorem substituteWith {G H m} {g : World S N G} {h : World S N H}
    {Gamma : Context S N G} {C : Formula S N G} (proof : Derives m g Gamma C)
    (sigma : Substitution S G H) (legal : Admissible g h sigma) :
    Derives m h (substituteContext sigma Gamma) (substituteFormula sigma C) := by
  let .intro map hm := legal
  rw [<- hm]
  exact substituteDerivation proof map

theorem instantiateProof {K G m} {gamma : Context S N K} {c : Formula S N K}
    (p : Derives m (parameterWorld K) gamma c) (w : World S N G) (args : Substitution S K G) :
    Derives m w (substituteContext args gamma) (substituteFormula args c) := by
  have result := substituteDerivation p (instantiateWorld w args)
  simpa only [instantiateWorldTerms] using result

end Lucifer.HigherOrder.Nominal.Inductive.Positive
