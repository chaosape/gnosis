import Lucifer.HigherOrder.Nominal.Equational.Derivation

namespace Lucifer.HigherOrder.Nominal.Inductive
open Equational Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Predicate arguments are ordinary variables. Instantiating them does not
    assert freshness between arguments or against the target history. -/
def parameterHistory : (K : List (Ty S.arity)) -> Scoped.History S N K
  | [] => .empty
  | s :: K => .ordinary s (parameterHistory K)

def parameterWorld (K : List (Ty S.arity)) : World S N K := World.base (parameterHistory K)

def emptyMap {G} (hist : Scoped.History S N G) : Scoped.History.Map .empty hist :=
  match hist with
  | .empty => .id .empty
  | .ordinary s h => .comp (emptyMap h) (.dropOrdinary s h)
  | .fresh s allowed h => .comp (emptyMap h) (.dropFresh s allowed h)

def argumentMap {G} (hist : Scoped.History S N G) :
    {K : List (Ty S.arity)} -> Substitution S K G -> Scoped.History.Map (parameterHistory K) hist
  | [], _ => emptyMap hist
  | _ :: _, sigma => .assignVar (sigma .here) (argumentMap hist (fun v => sigma (.there v)))

theorem argumentMapTerms {K G} (hist : Scoped.History S N G) (sigma : Substitution S K G) :
    @Eq (Substitution S K G) (@Scoped.History.Map.terms S N K G _ _ (argumentMap hist sigma)) (@sigma) := by
  induction K with
  | nil => funext A v; cases v
  | cons s K ih =>
    funext A v
    cases v with
    | here => rfl
    | there v => exact congrFun (congrFun (ih (fun v => sigma (.there v))) A) v

def instantiateWorld {K G} (w : World S N G) (sigma : Substitution S K G) : World.Map (parameterWorld K) w where
  scope := argumentMap w.history sigma
  facts := fun _ mem => nomatch mem

theorem instantiateWorldTerms {K G} (w : World S N G) (sigma : Substitution S K G) :
    @Eq (Substitution S K G) (@World.Map.terms S N K G _ _ (instantiateWorld w sigma)) (@sigma) :=
  argumentMapTerms w.history sigma

/-- A theorem in the predicate's formal argument scope can be instantiated
    in any target world, including worlds with earlier nominal entries. -/
theorem instantiateProof {K G m D C} (proof : Equational.Derives m (parameterWorld (S := S) (N := N) K) D C)
    (w : World S N G) (sigma : Substitution S K G) :
    Equational.Derives m w (D.map (Scoped.substituteFormula sigma)) (Scoped.substituteFormula sigma C) := by
  have result := substituteDerivation proof (instantiateWorld w sigma)
  simp only [instantiateWorldTerms, substituteContext] at result
  exact result

end Lucifer.HigherOrder.Nominal.Inductive
