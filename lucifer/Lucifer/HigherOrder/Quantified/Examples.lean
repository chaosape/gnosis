import Lucifer.HigherOrder.Quantified.EmbeddingSemantics
import Lucifer.HigherOrder.Quantified.Countermodels
import Lucifer.HigherOrder.Examples

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}

/-- Universal identity is valid at function and predicate-valued types too. -/
theorem universalIdentity (s : Ty S.arity) (t : Term S (s :: G) p) :
    CutFree [] (.all s (.lolli (atom t) (atom t))) := .allR (.lolliR .id)

/-- Turning a universal into an existential requires an actual typed witness. -/
theorem universalToExistential (s : Ty S.arity) (A : Formula S p (s :: G)) (t : Term S G s) :
    CutFree [.all s A] (.ex s A) := .allL (t := t) (.exR (t := t) .id)

/-- A reusable universal can supply two instances; the ordinary universal
    countermodel in Countermodels proves the bang is essential. -/
theorem duplicateUniversalInstance (s : Ty S.arity) (A : Formula S p (s :: G)) (t : Term S G s) :
    CutFree [.bang (.all s A)] (.tensor (instantiate s t A) (instantiate s t A)) := by
  apply Derives.contract
  apply Derives.derelict
  apply Derives.allL (t := t)
  apply Derives.exchange (.swap _ _ _)
  apply Derives.derelict
  apply Derives.allL (t := t)
  exact .tensorR (Gamma := [instantiate s t A]) (Delta := [instantiate s t A]) .id .id

/-- Observation values distinguish witnesses in this countermodel. -/
def countedInterpretation : ResourceInterpretation Examples.signature Examples.nat where
  terms := Examples.model
  resources := Lucifer.tokens.toPartial.asResource
  observe := fun n => .mk (fun r : Nat => r = Nat.succ n) (by
    intro x y r join discard hy
    change Nat at x y r n
    change r = Nat.add x y at join
    change x = (0 : Nat) at discard
    change y = Nat.succ n at hy
    rw [discard] at join
    exact join.trans ((Nat.zero_add y).trans hy))

/-- An existential witness cannot be replaced by an arbitrarily chosen term. -/
theorem noArbitraryExistentialWitness :
    Not (Provable [.ex Examples.nat (atom (.var .here))]
      (atom (Examples.numeral (G := []) 0))) := by
  intro d
  have h := resourceSoundness d countedInterpretation Examples.emptyEnv (2 : Nat)
  rw [interpContextSingleton countedInterpretation _ Examples.emptyEnv] at h
  have input : interp countedInterpretation
      (.ex Examples.nat (atom (.var .here))) Examples.emptyEnv (2 : Nat) :=
    .intro (1 : Nat) rfl
  have impossible : (2 : Nat) = 1 := h input
  contradiction

/-- Generalizing an assumption that depends on the eigenvariable is invalid. -/
theorem noDependentGeneralization :
    Not (Provable [atom (Examples.numeral (G := []) 0)]
      (.all Examples.nat (atom (.var .here)))) := by
  intro d
  have h := resourceSoundness d countedInterpretation Examples.emptyEnv (1 : Nat)
  rw [interpContextSingleton countedInterpretation _ Examples.emptyEnv] at h
  have impossible : (1 : Nat) = 2 := h rfl (1 : Nat)
  contradiction

/-- Constants exist only at base 0. Base 1 can remain uninhabited. -/
def sparseSignature : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0

def sparseTerms : Model sparseSignature where
  types := {
    base := fun n => match n with | 0 => Unit | _ + 1 => Empty
    constructor := fun _ _ => Unit }
  constant := fun _ _ => ()

def emptyDomainInterpretation : ResourceInterpretation sparseSignature (.base 0) where
  terms := sparseTerms
  resources := Lucifer.tokens.toPartial.asResource
  observe := fun _ => Lucifer.tokens.toPartial.asResource.asAlgebra.val 0

/-- No hidden inhabitance axiom licenses witness-free existential introduction. -/
theorem noWitnessFreeExistence :
    Not (Provable (S := sparseSignature) (p := .base 0) (G := [])
      [.all (.base 1) .one] (.ex (.base 1) .one)) := by
  intro d
  let env : Environment sparseTerms [] := fun v => nomatch v
  have h := resourceSoundness d emptyDomainInterpretation env (0 : Nat)
  rw [interpContextSingleton emptyDomainInterpretation _ env] at h
  have input : interp emptyDomainInterpretation (.all (.base 1) .one) env (0 : Nat) :=
    fun v => nomatch v
  let .intro v _ := h input
  exact Empty.elim v

end Lucifer.HigherOrder.Quantified
