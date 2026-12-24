import Lucifer.HigherOrder.Nominal.Inductive.Functor
import Lucifer.HigherOrder.Nominal.Inductive.Supported
import Lucifer.HigherOrder.Nominal.Equational.LinearSoundness

namespace Lucifer.HigherOrder.Nominal.Inductive
variable {S : Signature} {N K G : List (Ty S.arity)}

theorem parameterLegal (M : ScopedModel S N) (env : Environment M.toModel K) :
    Equational.World.Legal M (parameterWorld K) env := by
  refine .intro ?_ (fun _ mem => nomatch mem)
  induction K with
  | nil => trivial
  | cons s K ih => exact ih env.2

theorem Entails.sound {P Q : Scoped.Formula S N K} (pq : Entails P Q) (M : Scoped.Model S N) :
    Included M (Scoped.interp M P) (Scoped.interp M Q) := by
  intro env r input
  apply Equational.soundness pq M env (parameterLegal M.toScopedModel env) r
  rw [Scoped.interpContextSingleton]
  exact input

/-- A syntactically proved induction step is valid for the supported least
    interpretation. The invariant is an object formula with formal arguments;
    its closure condition is a derivation, not an assumed semantic theorem. -/
theorem Body.invariantSound (A : Body S N K K) (I : Scoped.Formula S N K)
    (step : Entails (A.fill I) I) (M : Scoped.SupportedModel S N) :
    Included M.forget (fun env => ((A.least M).toFun env).predicate.toFun) (Scoped.interp M.forget I) := by
  have result := A.leastInduction M (M.formula I) (by
    intro env r h
    simp only [M.agreement] at h
    have unfolded := (A.interpFill M.forget I env).symm
    rw [unfolded] at h
    rw [M.agreement]
    exact step.sound M.forget env r h)
  simpa only [M.agreement] using result

/-- Finite unfolding stages live in the existing object syntax, so their
    cuts can be reduced without assuming an induction cut theorem. -/
def Body.approximation (A : Body S N K K) : Nat -> Scoped.Formula S N K
  | 0 => .zero
  | n + 1 => A.fill (A.approximation n)

theorem Body.approximationStep (A : Body S N K K) (n : Nat) :
    Entails (A.approximation n) (A.approximation (n + 1)) := by
  induction n with
  | zero => exact .zeroL
  | succ n ih => exact A.monotone ih

/-- The recursion measure is unfolding depth, independent of invariant size.
    This proves the finite principal reduction, not unrestricted mu cuts. -/
theorem Body.approximationInduction (A : Body S N K K) (I : Scoped.Formula S N K)
    (step : Entails (A.fill I) I) (n : Nat) : Entails (A.approximation n) I := by
  induction n with
  | zero => exact .zeroL
  | succ n ih => exact (A.monotone ih).trans step

theorem Body.approximationUse (A : Body S N K K) (I : Scoped.Formula S N K)
    (step : Entails (A.fill I) I) (n : Nat) (w : Equational.World S N G) (args : Substitution S K G)
    {V D : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (producer : Equational.Provable w V (Scoped.substituteFormula args (A.approximation n)))
    (consumer : Equational.Provable w (Scoped.substituteFormula args I :: D) C) :
    Equational.CutFree w (V ++ D) C := by
  have mapped := instantiateProof (A.approximationInduction I step n) w args
  have intermediate := Equational.cutAdmissible (Equational.cutElimination producer) mapped
  simp only [List.map_nil, List.append_nil] at intermediate
  exact Equational.cutAdmissible intermediate (Equational.cutElimination consumer)

theorem Body.approximationBelowLeast (A : Body S N K K) (M : Scoped.SupportedModel S N) (n : Nat) :
    Included M.forget (Scoped.interp M.forget (A.approximation n))
      (fun env => ((A.least M).toFun env).predicate.toFun) := by
  induction n with
  | zero => exact fun _ _ h => h.elim
  | succ n ih =>
    intro env r h
    change Scoped.interp M.forget (A.fill _) env r at h
    rw [A.interpFill] at h
    have mapped := A.interpMonotone M.forget ih env r h
    rw [<- A.operatorAgreement, A.leastFixed] at mapped
    exact mapped

end Lucifer.HigherOrder.Nominal.Inductive
