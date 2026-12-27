import Logic.HigherOrder.Nominal.Conversion
import Logic.HigherOrder.Linear.Syntax
import Logic.Semantics.ResourceAlgebra

namespace Logic.HigherOrder.Nominal

/-- Supported simple-type domains with stable observations in a resource model.
    Quantification over arrows ranges over supported functions only. -/
structure ResourceInterpretation (S : Signature) (p : Ty S.arity) where
  terms : Model.{0} S
  resources : ResourceModel
  observe : (terms.types.interp p).Carrier -> resources.StablePred

def ResourceInterpretation.atomVal {S p G} (M : ResourceInterpretation S p)
    (env : Environment M.terms G) : Linear.Atom S p G -> M.resources.StablePred :=
  Quotient.lift (fun t => M.observe (eval M.terms t env))
    (fun _ _ h => congrArg M.observe (conversionSound h M.terms env))

theorem atomValSubstitution {S p G D} (M : ResourceInterpretation S p)
    (sigma : Substitution S G D) (a : Linear.Atom S p G) (env : Environment M.terms D) :
    M.atomVal env (Linear.substituteAtom sigma a) =
      M.atomVal (substituteEnvironment M.terms sigma env) a := by
  induction a using Quotient.inductionOn with
  | _ t => exact congrArg M.observe (evalSubst M.terms t sigma env)

end Logic.HigherOrder.Nominal
