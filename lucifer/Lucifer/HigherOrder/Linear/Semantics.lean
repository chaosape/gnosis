import Lucifer.HigherOrder.Linear.Syntax
import Lucifer.HigherOrder.ConversionSoundness
import Lucifer.Labelled.Semantics
import Lucifer.Semantics.ResourceAlgebra

namespace Lucifer.HigherOrder.Linear

/-- Atomic terms denote stable resource predicates through their values.
    The distinguished observation type is independent of memory layouts. -/
structure ResourceInterpretation (S : Signature) (p : Ty S.arity) where
  terms : Model.{0} S
  resources : ResourceModel
  observe : terms.types.interp p -> resources.StablePred

def ResourceInterpretation.atomVal {S p G} (M : ResourceInterpretation S p)
    (env : Environment M.terms G) : Atom S p G -> M.resources.StablePred :=
  Quotient.lift (fun t => M.observe (eval M.terms t env))
    (fun _ _ h => congrArg M.observe (h.sound M.terms env))

def ResourceInterpretation.interp {S p G} (M : ResourceInterpretation S p)
    (A : Formula S p G) (env : Environment M.terms G) : M.resources.StablePred :=
  Labelled.interp M.resources.asAlgebra (M.atomVal env) A

def ResourceInterpretation.context {S p G} (M : ResourceInterpretation S p)
    (V : Context S p G) (env : Environment M.terms G) : M.resources.StablePred :=
  Labelled.context M.resources.asAlgebra (M.atomVal env) V

def ResourceInterpretation.Valid {S p G} (M : ResourceInterpretation S p)
    (V : Context S p G) (A : Formula S p G) : Prop :=
  forall env r, (M.context V env).val r -> (M.interp A env).val r

theorem interpAtom {S p G} (M : ResourceInterpretation S p) (t : Term S G p)
    (env : Environment M.terms G) : M.interp (atom t) env = M.observe (eval M.terms t env) := rfl

theorem interpTensor {S p G} (M : ResourceInterpretation S p) (A B : Formula S p G)
    (env : Environment M.terms G) : (M.interp (.tensor A B) env).val =
      M.resources.pcm.star (M.interp A env).val (M.interp B env).val := rfl

theorem interpLolli {S p G} (M : ResourceInterpretation S p) (A B : Formula S p G)
    (env : Environment M.terms G) : (M.interp (.lolli A B) env).val =
      M.resources.pcm.wand (M.interp A env).val (M.interp B env).val := rfl

theorem atomValSubstitution {S p G D} (M : ResourceInterpretation S p) (sigma : Substitution S G D)
    (a : Atom S p G) (env : Environment M.terms D) :
    M.atomVal env (substituteAtom sigma a) = M.atomVal (fun v => eval M.terms (sigma v) env) a := by
  induction a using Quotient.inductionOn with
  | _ t => exact congrArg M.observe (evalSubst M.terms t sigma env)

theorem interpSubstitution {S p G D} (M : ResourceInterpretation S p) (sigma : Substitution S G D)
    (A : Formula S p G) (env : Environment M.terms D) :
    M.interp (substituteFormula sigma A) env = M.interp A (fun v => eval M.terms (sigma v) env) := by
  unfold ResourceInterpretation.interp substituteFormula
  apply Eq.trans (Labelled.interpSubst M.resources.asAlgebra (M.atomVal env)
    (fun a => .atom (substituteAtom sigma a)) A)
  apply congrArg (fun val : Atom S p G -> M.resources.asAlgebra.Carrier =>
    Labelled.interp M.resources.asAlgebra val A)
  funext a
  exact atomValSubstitution M sigma a env

theorem resourceSoundness {S p G m} {V : Context S p G} {A} (proof : Derives m V A)
    (M : ResourceInterpretation S p) : M.Valid V A := by
  intro env r h
  exact Labelled.algebraSoundness proof M.resources.asAlgebra (M.atomVal env) r h

end Lucifer.HigherOrder.Linear
