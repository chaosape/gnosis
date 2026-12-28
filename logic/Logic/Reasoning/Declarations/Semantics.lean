import Logic.Reasoning.Declarations.Expansion
import Logic.Reasoning.Model

/-! Evaluation of expanded data definitions in an arbitrary R model.

The agreement condition is the mathematical interface between named calls and
their expanded bodies.  It mentions evaluation only, never derivability,
independence from cut theorems is therefore structural. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}
variable {definitions : DefinitionSignature S signature}

/-- A semantic interpretation of every proposed data-function name. -/
structure DataInterpretation (model : KripkeModel S signature)
    (definitions : DefinitionSignature S signature) where
  interpret : (name : Fin definitions.dataCount) ->
    ((i : Fin (definitions.dataArguments name).length) ->
      model.Carrier ((definitions.dataArguments name)[i])) ->
    model.Carrier (definitions.dataResult name)

namespace DataExpr

variable {model : KripkeModel S signature} {V : List S}

/-- Evaluate a data expression using named function interpretations. -/
def eval (interpretation : DataInterpretation model definitions)
    (environment : Env model V) {sort : S}
    (expression : DataExpr definitions V sort) : model.Carrier sort :=
  match expression with
  | @Logic.Reasoning.DataExpr.term _ _ _ _ _ value =>
      Term.eval environment value
  | @Logic.Reasoning.DataExpr.call _ _ _ _ name arguments =>
      interpretation.interpret name
        (fun i => eval interpretation environment (arguments i))

/-- Agreement between an expanded table and named interpretations.  It is
explicitly quantified over external scopes and argument terms. -/
def TableAgrees (interpretation : DataInterpretation model definitions)
    (table : DataTable (signature := signature) definitions) : Prop :=
  forall (name : Fin definitions.dataCount)
    (body : Term signature (definitions.dataArguments name)
      (definitions.dataResult name)),
    table name = some body ->
      forall {W : List S} (environment : Env model W)
        (arguments : (i : Fin (definitions.dataArguments name).length) ->
          Term signature W (definitions.dataArguments name)[i]),
        Term.eval environment (Term.subst
            (argumentSub (definitions.dataArguments name) arguments) body) =
          interpretation.interpret name
            (fun i => Term.eval environment (arguments i))

/-- Expanding every earlier call preserves evaluation. -/
theorem expand_preserves_eval
    (interpretation : DataInterpretation model definitions)
    (table : DataTable (signature := signature) definitions)
    (agrees : TableAgrees interpretation table)
    (environment : Env model V) {sort : S}
    (expression : DataExpr definitions V sort)
    (term : Term signature V sort)
    (success : expression.expand table = .ok term) :
    Term.eval environment term =
      eval interpretation environment expression := by
  induction expression with
  | term value =>
      simp only [expand] at success
      simp only [Except.ok.injEq] at success
      subst term
      rfl
  | call name arguments induction =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand table) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases tableResult : table name with
          | none =>
              rw [tableResult] at success
              cases success
          | some body =>
              rw [tableResult] at success
              simp only [Except.ok.injEq] at success
              subst term
              simp only [eval]
              rw [agrees name body tableResult environment results]
              congr 1
              funext i
              exact induction i (results i)
                (sequenceFin_extract _ results argumentsResult i)

end DataExpr

end Logic.Reasoning
