import Libraries.Lexical
import Verifier.ExpressionQuotation

/-! Agreement for lexical selection in the SL statement family.
Names, values and environments are decoded from arbitrary result trees. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object

def store (env : EvalEnv) := envCode env.locals

theorem store_inj {x y : EvalEnv} : store x = store y <-> x = y :=
  .intro env_injective (congrArg _)

private theorem nameEq (x y : String) : stringCode x = stringCode y <-> x = y :=
  .intro name_injective (congrArg _)

theorem read (env : EvalEnv) (x v : Data) :
    Lexical.Read (store env) x v <->
      exists y w, x = stringCode y /\ v = valueCode w /\ Local.Read env y w := by
  simp only [Local.read_iff, EvalEnv.lookup?, store]
  cases env with
  | mk xs =>
    induction xs with
    | nil => simp [envCode, Lexical.readNil]
    | cons a xs ih =>
      cases a with
      | mk name value =>
        rw [envCode, Lexical.readCons, ih]
        constructor
        . intro h
          rcases h with here | later
          . exact .intro name (.intro value (.intro here.1 (.intro here.2 (by simp))))
          let .intro y (.intro w (.intro eq (.intro val found))) := later.2
          rw [eq, nameEq] at later
          exact .intro y (.intro w (.intro eq (.intro val
            (by simpa [List.find?, beq_eq_false_iff_ne.mpr (Ne.symm later.1)] using found))))
        . intro h
          let .intro y (.intro w (.intro eq (.intro val found))) := h
          by_cases same : y = name
          . subst y
            simp at found
            exact .inl (.intro eq (by rw [val, found]))
          . refine .inr (.intro (by rw [eq, nameEq]; exact same) ?_)
            exact .intro y (.intro w (.intro eq (.intro val
              (by simpa [List.find?, beq_eq_false_iff_ne.mpr (Ne.symm same)] using found))))

private theorem update (xs : ProgramEnv) (x : String) (v : Value) (out : Data) :
    Lexical.Write (envCode xs) (stringCode x) (valueCode v) out <->
      exists ys, out = envCode ys /\ EvalEnv.assign.go x v xs = some ys := by
  induction xs generalizing out with
  | nil => simp [envCode, Lexical.writeNil, EvalEnv.assign.go]
  | cons a xs ih =>
    cases a with
    | mk name value =>
      rw [envCode, Lexical.writeCons, nameEq]
      by_cases same : x = name
      . subst name
        simp [EvalEnv.assign.go, envCode]
      . simp only [same, false_and, false_or, not_false_eq_true, true_and, ih,
          EvalEnv.assign.go, beq_iff_eq, Ne.symm same, ite_false]
        cases eq : EvalEnv.assign.go x v xs <;> simp [envCode]

theorem write (env : EvalEnv) (x : String) (v : Value) (out : Data) :
    Lexical.Write (store env) (stringCode x) (valueCode v) out <->
      exists next, out = store next /\ env.assign x v = some next := by
  rw [store, update]
  cases eq : EvalEnv.assign.go x v env.locals <;> simp [EvalEnv.assign, eq, store]

end Gnosis.Verifier.Stream.Statement
