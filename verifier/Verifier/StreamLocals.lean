import Language.ProgramValues
import Verifier.ProgramEmbedding

/-! A local is selected by its nearest name. The resolved index names
one occurrence in a scoped environment, even when names repeat. -/
namespace Gnosis.Verifier.Stream.Local
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Language.ProgramMachine
open Gnosis.Libraries Gnosis.Libraries.Object

def Read (env : EvalEnv) (x : String) (v : Value) :=
  exists i, lookupIndex (env.locals.map Prod.fst) x = some i /\
    ApiEmbedding.quoted ProgramMachine.program evalSlot
      (evalCode (rExprCode (.var i)) (envCode env.locals) (valueCode v))

def Write (env : EvalEnv) (x : String) (v : Value) (out : EvalEnv) :=
  exists i, lookupIndex (env.locals.map Prod.fst) x = some i /\
    ApiEmbedding.quoted ProgramMachine.program envUpdateSlot
      (pack4Data (envCode env.locals) (natCode i) (valueCode v) (envCode out.locals))

private theorem absent (xs : ProgramEnv) (x : String) (v : Value)
    (miss : lookupIndex (xs.map Prod.fst) x = none) :
    xs.find? (fun entry => entry.1 == x) = none /\ EvalEnv.assign.go x v xs = none := by
  induction xs with
  | nil => exact .intro rfl rfl
  | cons a xs ih =>
    cases eq : a.1 == x <;> simp [lookupIndex, eq] at miss
    simp [List.find?, EvalEnv.assign.go, eq, (ih miss).1, (ih miss).2]

theorem read_iff (env : EvalEnv) (x : String) (v : Value) :
    Read env x v <-> env.lookup? x = some v := by
  cases found : lookupIndex (env.locals.map Prod.fst) x with
  | none => simp [Read, found, EvalEnv.lookup?, (absent _ _ v found).1]
  | some i =>
    simp only [Read, found, Option.some.injEq, exists_eq_left', ApiEmbedding.quoted_iff,
      Api.adequate]
    change EvalAt (.var i) (envCode env.locals) (valueCode v) <-> _
    rw [evalVar, namedLookup env x i found]
    constructor
    . intro h
      let .intro w (.intro ok eq) := h
      rw [value_injective eq, ok]
    . intro ok; exact .intro v (.intro ok rfl)

theorem write_iff (env : EvalEnv) (x : String) (v : Value) (out : EvalEnv) :
    Write env x v out <-> env.assign x v = some out := by
  cases found : lookupIndex (env.locals.map Prod.fst) x with
  | none => simp [Write, found, EvalEnv.assign, (absent _ _ v found).2]
  | some i =>
    simp only [Write, found, Option.some.injEq, exists_eq_left', ApiEmbedding.quoted_iff,
      Api.adequate]
    change Update (envCode env.locals) i (valueCode v) (envCode out.locals) <-> _
    rw [namedUpdate env x i found]
    constructor
    . intro h
      let .intro w (.intro ok eq) := h
      rw [env_injective eq, ok]
    . intro ok; exact .intro out (.intro ok rfl)

end Gnosis.Verifier.Stream.Local
