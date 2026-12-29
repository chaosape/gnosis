import Language.ProgramMachine
import Language.Interpreter

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)

def Lookup (env : Data) (i : Nat) (value : Data) :=
  Api.Holds ProgramMachine.program envLookupSlot (pack3Data env (natCode i) value)

def Update (env : Data) (i : Nat) (value result : Data) :=
  Api.Holds ProgramMachine.program envUpdateSlot (pack4Data env (natCode i) value result)

private theorem lookup_rule (xs idx v : Data) :
    Api.Holds ProgramMachine.program envLookupSlot (pack3Data xs idx v) <->
      (exists k tail, idx = .leaf /\ xs = envBind k v tail) \/
      exists j k head tail, xs = envBind k head tail /\ idx = .fork .leaf j /\
        Api.Holds ProgramMachine.program envLookupSlot (pack3Data tail j v) := by
  conv => lhs; unfold Api.Holds; rw [program_envLookupSlot]
  simp [envLookupBody, exists5, exists7, Run.choice, Run.existsValue, Run.test, Run.pair,
    Run.invoke, Api.Expr.get, Services.pack3, Services.pair, Services.cons, Services.fork,
    Services.leaf, Api.bind, single, v0, v1, v2, v3, v4, v5, v6, v7,
    pack3Data, envBind, and_assoc]

theorem update_rule (xs idx v out : Data) :
    Api.Holds ProgramMachine.program envUpdateSlot (pack4Data xs idx v out) <->
      (exists k head tail, idx = .leaf /\ xs = envBind k head tail /\
        out = envBind k v tail) \/
      exists j k head tail ys, idx = .fork .leaf j /\ xs = envBind k head tail /\
        out = envBind k head ys /\
        Api.Holds ProgramMachine.program envUpdateSlot (pack4Data tail j v ys) := by
  conv => lhs; unfold Api.Holds; rw [program_envUpdateSlot]
  simp [envUpdateBody, exists7, exists9, Run.choice, Run.existsValue, Run.test, Run.pair,
    Run.invoke, Api.Expr.get, Services.pack4, Services.pair, Services.cons, Services.fork,
    Services.leaf, Api.bind, single, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
    pack4Data, envBind, and_assoc]

theorem lookup_iff (xs : ProgramEnv) (i : Nat) (v : Data) :
    Lookup (envCode xs) i v <->
      exists kv, xs[i]? = some kv /\ v = valueCode kv.2 := by
  induction xs generalizing i with
  | nil => rw [Lookup, lookup_rule]; simp [envCode, envBind]
  | cons x xs ih =>
    cases x with
    | mk k a =>
      rw [Lookup, lookup_rule]
      cases i with
      | zero => simp [envCode, envBind, natCode, and_assoc, eq_comm]
      | succ i =>
        simp [envCode, envBind, natCode, and_assoc, -Prod.exists]
        exact ih i

theorem update_iff (xs : ProgramEnv) (i : Nat) (v : Value) (out : Data) :
    Update (envCode xs) i (valueCode v) out <->
      exists kv, xs[i]? = some kv /\ out = envCode (xs.set i (kv.1, v)) := by
  induction xs generalizing i out with
  | nil => rw [Update, update_rule]; simp [envCode, envBind]
  | cons x xs ih =>
    cases x with
    | mk k a =>
      rw [Update, update_rule]
      cases i with
      | zero => simp [envCode, envBind, natCode, and_assoc]
      | succ i =>
        simp [envCode, envBind, natCode, and_assoc, -Prod.exists]
        constructor
        . intro h
          let .intro ys (.intro eq rest) := h
          let .intro kv (.intro hit same) := (ih i ys).mp rest
          subst ys
          exact .intro kv (.intro hit eq)
        . intro h
          let .intro kv (.intro hit eq) := h
          exact .intro _ (.intro eq ((ih i _).mpr (.intro kv (.intro hit rfl))))

private theorem position (xs : ProgramEnv) (name : String) (i : Nat)
    (hit : lookupIndex (xs.map Prod.fst) name = some i) :
    exists x, xs[i]? = some (name, x) /\
      xs.find? (fun pair => pair.1 == name) = some (name, x) /\
      forall v, EvalEnv.assign.go name v xs = some (xs.set i (name, v)) := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    by_cases same : x.1 = name
    . simp [lookupIndex, same] at hit
      subst i
      exact .intro x.2 (by simp [List.find?, EvalEnv.assign.go, same]; rw [<- same])
    . have ne := beq_eq_false_iff_ne.mpr same
      simp [lookupIndex, ne, Option.map_eq_some_iff] at hit
      let .intro j (.intro eq idx) := hit
      subst i
      let .intro v (.intro atIndex (.intro found changed)) := ih j eq
      exact .intro v (by simp [List.find?, EvalEnv.assign.go, ne, atIndex, found, changed])

/-- Resolution selects the same occurrence as the named interpreter.
No uniqueness condition is needed, even for shadowed bindings. -/
theorem namedLookup (env : EvalEnv) (name : String) (i : Nat)
    (hit : lookupIndex (env.locals.map Prod.fst) name = some i) (d : Data) :
    Lookup (envCode env.locals) i d <->
      exists v, env.lookup? name = some v /\ d = valueCode v := by
  let .intro v (.intro get (.intro found _)) := position env.locals name i hit
  rw [lookup_iff]
  simp [EvalEnv.lookup?, found, get, -Prod.exists]

theorem namedUpdate (env : EvalEnv) (name : String) (i : Nat)
    (hit : lookupIndex (env.locals.map Prod.fst) name = some i) (v : Value) (d : Data) :
    Update (envCode env.locals) i (valueCode v) d <->
      exists env', env.assign name v = some env' /\ d = envCode env'.locals := by
  let .intro old (.intro get (.intro _ changed)) := position env.locals name i hit
  rw [update_iff]
  simp [EvalEnv.assign, changed, get, -Prod.exists]

end Gnosis.Language.ProgramMachine
