import Verifier.FiniteControl

/-! A universal return condition allows divergence. Separately, a
client can require actual executions of reviewed scripts. Both the
interpreter and the service must consume the entire script. -/
namespace Gnosis.Verifier.Stream.Statement.Finite
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object

variable {S : Type} [DecidableEq S] {moves : Moves S}
  {step : S -> StreamCall -> S -> Prop} {s t : S} {cs : Calls}

def path (moves : Moves S) (finish : S) (s : S) : Calls -> Bool
  | [] => decide (s = finish)
  | e :: rest => (moves s e.op e.args).any fun r =>
    decide (r.1 = e.result) && path moves finish r.2 rest

theorem path_iff (service : Exact moves step) :
    path moves t s cs = true <-> Api.Path step s cs t := by
  induction cs generalizing s with
  | nil =>
    rw [path, decide_eq_true_eq]
    exact .intro (by intro eq; subst t; exact .nil _) (by intro h; cases h; rfl)
  | cons e rest ih =>
    cases e with
    | mk op xs v =>
      rw [path, List.any_eq_true]
      constructor
      . intro ok
        let .intro pair (.intro hit good) := ok
        cases pair with
        | mk y u =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at good
          have eq := good.1
          subst y
          exact .cons ((service.replies ..).mp hit) (ih.mp good.2)
      . intro h
        cases h with
        | @cons _ u _ _ _ move tail =>
          exact .intro (v,u) (.intro ((service.replies ..).mpr move)
            (Bool.and_eq_true_iff.mpr (.intro (decide_eq_true rfl) (ih.mpr tail))))

structure Scenario (S : Type) where
  args : List Value
  calls : Calls
  result : Value
  finish : S

def Scenario.check (moves : Moves S) (p : Program) (s : S) (fuel : Nat) (row : Scenario S) :=
  path moves row.finish s row.calls &&
    match executeWithFuel p row.args {} fuel row.calls with
    | (.returned v,last) => decide (v = row.result) && last.remainingCalls.isEmpty
    | _ => false

variable {inv : S -> Prop} {post : Value -> S -> Prop} {p : Program}
    {R : Api.Slots} {theory : Api.Program R} {slot : ApiEmbedding.Label R}
    {state : S -> Data} {row : Scenario S} {n : Nat}

theorem Scenario.witness (service : Exact moves step) (model : Agreement theory slot state step)
    (entry : EntrySafe step inv p row.args s post) (ok : row.check moves p s n = true) :
    Api.Path step s row.calls row.finish /\
    executeWithFuel p row.args {} n row.calls = (.returned row.result, {}) /\
    WithEffects theory slot (state s) (state row.finish) entry.fn.result entry.fn.body
      (parameters entry.fn row.args) row.calls (.returned row.result) [] := by
  unfold check at ok
  have legal := (path_iff service).mp (Bool.and_eq_true_iff.mp ok).1
  refine .intro legal ?_
  have report := entry.execution model n row.calls
  cases run : executeWithFuel p row.args {} n row.calls with
  | mk out last =>
    rw [run] at ok report
    cases out with
    | failed => simp at ok
    | returned v =>
      let .intro used (.intro rest (.intro split (.intro frame all))) := report
      subst last
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
      have same := ok.2.1
      have empty := ok.2.2
      subst rest v
      rw [List.append_nil] at split
      subst used
      exact .intro rfl (all _ legal).2.2

end Gnosis.Verifier.Stream.Statement.Finite
