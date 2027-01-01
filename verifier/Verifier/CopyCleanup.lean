import Verifier.TransferLayout
import Verifier.CopyConservation

/-! A byte choice can change the contents of a buffer but cannot
change its lifetime or capacity. No other buffer is left live on a
compatible copy run, including an interrupted one. -/
namespace Gnosis.Verifier.Stream.Copy.Buffer
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory
open Statement.IO

export Statement.IO (layout updateLayout)

variable {cap n : Nat} {s t u : Device} {cs : Calls} {e : StreamCall} {r : Result}

private theorem stepLayout (step : Action cap s e t) :
    layout t.heap = updateLayout (layout s.heap) e := by
  rcases step with io | same
  . exact Statement.IO.stepLayout io
  . rw [same.1]
    rcases same.2 with opening | closing | report
    . let .intro _ (.intro _ eq) := opening
      rw [eq]; rfl
    . let .intro _ (.intro _ eq) := closing
      rw [eq]; rfl
    . let .intro _ eq := report
      rw [eq]; rfl

theorem pathLayout (run : Api.Path (Action cap) s cs t) :
    layout t.heap = cs.foldl updateLayout (layout s.heap) := by
  induction run with
  | nil => rfl
  | cons action _ ih => rw [ih, stepLayout action]; rfl

theorem released (trace : Session cap n cs r) (pos : 0 < cap) (small : cap < 2^63)
    {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult} {rest : Calls}
    (run : Runs cap {} t ty a env (cs ++ rest) z rest) :
    t.heap = [] \/ t.heap = [none] := by
  let .intro used (.intro eq steps) := (((agreement cap).exact ..).mp run).2
  rw [<- List.append_cancel_right eq] at steps
  let .intro u (.intro witness (.intro final _)) := replay trace pos small (fun _ => Canonical.ofPath steps)
  have same := (pathLayout steps).trans (pathLayout witness).symm
  have len : t.heap.length = u.heap.length := by simpa [layout] using congrArg List.length same
  rcases final with empty | retired
  . exact .inl (List.length_eq_zero_iff.mp (by rw [len, empty]; rfl))
  . let .intro x value := List.length_eq_one_iff.mp (show t.heap.length = 1 by rw [len, retired]; rfl)
    rw [retired, value] at same
    cases x with
    | none => exact .inr value
    | some => cases same

/-- A session witness with exactly its specified bytes, plus cleanup
and conservation for every compatible input. The universal part also
covers statements with a nonempty unused suffix. -/
structure Guarantee (p : Program) (cap n : Nat) (cs : Calls) (r : Result) : Prop where
  realizes : exists t, Checked p cap n cs r t
  allRuns : forall t ty a env z rest, Runs cap {} t ty a env (cs ++ rest) z rest ->
    (t.heap = [] \/ t.heap = [none]) /\
    (exists xs : Data, xs.length = r.pending.length /\
      accepted t.history ++ xs = received t.history) /\
    (r.failed = false -> accepted t.history = received t.history)

theorem guarantee {p : Program} {contract : Specification}
    (v : VerifiedContract p contract) (bound : n < contract.limit)
    (trace : Session contract.capacity n cs r) (codes : r.stopped = true -> Canonical cs) :
    Guarantee p contract.capacity n cs r := by
  refine .mk (v.transfers bound trace codes) ?_
  intro t ty a env z rest run
  have all := preserves trace v.safeSizes.2.1 run
  refine .intro (released trace v.safeSizes.1 v.safeSizes.2.1 run) (.intro all.1 ?_)
  exact success (v.copy bound trace) v.safeSizes.2.1 run

end Gnosis.Verifier.Stream.Copy.Buffer
