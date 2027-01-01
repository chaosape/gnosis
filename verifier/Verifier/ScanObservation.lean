import Verifier.ScanTransfers

/-! A scan observes every byte returned by every read. Even when the
read counts alone are ambiguous, the byte calls determine the data. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory.Channel (view)
open Statement.IO

variable {s t : Device} {id limit : Nat} {i : Input} {cs : Calls}
  {xs : List UInt8} {err : Bool}

theorem Reads.reflect (trace : Reads i cs xs err)
    (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult} {rest : Calls}
    (run : Statement.IO.Runs limit s t ty a env (cs ++ rest) z rest) :
    view id t.history = [] /\ received t.history = received s.history ++ xs /\
      accepted t.history = accepted s.history := by
  let .intro used (.intro eq steps) := ((Statement.IO.path ..).mp run).2
  rw [<- List.append_cancel_right eq] at steps
  exact trace.observed same handle steps

theorem Canonical.ofPath (i : Input) (run : Api.Path (Statement.IO.Step limit) s cs t) :
    Canonical i cs := by
  intro v hit neg
  induction run with
  | nil => cases hit
  | cons step _ ih =>
    cases List.mem_cons.mp hit with
    | inr later => exact ih later
    | inl eq =>
      cases step with
      | buffer h => cases h <;> cases eq
      | observe | send => cases eq
      | receive _ small _ _ fits status _ =>
        have val := congrArg StreamCall.result eq
        have code := Value.i64.inj val
        subst v
        rcases status.nonpositive (Nat.lt_of_le_of_lt fits small) (Int64.le_of_lt neg) with zero | bad
        . rw [zero] at neg
          contradiction
        . exact bad.2

/-- The error-code condition is necessary and sufficient for a live
buffer. EOF requires no additional condition. -/
theorem Reads.possible (trace : Reads i cs xs err)
    (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    (ready : Ready s id i.capacity) (limit : Nat) :
    (exists t, Api.Path (Statement.IO.Step limit) s cs t) <->
      (err = true -> Canonical i cs) := by
  constructor
  . intro h _
    let .intro _ steps := h
    exact Canonical.ofPath i steps
  . intro codes
    let .intro t (.intro steps _) := trace.replay (limit := limit) codes same handle ready
    exact .intro t steps

end Gnosis.Verifier.Stream.Scan
