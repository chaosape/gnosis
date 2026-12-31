import Verifier.ScanTransfers

/-! A scan observes every byte returned by every read. Even when the
read counts alone are ambiguous, the byte calls determine the data. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory.Channel (view)
open Statement.IO

variable {s t : Device} {id limit : Nat} {i : Input} {cs : Calls}
  {xs : List UInt8} {err : Bool}

private theorem allLoads (handle : id < 2^63) (bytes : List UInt8) (off : Nat)
    (size : off + bytes.length < 2^63)
    (count : ((view id s.history).drop off).length = bytes.length)
    (run : Api.Path (Statement.IO.Step limit) s
      (loads (Int64.ofNat id) off bytes ++ cs) t) :
    (view id s.history).drop off = bytes /\ Api.Path (Statement.IO.Step limit) s cs t := by
  induction bytes generalizing off with
  | nil => exact .intro (List.length_eq_zero_iff.mp count) run
  | cons b bs ih =>
    rw [List.length_cons] at count size
    cases run with
    | cons head rest =>
      have io : Statement.IO.Step limit s (byte id off b) _ := head
      have same := (io.byte handle (by omega)).1
      rw [same] at rest
      let .intro lt eq := List.getElem?_eq_some_iff.mp (io.byteValue handle (by omega))
      rw [List.length_drop] at count
      let .intro tail next := ih (off+1) (by omega) (by rw [List.length_drop]; omega) rest
      exact .intro (by rw [List.drop_eq_getElem_cons lt, tail, eq]) next

private theorem finish {v : Int64} (zero : v.toInt.toNat = 0) (same : i.handle = Int64.ofNat id)
    (handle : id < 2^63) (run : Api.Path (Statement.IO.Step limit) s [i.reply v] t) :
    view id t.history = [] /\ received t.history = received s.history ++ [] /\
      accepted t.history = accepted s.history := by
  cases run with
  | cons first last =>
    cases last
    simp only [Input.reply, same] at first
    have io : Statement.IO.Step limit s (input i.fd id i.capacity v) t := first
    have empty := List.length_eq_zero_iff.mp ((io.validLength handle i.small).trans zero)
    let .intro bs (.intro hist _) := io.read handle i.small
    have val : bs = [] := by simpa [hist, view] using empty
    exact .intro empty (by simp [hist, val, received, accepted])

theorem Reads.observed (trace : Reads i cs xs err)
    (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    (run : Api.Path (Statement.IO.Step limit) s cs t) :
    view id t.history = [] /\ received t.history = received s.history ++ xs /\
      accepted t.history = accepted s.history := by
  induction trace generalizing s with
  | eof => exact finish rfl same handle run
  | @error v neg =>
    rw [Int64.lt_iff_toInt_lt] at neg
    exact finish (Int.toNat_of_nonpos (Int.le_of_lt neg)) same handle run
  | @more bs cs xs err _ fit _ ih =>
    cases run with
    | cons first rest =>
      simp only [Input.reply, same] at first rest
      have io : Statement.IO.Step limit s (input i.fd id i.capacity (Int64.ofNat bs.length)) _ :=
        first
      have size := Nat.lt_of_le_of_lt fit i.small
      have len := io.validLength handle i.small
      rw [Int64.toInt_ofNat_of_lt size, Int.toNat_natCast] at len
      let .intro data path := allLoads handle bs 0 (by simpa using size) (by simpa using len) rest
      let .intro empty (.intro read write) := ih path
      let .intro actual (.intro log _) := io.read handle i.small
      have eq : actual = bs := by simpa [log, view] using data
      exact .intro empty (by simp [read, write, log, eq, received, accepted])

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
