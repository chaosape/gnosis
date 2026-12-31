import Verifier.CopyTransfers

/-! A reply count does not determine an input byte. Prove conservation
for every compatible execution, including executions with different
bytes from the witness supplied by the session. -/
namespace Gnosis.Verifier.Stream.Copy.Buffer
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory.Channel (view)
open Statement.IO

variable {cap n off : Nat} {s t u : Device} {e : StreamCall} {cs tail : Calls}
  {bs out pending : Data} {i fd : Int32} {r : Result}

private theorem transfer (step : Action cap s e t) (other : Not (Control e)) :
    Statement.IO.Step cap s e t :=
  step.elim id (fun h => False.elim (other h.2))

private theorem administrative (step : Action cap s e t) (admin : Control e) : t = s := by
  rcases step with io | same
  . rcases admin with h | h | h
    . let .intro _ (.intro _ eq) := h
      subst e
      cases io with | buffer h => cases h
    . let .intro _ (.intro _ eq) := h
      subst e
      cases io with | buffer h => cases h
    . let .intro _ eq := h
      subst e
      cases io with | buffer h => cases h
  . exact same.1

private theorem startEnd (step : Action cap s e t)
    (op : e.op = .newBuffer \/ e.op = .freeBuffer) : t.history = s.history := by
  rcases step with io | same
  . cases io with
    | buffer => rfl
    | receive | observe | send => cases op <;> contradiction
  . rw [same.1]

private def Aligned (s : Device) := accepted s.history = received s.history

private def Remainder (s : Device) (n : Nat) :=
  exists xs : Data, xs.length = n /\ accepted s.history ++ xs = received s.history

private theorem Remainder.empty (h : Remainder s 0) : Aligned s := by
  let .intro xs (.intro size eq) := h
  rw [List.length_eq_zero_iff.mp size, List.append_nil] at eq
  exact eq

private theorem Aligned.done (h : Aligned s) : Remainder s 0 :=
  .intro [] (.intro rfl ((List.append_nil _).trans h))

private def AtOffset (s : Device) (off n : Nat) :=
  let bytes := (view 1 s.history).drop off
  bytes.length = n /\ accepted s.history ++ bytes = received s.history

private theorem receivedChunk {code : Int64}
    (step : Action cap s (receive cap fd code) t) (small : cap < 2^63) (h : Aligned s) :
    AtOffset t 0 code.toInt.toNat := by
  have io : Statement.IO.Step cap s (input fd 1 cap code) t :=
    transfer step (by simp [Control, input, openFile, closeFile, report])
  let .intro xs (.intro log _) := io.read (by decide) small
  exact .intro (by simpa using io.validLength (by decide) small)
    (by simp [log, view, accepted, received, show accepted s.history = _ from h])

private theorem drained {v : Int64}
    (step : Action cap s (send off n v) t) (small : off+n < 2^63)
    (h : AtOffset s off n) :
    AtOffset t (off + v.toInt.toNat) (n - v.toInt.toNat) := by
  have io : Statement.IO.Step cap s (output 1 1 off n v) t :=
    transfer step (by simp [Control, output, openFile, closeFile, report])
  let .intro xs (.intro hit (.intro _ (.intro _ (.intro le eq)))) := io.write (by decide) (by omega) (by omega)
  subst t
  let .intro size balance := h
  simp only [AtOffset, accepted, received, view, <- List.drop_drop, List.length_drop, hit.2.1,
    List.take_take, Nat.min_eq_left le, List.append_assoc, List.take_append_drop]
  exact .intro (by simpa [List.length_drop] using congrArg (fun n => n - v.toInt.toNat) size)
    balance

private theorem drainAll (d : Drain off bs cs tail out pending) (small : off + bs.length < 2^63)
    (h : AtOffset s off bs.length) (run : Api.Path (Action cap) s cs t) :
    exists u, Api.Path (Action cap) u tail t /\ Remainder u pending.length := by
  induction d generalizing s with
  | done => exact .intro _ (.intro run (.intro _ h))
  | @stop off bs tail v _ bad =>
    cases run with
    | cons step rest =>
      have same := drained step small h
      have zero : v.toInt.toNat = 0 := by
        rw [Int64.le_iff_toInt_le] at bad
        exact Int.toNat_of_nonpos bad
      rw [zero, Nat.add_zero, Nat.sub_zero] at same
      cases rest with
      | cons diag later =>
        rw [administrative diag (.inr (.inr (.intro _ rfl)))] at later
        exact .intro _ (.intro later (.intro _ same))
  | @step off k bs cs tail out pending pos le _ ih =>
    cases run with
    | cons step rest =>
      have next := drained step small h
      rw [Int64.toInt_ofNat_of_lt (by omega), Int.toNat_natCast, <- List.length_drop] at next
      exact ih (by rw [List.length_drop]; omega) next rest

private def Balanced (s : Device) (r : Result) :=
  Remainder s r.pending.length /\ (r.stopped = false -> Aligned s)

private theorem endRead {v : Int64} (step : Action cap s (receive cap fd v) t)
    (small : cap < 2^63) (h : Aligned s) (zero : v.toInt.toNat = 0) : Aligned t := by
  have atEnd := receivedChunk step small h
  rw [zero] at atEnd
  exact Remainder.empty (.intro _ atEnd)

private theorem chunkAll (step : Action cap s (receive cap fd (Int64.ofNat bs.length)) u)
    (small : cap < 2^63) (h : Aligned s) (fits : bs.length <= cap)
    (d : Drain 0 bs cs tail out pending) (run : Api.Path (Action cap) u cs t) :
    exists w, Api.Path (Action cap) w tail t /\ Remainder w pending.length := by
  have first := receivedChunk step small h
  rw [Int64.toInt_ofNat_of_lt (by omega), Int.toNat_natCast] at first
  exact drainAll d (by omega) first run

private theorem readsAll (trace : Reads cap i fd cs tail r) (small : cap < 2^63)
    (h : Aligned s) (run : Api.Path (Action cap) s cs t) :
    exists u, Api.Path (Action cap) u tail t /\ Balanced u r := by
  induction trace generalizing s with
  | eof =>
    cases run with
    | cons step rest =>
      have eq := endRead step small h rfl
      exact .intro _ (.intro rest (.intro eq.done (fun _ => eq)))
  | error =>
    cases run with
    | cons step rest =>
      have eq := endRead step small h rfl
      cases rest with
      | cons diag later =>
        rw [administrative diag (.inr (.inr (.intro _ rfl)))] at later
        exact .intro _ (.intro later (.intro eq.done (fun _ => eq)))
  | abort _ fits _ d =>
    cases run with
    | cons step rest =>
      let .intro u (.intro path left) := chunkAll step small h fits d rest
      exact .intro _ (.intro path (.intro left (by simp)))
  | more _ fits d _ ih =>
    cases run with
    | cons step rest =>
      let .intro u (.intro path left) := chunkAll step small h fits d rest
      exact ih left.empty path

private theorem inputAll (trace : Input cap off cs tail r) (small : cap < 2^63)
    (h : Aligned s) (run : Api.Path (Action cap) s cs t) :
    exists u, Api.Path (Action cap) u tail t /\ Balanced u r := by
  cases trace with
  | stdin trace => exact readsAll trace small h run
  | missing =>
    cases run with
    | cons openStep rest =>
      rw [administrative openStep (.inl (.intro _ (.intro _ rfl)))] at rest
      cases rest with
      | cons diag later =>
        rw [administrative diag (.inr (.inr (.intro _ rfl)))] at later
        exact .intro _ (.intro later (.intro h.done (fun _ => h)))
  | file _ _ trace | closeError _ _ trace =>
    cases run with
    | cons openStep rest =>
      rw [administrative openStep (.inl (.intro _ (.intro _ rfl)))] at rest
      let .intro u (.intro path eq) := readsAll trace small h rest
      cases path with
      | cons closeStep later =>
        rw [administrative closeStep (.inr (.inl (.intro _ (.intro _ rfl))))] at later
        first
        | exact .intro _ (.intro later eq)
        | cases later with
          | cons diag final =>
            rw [administrative diag (.inr (.inr (.intro _ rfl)))] at final
            exact .intro _ (.intro final eq)

private theorem inputsAll (trace : Inputs cap off n cs tail r) (small : cap < 2^63)
    (h : Aligned s) (run : Api.Path (Action cap) s cs t) :
    exists u, Api.Path (Action cap) u tail t /\ Balanced u r := by
  induction trace generalizing s with
  | done => exact .intro _ (.intro run (.intro h.done (fun _ => h)))
  | stop trace _ => exact inputAll trace small h run
  | next one more _ ih =>
    let .intro u (.intro path eq) := inputAll one small h run
    exact ih (eq.2 more) path

private theorem allSessions (trace : Session cap n cs r) (small : cap < 2^63)
    (run : Api.Path (Action cap) {} cs t) : Balanced t r := by
  cases trace with
  | noMemory =>
    cases run with
    | cons alloc rest =>
      cases rest with
      | cons diag final =>
        cases final
        have h := startEnd alloc (.inl rfl)
        have eq : Aligned t := by
          unfold Aligned
          rw [administrative diag (.inr (.inr (.intro _ rfl))), h]
          rfl
        exact .intro eq.done (fun _ => eq)
  | stdin _ trace | files _ trace =>
    cases run with
    | cons alloc rest =>
      let .intro u (.intro path eq) := inputsAll trace small
        (by unfold Aligned; rw [startEnd alloc (.inl rfl)]; rfl) rest
      cases path with
      | cons free last =>
        cases last
        unfold Balanced Remainder Aligned
        rw [startEnd free (.inr rfl)]
        exact eq

/-- Universal safety, even when the reply counts allow many possible
input histories. There is no assumption about the final log. -/
theorem preserves (trace : Session cap n cs r) (small : cap < 2^63)
    {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult} {rest : Calls}
    (run : Runs cap {} t ty a env (cs ++ rest) z rest) :
    (exists xs : Data, xs.length = r.pending.length /\
      accepted t.history ++ xs = received t.history) /\
    (r.stopped = false -> accepted t.history = received t.history) := by
  let .intro used (.intro eq steps) := (((agreement cap).exact ..).mp run).2
  rw [<- List.append_cancel_right eq] at steps
  exact allSessions trace small steps

/-- On success, all received bytes were accepted in exactly their
original order. Failures can leave only an unsent suffix. -/
theorem success {p : Program} (ok : Copied p cap n cs r) (small : cap < 2^63)
    {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult}
    {rest : Calls} (run : Runs cap {} t ty a env (cs ++ rest) z rest) (good : r.failed = false) :
    accepted t.history = received t.history := by
  have all := preserves ok.protocol.claim small run
  apply all.2
  cases eq : r.stopped with
  | false => rfl
  | true => exact absurd (ok.failedOnStop eq) (by simp [good])

theorem Canonical.ofPath (run : Api.Path (Action cap) s cs t) : Canonical cs := by
  intro off n v hit bad
  induction run with
  | nil => cases hit
  | cons step _ ih =>
    cases List.mem_cons.mp hit with
    | inr later => exact ih later
    | inl eq =>
      rw [<- eq] at step
      have io := transfer step (by simp [Control, send, openFile, closeFile, report])
      generalize call : send off n v = e at io
      cases io with
      | buffer h => cases h <;> cases call
      | observe | receive => cases call
      | send _ _ small _ le status _ =>
        have code := Value.i64.inj (congrArg StreamCall.result call)
        rw [show v = _ from code] at bad |-
        exact status.nonpositive (Nat.lt_of_le_of_lt le small) bad

/-- This exact boundary retains the older session definition, including
its noncanonical errors, without accepting those errors as POSIX calls. -/
theorem possible (trace : Session cap n cs r) (pos : 0 < cap) (small : cap < 2^63) :
    (exists t, Api.Path (Action cap) {} cs t) <->
      (r.stopped = true -> Canonical cs) := by
  constructor
  . intro h _
    let .intro _ run := h
    exact Canonical.ofPath run
  . intro codes
    let .intro t (.intro path _) := replay trace pos small codes
    exact .intro t path

end Gnosis.Verifier.Stream.Copy.Buffer
