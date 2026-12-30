import Verifier.EnvironmentSession

/-! Every session can be played one call at a time with its exact byte
observations. A partial write hands the suffix to the next state. -/
namespace Gnosis.Verifier.Stream.Copy.Environment
open Gnosis.Language

variable {cap i n off : Nat} {src : InputRef} {cs tail : Calls}
  {a b r : Result} {bs out pending : Data}

private def destination (src : InputRef) (pending : Data) :=
  if pending = [] then State.reading src else finish src true

private def emitted (out pending : Data) (b : Result) : Result :=
  if pending = [] then b.push [] out
  else {accepted := out, pending, failed := true, stopped := true}

private theorem write (h : Drain off bs cs tail out pending)
    (rest : Complete cap (destination src pending) tail b) :
    Complete cap (flush src off bs) cs (emitted out pending b) := by
  induction h with
  | done => exact rest
  | @stop off bs tail r pos bad =>
    cases bs with
    | nil => contradiction
    | cons x xs =>
      exact (rest.prepend Step.report).prepend (Step.blocked (b := x) (bs := xs) bad)
  | @step off k bs cs tail out pending pos le _ ih =>
    cases bs with
    | nil => simp at le; omega
    | cons x xs =>
      have proof := (ih rest).prepend (Step.sent (b := x) (bs := xs) pos le)
      cases pending <;>
        simpa [Effect.apply, emitted, Result.push, List.append_assoc, flush] using proof

private def combine (a b : Result) := if a.stopped then a else a.thenDo b

private theorem read (h : Reads cap src.index src.fd cs tail a)
    (rest : Complete cap (finish src a.stopped) tail b) :
    Complete cap (.reading src) cs (combine a b) := by
  induction h with
  | eof => exact rest.prepend Step.eof
  | error => exact (rest.prepend Step.report).prepend Step.error
  | @abort bs cs tail out pending pos le ne drain =>
    cases bs with
    | nil => contradiction
    | cons x xs =>
      have stopped := write (src := src) (cap := cap) (b := b) drain (by
        rw [destination, ite_eq_right ne]
        exact rest)
      have proof := stopped.prepend (Step.chunk le)
      simpa [Effect.apply, emitted, ne, Result.push, combine] using proof
  | @more bs cs mid tail out r pos le drain _ ih =>
    cases bs with
    | nil => contradiction
    | cons x xs =>
      have proof := (write (src := src) drain (ih rest)).prepend (Step.chunk le)
      cases stop : r.stopped <;>
        simpa [Effect.apply, emitted, combine, Result.push, Result.thenDo, stop, List.append_assoc] using proof

private theorem stopFailed {idx fd} (h : Reads cap idx fd cs tail a)
    (stop : a.stopped = true) : a.failed = true := by
  induction h with
  | eof | error => contradiction
  | abort => rfl
  | more _ _ _ _ ih => exact ih stop

private theorem file (h : Input cap (i+1) cs tail a)
    (rest : Complete cap (files (i+1) (if a.stopped then 0 else n)) tail b) :
    Complete cap (.opening i n) cs (combine a b) := by
  cases h with
  | missing => exact (rest.prepend Step.report).prepend Step.missing
  | @file _ _ _ r fd _ valid reads =>
    exact (read (src := .file i n fd) reads (rest.prepend Step.closed)).prepend (Step.opened valid)
  | @closeError _ _ _ r fd _ valid reads =>
    have proof := (read (src := .file i n fd) reads
      ((rest.prepend Step.report).prepend Step.closeError)).prepend (Step.opened valid)
    have eq : combine r b.fault = combine r.fault b := by
      cases stop : r.stopped with
      | false => simp [combine, Result.fault, Result.thenDo, stop, Result.push]
      | true =>
        have failed := stopFailed reads stop
        cases r
        simp [combine, Result.fault] at stop failed |-
        simp [stop, failed]
    rw [<- eq]
    exact proof

private theorem releaseBuffer : Complete cap .freeing [release] {} :=
  .intro [.mk release .skip] (.intro (.cons .free .nil) (.intro rfl rfl))

private theorem sequence (h : Inputs cap (i+1) n cs [release] r) :
    Complete cap (files i n) cs r := by
  induction n generalizing i cs r with
  | zero => cases h; exact releaseBuffer
  | succ n ih =>
    cases h with
    | stop one stop =>
      have proof := file (n := n) (b := {}) one (by rw [stop]; exact releaseBuffer)
      simpa [combine, stop, files] using proof
    | next one running later =>
      have proof := file (n := n) one (by rw [running]; exact ih later)
      simpa [combine, running, files] using proof

private theorem standard (h : Inputs cap 0 1 cs [release] r) :
    Complete cap (.reading .stdin) cs r := by
  cases h with
  | stop one stop =>
    cases one with
    | stdin reads =>
      have proof := read (src := .stdin) reads releaseBuffer
      simpa [combine, stop] using proof
    | missing _ pos | file pos | closeError pos => contradiction
  | next one running later =>
    cases later
    cases one with
    | stdin reads =>
      have proof := read (src := .stdin) reads releaseBuffer
      simpa [combine, running] using proof
    | missing _ pos | file pos | closeError pos => contradiction

theorem complete (h : Session cap n cs r) : Complete cap (.start n) cs r := by
  cases h with
  | noMemory =>
    exact .intro [Event.mk (allocate cap (-1)) .skip, Event.mk (report 0) .fault]
      (.intro (.cons .failed (.cons .report .nil)) (.intro rfl rfl))
  | stdin eq path => subst n; exact (standard path).prepend Step.stdin
  | files pos path =>
    cases n with
    | zero => contradiction
    | succ => exact (sequence (i := 0) path).prepend Step.paths

theorem exact : Complete cap (.start n) cs r <-> Session cap n cs r :=
  .intro Complete.session complete

end Gnosis.Verifier.Stream.Copy.Environment
