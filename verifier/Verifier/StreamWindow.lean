import Verifier.SessionElimination

/-! The C adapter limits output to the latest read, which may be shorter
than the allocation. The session theorem uses a stronger discipline.
Each request names exactly the suffix not yet accepted. -/
namespace Gnosis.Verifier.Stream.Copy

open Gnosis.Language

inductive Window where
  | empty
  | live (valid offset : Nat)
  | stopped

def window (valid offset : Nat) := if offset = valid then Window.empty else .live valid offset

inductive Allowed (cap : Nat) : Window -> StreamCall -> Window -> Prop where
  | allocateOk : Allowed cap .empty (allocate cap 1) .empty
  | failed : Allowed cap .empty (allocate cap (-1)) .empty
  | free {s} : Allowed cap s release .empty
  | openFile {i fd} : Allowed cap .empty (Copy.openFile i fd) .empty
  | close {s fd code} : Allowed cap s (closeFile fd code) s
  | report {s i} : Allowed cap s (Copy.report i) s
  | eof {fd r} : r <= 0 -> Allowed cap .empty (receive cap fd r) .empty
  | read {fd n} : 0 < n -> n <= cap ->
      Allowed cap .empty (receive cap fd (Int64.ofNat n)) (.live n 0)
  | write {n off k} : n <= cap -> off < n -> 0 < k -> k <= n - off ->
      Allowed cap (.live n off) (send off (n-off) (Int64.ofNat k)) (window n (off+k))
  | stop {n off r} : n <= cap -> off < n -> r <= 0 ->
      Allowed cap (.live n off) (send off (n-off) r) .stopped

def Safe (cap : Nat) (w : Window) : Calls -> Prop
  | [] => True
  | op :: cs => exists t, Allowed cap w op t /\ Safe cap t cs

variable {cap off n idx : Nat} {i fd : Int32} {cs tail : Calls} {bs out pending : Data}
  {r : Result} {w : Window}

theorem Safe.prefix (cs : Calls) (ok : Safe cap w (cs ++ tail)) : Safe cap w cs := by
  induction cs generalizing w with
  | nil => trivial
  | cons c cs ih =>
    let .intro t (.intro op rest) := ok
    exact .intro t (.intro op (ih rest))

private def finish (b : Bool) : Window := if b then .stopped else .empty
private def remainder (bs : Data) : Window := if bs = [] then .empty else .stopped

private theorem Protocol.Drains.safe (d : Protocol.Drains off bs cs tail out pending)
    (size : off + bs.length <= cap) (next : Safe cap (remainder pending) tail) :
    Safe cap (window (off + bs.length) off) cs := by
  induction d using Protocol.drainInduction with
  | done => simpa [window, remainder] using next
  | @stop off bytes tail r pos bad =>
    have ne : Not (bytes = []) := by intro eq; subst bytes; contradiction
    simp only [remainder, ne, ite_false] at next
    rw [window, ite_eq_right (by omega)]
    exact .intro _ (.intro (by simpa using
      (Allowed.stop (off := off) size (by omega) bad)) (.intro _ (.intro .report next)))
  | @step off k bytes cs tail out pending pos le _ ih =>
    rw [window, ite_eq_right (by omega)]
    have len : off+k+(bytes.drop k).length = off+bytes.length := by
      rw [List.length_drop]; omega
    have rest := ih (by omega) next
    rw [len] at rest
    exact .intro _ (.intro (by simpa using
      (Allowed.write (off := off) size (by omega) pos (by simpa using le))) rest)

private theorem Protocol.Reading.safe (h : Protocol.Reading cap i fd cs tail r)
    (next : Safe cap (finish r.stopped) tail) : Safe cap .empty cs := by
  induction h using Protocol.readInduction with
  | eof => exact .intro _ (.intro (.eof (by decide)) next)
  | error => exact .intro _ (.intro (.eof (by decide)) (.intro _ (.intro .report next)))
  | abort pos le nonempty drain =>
    have rest := drain.safe (by simpa using le) (by rw [remainder, ite_eq_right nonempty]; exact next)
    exact .intro _ (.intro (.read pos le) (by simpa [window, Nat.ne_of_lt pos] using rest))
  | more pos le drain _ ih =>
    have rest := drain.safe (by simpa using le) (ih next)
    exact .intro _ (.intro (.read pos le) (by simpa [window, Nat.ne_of_lt pos] using rest))

private theorem Protocol.Single.safe (h : Protocol.Single cap idx cs tail r)
    (next : Safe cap (finish r.stopped) tail) : Safe cap .empty cs := by
  induction h using Protocol.inputCases with
  | stdin reads => exact reads.safe next
  | missing => exact .intro _ (.intro .openFile (.intro _ (.intro .report next)))
  | file _ _ reads =>
    exact .intro _ (.intro .openFile (reads.safe (.intro _ (.intro .close next))))
  | closeError _ _ reads =>
    exact .intro _ (.intro .openFile
      (reads.safe (.intro _ (.intro .close (.intro _ (.intro .report next))))))

private theorem Protocol.Sequence.safe (h : Protocol.Sequence cap idx n cs tail r)
    (next : Safe cap (finish r.stopped) tail) : Safe cap .empty cs := by
  induction h using Protocol.inputsInduction with
  | done => exact next
  | stop input _ => exact input.safe next
  | next input running _ ih => exact input.safe (by rw [running]; exact ih next)

theorem Protocol.Admitted.safe (h : Protocol.Admitted cap n cs r) : Safe cap .empty cs := by
  induction h using Protocol.sessionCases with
  | noMemory => exact .intro _ (.intro .failed (.intro _ (.intro .report trivial)))
  | stdin _ inputs | files _ inputs =>
    exact .intro _ (.intro .allocateOk (inputs.safe (.intro _ (.intro .free trivial))))

theorem Session.safe (h : Session cap n cs r) : Safe cap .empty cs :=
  Protocol.Admitted.safe h.proves

end Gnosis.Verifier.Stream.Copy
