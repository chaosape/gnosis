import Verifier.StreamWorkflow

/-! Nonvacuity. Construct a successful session for every byte string
and every finite list of files. The universal result in Verified.sound
also applies to every other admissible chunking and failure pattern. -/

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

def copied (bs : Data) : Result := { received := bs, accepted := bs }

variable {cap : Nat}

/-- Prepend any successful byte prefix to an existing R path.
The terminal segment and its exact calls are retained, even on error. -/
theorem Protocol.Reading.prepend {i fd : Int32} {cs tail r}
    (h : Protocol.Reading cap i fd cs tail r) (pos : 0 < cap) (input : Data) :
    exists before, Protocol.Reading cap i fd (before ++ cs) tail (r.push input input) := by
  induction input with
  | nil => exact .intro [] h
  | cons b bs ih =>
    let .intro before later := ih
    have one : Protocol.Drains 0 [b] (send 0 1 1 :: (before ++ cs)) (before ++ cs) [b] [] :=
      (Protocol.Next.step (off := 0) (bs := [b]) (k := 1) (out := []) (by decide) (by simp)).proves
        (Protocol.Base.done 1 _).proves
    have step := (Protocol.Join.more (bs := [b]) (i := i) (fd := fd) (mid := before ++ cs)
      (r := r.push bs bs) (by simp) pos).proves one later
    refine .intro (receive cap fd 1 :: send 0 1 1 :: before) ?_
    exact step

theorem Protocol.Reading.cover (pos : 0 < cap) (i fd : Int32) (input : Data) (tail : Calls) :
    exists cs, Protocol.Reading cap i fd cs tail (copied input) := by
  have eof : Protocol.Reading cap i fd (receive cap fd 0 :: tail) tail {} :=
    (Protocol.Base.eof _ _ _ _).proves
  let .intro before run := eof.prepend pos input
  refine .intro (before ++ receive cap fd 0 :: tail) ?_
  simpa only [copied, Result.push, List.append_nil] using run

theorem Protocol.Sequence.cover (pos : 0 < cap) (files : List Data) (i : Nat)
    (start : 0 < i) (tail : Calls) :
    exists cs, Protocol.Sequence cap i files.length cs tail (copied files.flatten) := by
  induction files generalizing i with
  | nil => exact .intro tail (Protocol.Base.doneInputs cap i tail).proves
  | cons bs files ih =>
    let .intro mid later := ih (i+1) (Nat.succ_pos _)
    let .intro cs reads := Protocol.Reading.cover pos (Int32.ofNat i) 3 bs (closeFile 3 0 :: mid)
    have file := (Protocol.Next.file (fd := 3) (tail := mid) start (by decide)).proves reads
    have join := (Protocol.Join.next (a := copied bs) rfl).proves file later
    exact .intro _ join

theorem Protocol.stdin (pos : 0 < cap) (bytes : Data) :
    exists cs, Protocol.Admitted cap 0 cs (copied bytes) := by
  let .intro cs reads := Protocol.Reading.cover pos 0 0 bytes [release]
  have path := (Protocol.Join.next (a := copied bytes) rfl).proves (Protocol.Next.stdin.proves reads)
    (Protocol.Base.doneInputs cap 1 [release]).proves
  have inputs : Protocol.Sequence cap 0 1 cs [release] (copied bytes) := by
    simpa only [copied, Result.thenDo, Result.push, List.append_nil, Bool.false_or] using path
  exact .intro _ ((Protocol.Next.initial rfl).proves inputs)

theorem Protocol.files (pos : 0 < cap) (files : List Data) (nonempty : 0 < files.length) :
    exists cs, Protocol.Admitted cap files.length cs (copied files.flatten) := by
  let .intro cs inputs := Protocol.Sequence.cover pos files 1 (by decide) [release]
  exact .intro _ ((Protocol.Next.files nonempty).proves inputs)

theorem Reads.cover (pos : 0 < cap) (i fd : Int32) (input : Data) (tail : Calls) :
    exists cs, Reads cap i fd cs tail (copied input) := by
  let .intro cs h := Protocol.Reading.cover pos i fd input tail
  exact .intro cs h.claim

theorem Inputs.cover (pos : 0 < cap) (files : List Data) (i : Nat)
    (start : 0 < i) (tail : Calls) :
    exists cs, Inputs cap i files.length cs tail (copied files.flatten) := by
  let .intro cs h := Protocol.Sequence.cover pos files i start tail
  exact .intro cs h.claim

def interrupted (before pending : Data) : Result :=
  {received := before ++ pending, accepted := before, pending, failed := true, stopped := true}

def refused (cap : Nat) (pending : Data) (reply : Int64) : Calls :=
  [receive cap 0 (Int64.ofNat pending.length), send 0 pending.length reply, report 0, release]

/-- A real failure after any finite number of accepted bytes. The last
read is nonempty and the writer returns zero or a negative reply. -/
theorem Protocol.refusal (before pending : Data) (nonempty : 0 < pending.length)
    (fits : pending.length <= cap) (reply : Int64) (bad : reply <= 0) :
    exists xs, Protocol.Admitted cap 0 (allocate cap 1 :: (xs ++ refused cap pending reply))
      (interrupted before pending) := by
  have d : Protocol.Drains 0 pending [send 0 pending.length reply, report 0, release]
      [release] [] pending :=
    (Protocol.Base.stop nonempty bad).proves
  have endRead : Protocol.Reading cap 0 0 (refused cap pending reply) [release]
      {received := pending, pending, failed := true, stopped := true} :=
    (Protocol.Next.abort nonempty fits (by intro eq; simp [eq] at nonempty)).proves d
  let .intro xs read := endRead.prepend (Nat.lt_of_lt_of_le nonempty fits) before
  have full : Protocol.Reading cap 0 0 (xs ++ refused cap pending reply) [release]
      (interrupted before pending) := by
    simpa only [interrupted, Result.push, List.append_nil] using read
  have input := Protocol.Next.stdin.proves full
  have stop := (Protocol.Next.stop (n := 0) (r := interrupted before pending) rfl).proves input
  exact .intro xs ((Protocol.Next.initial rfl).proves stop)

variable {source : Program} {contract : Specification}

theorem VerifiedContract.stdin (v : VerifiedContract source contract) (bytes : Data) :
    exists cs, Session contract.capacity 0 cs (copied bytes) /\ Executes source 0 cs 0 := by
  let .intro cs h := Protocol.stdin v.safeSizes.1 bytes
  exact .intro cs (.intro h.claim (v.execution _ _ _ (by decide) h).sound)

theorem VerifiedContract.files (v : VerifiedContract source contract) (files : List Data)
    (nonempty : 0 < files.length) (count : files.length < contract.limit) :
    exists cs, Session contract.capacity files.length cs (copied files.flatten) /\
      Executes source files.length cs 0 := by
  let .intro cs h := Protocol.files v.safeSizes.1 files nonempty
  exact .intro cs (.intro h.claim
    (v.execution _ _ _ (Nat.lt_of_lt_of_le count v.safeSizes.2.2.2) h).sound)

end Gnosis.Verifier.Stream.Copy
