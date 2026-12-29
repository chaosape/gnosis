import Verifier.SessionLogic
import Verifier.StreamInduction

/-! Closed data at the boundary between the stream protocol and R.
An edge describes the local side conditions of one constructor. It
carries no evidence for any of the recursive premises. -/
namespace Gnosis.Verifier.Stream.Copy.Protocol

inductive Node where
  | drain (off : Nat) (bs : Data) (cs tail : Calls) (out pending : Data)
  | reads (cap : Nat) (i fd : Int32) (cs tail : Calls) (r : Result)
  | input (cap i : Nat) (cs tail : Calls) (r : Result)
  | inputs (cap i n : Nat) (cs tail : Calls) (r : Result)
  | session (cap n : Nat) (cs : Calls) (r : Result)

def Node.layer : Node -> Layer
  | .drain .. => .drain
  | .reads .. => .reads
  | .input .. => .input
  | .inputs .. => .inputs
  | .session .. => .session

def Node.claim : Node -> Prop
  | .drain off bs cs tail out pending => Drain off bs cs tail out pending
  | .reads cap i fd cs tail r => Reads cap i fd cs tail r
  | .input cap i cs tail r => Input cap i cs tail r
  | .inputs cap i n cs tail r => Inputs cap i n cs tail r
  | .session cap n cs r => Session cap n cs r

def Node.result : Node -> Result
  | .drain _ bs _ _ out pending =>
    {received := bs, accepted := out, pending,
     failed := !pending.isEmpty, stopped := !pending.isEmpty}
  | .reads _ _ _ _ _ r | .input _ _ _ _ r | .inputs _ _ _ _ _ r | .session _ _ _ r => r

def origin := Node.drain 0 [] [] [] [] []

inductive Base : Bool -> Node -> Prop where
  | done (off tail) : Base false (.drain off [] tail tail [] [])
  | stop {off : Nat} {bs : Data} {tail : Calls} {r : Int64} :
      bs.length > 0 -> r <= 0 ->
      Base true (.drain off bs (send off bs.length r :: report 0 :: tail) tail [] bs)
  | eof (cap i fd tail) : Base false (.reads cap i fd (receive cap fd 0 :: tail) tail {})
  | doneInputs (cap i tail) : Base false (.inputs cap i 0 tail tail {})

inductive Next : Bool -> Node -> Node -> Prop where
  | step {off k : Nat} {bs : Data} {cs tail out pending} :
      0 < k -> k <= bs.length ->
      Next false (.drain off bs (send off bs.length (Int64.ofNat k) :: cs) tail
        (bs.take k ++ out) pending) (.drain (off+k) (bs.drop k) cs tail out pending)
  | error (cap i fd tail) : Next true
      (.reads cap i fd (receive cap fd (-1) :: report i :: tail) tail {failed := true}) origin
  | abort {cap i fd} {bs : Data} {cs tail out pending} :
      0 < bs.length -> bs.length <= cap -> Not (pending = []) ->
      Next false (.reads cap i fd (receive cap fd (Int64.ofNat bs.length) :: cs) tail
        {received := bs, accepted := out, pending, failed := true, stopped := true})
        (.drain 0 bs cs tail out pending)
  | stdin {cap cs tail r} : Next false (.input cap 0 cs tail r) (.reads cap 0 0 cs tail r)
  | missing {cap i : Nat} (tail) : 0 < i -> Next true
      (.input cap i (openFile (Int32.ofNat i) (-1) :: report (Int32.ofNat i) :: tail) tail
        {failed := true}) origin
  | file {cap i : Nat} {cs tail r} {fd : Int32} : 0 < i -> 0 <= fd ->
      Next false (.input cap i (openFile (Int32.ofNat i) fd :: cs) tail r)
        (.reads cap (Int32.ofNat i) fd cs (closeFile fd 0 :: tail) r)
  | closeError {cap i : Nat} {cs tail r} {fd : Int32} : 0 < i -> 0 <= fd ->
      Next true (.input cap i (openFile (Int32.ofNat i) fd :: cs) tail r.fault)
        (.reads cap (Int32.ofNat i) fd cs (closeFile fd (-1) :: report (Int32.ofNat i) :: tail) r)
  | stop {cap i n cs tail r} : r.stopped = true ->
      Next false (.inputs cap i (n+1) cs tail r) (.input cap i cs tail r)
  | noMemory (cap count) : Next true
      (.session cap count [allocate cap (-1), report 0] {failed := true}) origin
  | initial {cap count cs r} : count = 0 ->
      Next false (.session cap count (allocate cap 1 :: cs) r) (.inputs cap 0 1 cs [release] r)
  | files {cap count cs r} : count > 0 ->
      Next false (.session cap count (allocate cap 1 :: cs) r) (.inputs cap 1 count cs [release] r)

inductive Join : Node -> Node -> Node -> Prop where
  | more {cap i fd} {bs : Data} {cs mid tail out r} :
      0 < bs.length -> bs.length <= cap ->
      Join (.reads cap i fd (receive cap fd (Int64.ofNat bs.length) :: cs) tail (r.push bs out))
        (.drain 0 bs cs mid out []) (.reads cap i fd mid tail r)
  | next {cap i n cs mid tail a b} : a.stopped = false ->
      Join (.inputs cap i (n+1) cs tail (a.thenDo b)) (.input cap i cs mid a)
        (.inputs cap (i+1) n mid tail b)

structure Stable (P : Node -> Prop) : Prop where
  empty : forall {a}, Base false a -> P a
  blocked : forall {a}, Base true a -> P a
  emit : forall {a b}, Next false a b -> P b -> P a
  fault : forall {a b}, Next true a b -> P b -> P a
  join : forall {a b c}, Join a b c -> P b -> P c -> P a

theorem claimStable : Stable Node.claim where
  empty e := by
    cases e with
    | done => exact Drain.done _ _
    | eof => exact Reads.eof _
    | doneInputs => exact Inputs.done _ _
  blocked e := by cases e with | stop pos bad => exact Drain.stop pos bad
  emit e h := by
    cases e with
    | step pos le => exact Drain.step pos le h
    | abort pos le ne => exact Reads.abort pos le ne h
    | stdin => exact Input.stdin h
    | file pos ok => exact Input.file pos ok h
    | stop bad => exact Inputs.stop h bad
    | initial z => exact Session.stdin z h
    | files pos => exact Session.files pos h
  fault e h := by
    cases e with
    | error => exact Reads.error _
    | missing _ pos => exact Input.missing _ pos
    | closeError pos ok => exact Input.closeError pos ok h
    | noMemory => exact Session.noMemory
  join e h k := by
    cases e with
    | more pos le => exact Reads.more pos le h k
    | next keep => exact Inputs.next h keep k

theorem resultStable {P : Result -> Prop} (c : Closed P) : Stable (fun a => P a.result) where
  empty e := by cases e <;> exact c.empty
  blocked e := by
    cases e with
    | @stop _ bs _ _ pos _ =>
      cases bs with
      | nil => cases pos
      | cons => exact c.blocked _
  emit e h := by
    cases e with
    | @step _ k bs _ _ _ _ _ _ =>
      have step := c.emit _ (bs.take k) h
      simp only [Node.result, Result.push, List.take_append_drop] at step
      exact step
    | @abort _ _ _ _ _ _ _ pending _ _ ne =>
      cases pending with
      | nil => exact False.elim (ne rfl)
      | cons => exact h
    | stdin | file | stop | initial | files => exact h
  fault e h := by cases e <;> exact c.fault _ h
  join e h k := by
    cases e with
    | more => exact c.join _ _ h k rfl
    | next keep => exact c.join _ _ h k keep

end Gnosis.Verifier.Stream.Copy.Protocol
