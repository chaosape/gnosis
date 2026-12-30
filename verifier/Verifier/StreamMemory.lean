import Verifier.SessionElimination
import Verifier.StreamTransfer
import Language.MemoryAllocator

/-! SL queries authorize the projected memory and stdout operations.
The operation relates two finite contexts. It is not an entailment
from one mutable configuration to the next. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language
open Gnosis.Language.ProgramMachine.Linear (Context Atom)
open Gnosis.Libraries.Memory
open Gnosis.Libraries.Object (natCode)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified (CutFree)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Gnosis.Libraries.Object (unarySubstitution)

abbrev Check := Context -> Context -> Atom -> Prop

def allocAction (cap : Nat) (h : Heap) (op : Allocator.Request) (t : Heap)
    (reply : Allocator.Reply) : Atom :=
  Source.call Allocator.theory.equations Allocator.stepSlot
    (unarySubstitution (Gnosis.Libraries.Object.quote (args (natCode cap)
      (Allocator.heap h) (Allocator.request op) (Allocator.answer t reply))))

def outputAction (cap : Nat) (h : Heap) (p : Address) (n : Nat)
    (a : Data) (r : Int64) (b : Data) : Atom :=
  Source.call Output.theory.equations Output.sendSlot
    (unarySubstitution (Gnosis.Libraries.Object.quote (Output.packet (natCode cap)
      (Allocator.heap h) (Allocator.address p) (natCode n) (ApiCode.state (Memory.sink a))
      (ApiCode.int64 r) (ApiCode.state (Memory.sink b)))))

abbrev Store := Gnosis.Libraries.Memory.Bytes

/-- The two lists at each endpoint are received and accepted histories.
A control call cannot substitute for a successful transfer. -/
inductive Access (cap : Nat) (q : Check) :
    Calls -> Heap -> Data -> Data -> Calls -> Heap -> Data -> Data -> Prop where
  | control {op args v cs h a b} : Control op args v ->
      Access cap q (.mk op args v :: cs) h a b cs h a b
  | alloc {cs t} :
      q (Memory.streams [] []) (Memory.streams t [])
        (allocAction cap [] (.malloc cap) t (.address base)) ->
      Access cap q (allocate cap 1 :: cs) [] [] [] cs t [] []
  | fill {cs h a b t} (fd : Int32) (chunk : Data) :
      q (Memory.streams h b) (Memory.streams t b)
        (allocAction cap h (.write base chunk) t .done) ->
      Access cap q (receive cap fd (Int64.ofNat chunk.length) :: cs) h a b cs t (a ++ chunk) b
  | output {cs h a b out} (off n : Nat) (r : Int64) :
      q (Memory.streams h b) (Memory.streams h out)
        (outputAction cap h {base with offset := off} n b r out) ->
      Access cap q (send off n r :: cs) h a b cs h a out
  | free {cs h a b} :
      q (Memory.streams h b) (Memory.streams [none] b)
        (allocAction cap h (.free base) [none] .done) ->
      Access cap q (release :: cs) h a b cs [none] a b

/-- A path is the reflexive, transitive closure of the five primitive
access rules. Only individual accesses may occur in a witness table. -/
inductive Path (cap : Nat) (q : Check) :
    Calls -> Heap -> Data -> Data -> Calls -> Heap -> Data -> Data -> Prop where
  | nil {cs h a b} : Path cap q cs h a b cs h a b
  | seq {cs h a b mid t c d tail u e f} :
      Path cap q cs h a b mid t c d -> Path cap q mid t c d tail u e f ->
      Path cap q cs h a b tail u e f
  | one {cs h a b tail t c d} :
      Access cap q cs h a b tail t c d -> Path cap q cs h a b tail t c d

def MemorySteps (cap : Nat) (calls : Calls) (received accepted : Data) (q : Check) : Prop :=
  exists h, (h = [] \/ h = [none]) /\ Path cap q calls [] [] [] [] h received accepted

def Lifts (q : Check) : Prop :=
  forall g d a, CutFree .empty [] a -> q g d a

variable {cap : Nat} {q : Check} {cs tail : Calls} {off : Nat}
  {bs out pending : Data} {h : Heap}

theorem sendStopped {r : Int64} (b : Data) (pos : 0 < bs.length) (bad : r <= 0)
    (hit : read h {base with offset := off} bs.length = some bs) :
    Memory.Send cap h {base with offset := off} bs.length b r b := by
  apply Memory.send_iff.mpr
  refine .intro bs (.intro 0 (.intro hit (.intro ?_ (.intro ?_ ?_))))
  . cases bs <;> simp_all
  . unfold acceptedPrefix
    split
    . rfl
    . rw [Int64.le_iff_toInt_le] at bad
      simp only [Int64.toInt_zero] at bad
      simp [show r.toInt.toNat = 0 by omega]
  . simp

theorem sendPrefix {k : Nat} (b : Data) (pos : 0 < k) (le : k <= bs.length)
    (bound : bs.length < 2^63) (hit : read h {base with offset := off} bs.length = some bs) :
    Memory.Send cap h {base with offset := off} bs.length b (Int64.ofNat k) (b ++ bs.take k) /\
    read h {base with offset := off+k} (bs.drop k).length = some (bs.drop k) := by
  have ok : Memory.Send cap h {base with offset := off} bs.length b (Int64.ofNat k)
      (b ++ bs.take k) := by
    apply Memory.send_iff.mpr
    refine .intro bs (.intro k (.intro hit (.intro ?_ (.intro ?_ rfl))))
    . cases bs <;> simp_all
    . simp [acceptedPrefix, Int64.lt_iff_toInt_lt,
        Int64.toInt_ofNat_of_lt (show k < 2^63 by omega), le] <;> omega
  let .intro xs (.intro j (.intro eq (.intro acc (.intro _ rest)))) :=
    ok.remaining
  rw [hit] at eq
  cases eq
  have kj : j = k := by
    simp [acceptedPrefix, Int64.lt_iff_toInt_lt,
      Int64.toInt_ofNat_of_lt (show k < 2^63 by omega), le] at acc
    split at acc <;> simp_all <;> omega
  subst j
  rw [List.length_drop]
  exact .intro ok rest.1

theorem fillChunk {old : Store} (len : old.length = cap) (le : bs.length <= cap) :
    exists new : Store, new.length = cap /\
      Allocator.StepQuery cap [some old] (.write base bs) [some new] .done /\
      read [some new] base bs.length = some bs := by
  let new := splice old 0 (initialized bs)
  have edit : writeBytes old 0 bs = some new := by simp [writeBytes, len, le, new]
  have store : write [some old] base bs = some [some new] := by
    simp [write, base, lookup, edit]
  have action : Allocator.StepQuery cap [some old] (.write base bs) [some new] .done :=
    (Allocator.step_iff ..).mpr (by simp [Allocator.perform, store])
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro hit _)))))) :=
    write_safe store
  exact .intro new (.intro ((write_bounds edit).2.trans len) (.intro action hit))

theorem Protocol.Drains.path (drain : Protocol.Drains off bs cs tail out pending)
    (lift : Lifts q) (bound : bs.length < 2^63)
    (hit : read h {base with offset := off} bs.length = some bs) (a b : Data) :
    Path cap q cs h a b tail h a (b ++ out) := by
  induction drain using Protocol.drainInduction generalizing b with
  | done => rw [List.append_nil]; exact .nil
  | @stop off bs tail r pos bad =>
    rw [List.append_nil]
    refine .seq (.one (.output off bs.length r (lift _ _ _ ?_))) (.one (.control (.report 0)))
    exact sendStopped b pos bad hit
  | @step off k bs cs tail out pending pos le _ ih =>
    let .intro ok rest := sendPrefix (cap := cap) b pos le bound hit
    rw [<- List.append_assoc]
    refine .seq (.one (.output off bs.length _ (lift _ _ _ ok))) (ih ?_ ?_ _)
    . rw [List.length_drop]; omega
    . exact rest

def Borrows (cap : Nat) (q : Check) : Prop :=
  forall {bs : Data} {cs tail out pending}, bs.length <= cap ->
    Protocol.Drains 0 bs cs tail out pending -> forall h, read h base bs.length = some bs ->
      forall a b, Path cap q cs h a b tail h a (b ++ out)

theorem Borrows.direct (lift : Lifts q) (bound : cap < 2^63) : Borrows cap q :=
  fun le drain _ hit => drain.path lift (by omega) hit

theorem Borrows.fill (writer : Borrows cap q) {fd : Int32} {old : Store} {mid : Calls} (lift : Lifts q)
    (len : old.length = cap) (le : bs.length <= cap)
    (drain : Protocol.Drains 0 bs cs mid out pending) (a b : Data) :
    exists new : Store, new.length = cap /\
      Path cap q (receive cap fd (Int64.ofNat bs.length) :: cs)
        [some old] a b mid [some new] (a ++ bs) (b ++ out) := by
  let .intro new (.intro size (.intro action hit)) := fillChunk len le
  exact .intro new (.intro size
    (.seq (.one (.fill fd bs (lift _ _ _ action))) (writer le drain _ hit (a ++ bs) b)))

theorem fillFromDrain {fd : Int32} {old : Store} {mid : Calls} (lift : Lifts q)
    (len : old.length = cap) (bound : cap < 2^63) (le : bs.length <= cap)
    (drain : Protocol.Drains 0 bs cs mid out pending) (a b : Data) :
    exists new : Store, new.length = cap /\
      Path cap q (receive cap fd (Int64.ofNat bs.length) :: cs)
        [some old] a b mid [some new] (a ++ bs) (b ++ out) :=
  Borrows.fill (Borrows.direct lift bound) lift len le drain a b

def Buffered (cap : Nat) (q : Check) (cs tail : Calls) (r : Result) : Prop :=
  forall old : Store, old.length = cap -> forall a b : Data,
    exists new : Store, new.length = cap /\ Path cap q cs [some old] a b
      tail [some new] (a ++ r.received) (b ++ r.accepted)

variable {i fd : Int32} {r : Result}

theorem Protocol.Reading.pathWith (writer : Borrows cap q) (h : Protocol.Reading cap i fd cs tail r) (lift : Lifts q) :
    Buffered cap q cs tail r := by
  induction h using Protocol.readInduction with
  | eof =>
    intro old len a b
    simp only [List.append_nil]
    exact .intro old (.intro len (.one (.control (.emptyRead _ _ _ (by decide)))))
  | error =>
    intro old len a b
    simp only [List.append_nil]
    exact .intro old (.intro len
      (.seq (.one (.control (.emptyRead _ _ _ (by decide)))) (.one (.control (.report _)))))
  | abort _ le _ drain =>
    intro old len a b
    exact writer.fill lift len le drain a b
  | @more bs _ _ _ out _ _ le drain _ ih =>
    intro old len a b
    let .intro store (.intro size first) := writer.fill (fd := fd) lift len le drain a b
    let .intro new (.intro size last) := ih store size (a ++ bs) (b ++ out)
    simp only [Result.push, <- List.append_assoc]
    exact .intro new (.intro size (.seq first last))

theorem Protocol.Reading.path (h : Protocol.Reading cap i fd cs tail r) (lift : Lifts q) (bound : cap < 2^63) :
    Buffered cap q cs tail r :=
  Protocol.Reading.pathWith (Borrows.direct lift bound) h lift

theorem Protocol.Single.pathWith (writer : Borrows cap q) {idx : Nat}
    (h : Protocol.Single cap idx cs tail r) (lift : Lifts q) : Buffered cap q cs tail r := by
  intro old len a b
  induction h using Protocol.inputCases with
  | stdin reads => exact Protocol.Reading.pathWith writer reads lift old len a b
  | missing =>
    simp only [List.append_nil]
    exact .intro old (.intro len (.seq (.one (.control (.openInput _ _))) (.one (.control (.report _)))))
  | file _ _ reads =>
    let .intro new (.intro size body) := Protocol.Reading.pathWith writer reads lift old len a b
    exact .intro new (.intro size (.seq (.one (.control (.openInput _ _)))
      (.seq body (.one (.control (.close _ _))))))
  | closeError _ _ reads =>
    let .intro new (.intro size body) := Protocol.Reading.pathWith writer reads lift old len a b
    exact .intro new (.intro size (.seq (.one (.control (.openInput _ _)))
      (.seq body (.seq (.one (.control (.close _ _))) (.one (.control (.report _)))))))

theorem Protocol.Single.path {idx : Nat} (h : Protocol.Single cap idx cs tail r) (lift : Lifts q)
    (bound : cap < 2^63) : Buffered cap q cs tail r :=
  Protocol.Single.pathWith (Borrows.direct lift bound) h lift

theorem Protocol.Sequence.pathWith (writer : Borrows cap q) {idx n : Nat}
    (h : Protocol.Sequence cap idx n cs tail r) (lift : Lifts q) : Buffered cap q cs tail r := by
  induction h using Protocol.inputsInduction with
  | done =>
    intro old len a b
    simp only [List.append_nil]
    exact .intro old (.intro len .nil)
  | stop input _ => exact Protocol.Single.pathWith writer input lift
  | @next _ _ _ _ _ head _ input _ _ ih =>
    intro old len a b
    let .intro store (.intro size first) := Protocol.Single.pathWith writer input lift old len a b
    let .intro new (.intro size last) := ih store size (a ++ head.received) (b ++ head.accepted)
    simp only [Result.thenDo, Result.push, <- List.append_assoc]
    exact .intro new (.intro size (.seq first last))

theorem Protocol.Sequence.path {idx n : Nat} (h : Protocol.Sequence cap idx n cs tail r) (lift : Lifts q)
    (bound : cap < 2^63) : Buffered cap q cs tail r :=
  Protocol.Sequence.pathWith (Borrows.direct lift bound) h lift

theorem Buffered.finish (h : Buffered cap q cs [release] r) (lift : Lifts q) :
    MemorySteps cap (allocate cap 1 :: cs) r.received r.accepted q := by
  let old : Store := List.replicate cap none
  have request : Allocator.StepQuery cap [] (.malloc cap) [some old] (.address base) :=
    (Allocator.step_iff ..).mpr (by
      simp [Allocator.perform, malloc, Allocator.allocated, issue, next, old, base])
  let .intro new (.intro _ body) := h old (by simp [old]) [] []
  have freeStep : Allocator.StepQuery cap [some new] (.free base) [none] .done :=
    (Allocator.step_iff ..).mpr (by simp [Allocator.perform, free, base, lookup])
  exact .intro [none] (.intro (.inr rfl) (.seq (.one (.alloc (lift _ _ _ request)))
    (.seq body (.one (.free (lift _ _ _ freeStep))))))

theorem Protocol.Admitted.memoryWith (writer : Borrows cap q) {count : Nat}
    (h : Protocol.Admitted cap count cs r) (lift : Lifts q) : MemorySteps cap cs r.received r.accepted q := by
  induction h using Protocol.sessionCases with
  | noMemory =>
    exact .intro [] (.intro (.inl rfl)
      (.seq (.one (.control (.noMemory _))) (.one (.control (.report 0)))))
  | stdin _ inputs | files _ inputs => exact (Protocol.Sequence.pathWith writer inputs lift).finish lift

theorem Protocol.Admitted.memory {count : Nat} (h : Protocol.Admitted cap count cs r) (lift : Lifts q)
    (bound : cap < 2^63) : MemorySteps cap cs r.received r.accepted q :=
  Protocol.Admitted.memoryWith (Borrows.direct lift bound) h lift

theorem Drain.path (drain : Drain off bs cs tail out pending)
    (lift : Lifts q) (bound : bs.length < 2^63)
    (hit : read h {base with offset := off} bs.length = some bs) (a b : Data) :
    Path cap q cs h a b tail h a (b ++ out) :=
  Protocol.Drains.path drain.proves lift bound hit a b

theorem fillPath {fd : Int32} {old : Store} {mid : Calls} (lift : Lifts q)
    (len : old.length = cap) (bound : cap < 2^63) (le : bs.length <= cap)
    (drain : Drain 0 bs cs mid out pending) (a b : Data) :
    exists new : Store, new.length = cap /\
      Path cap q (receive cap fd (Int64.ofNat bs.length) :: cs)
        [some old] a b mid [some new] (a ++ bs) (b ++ out) :=
  fillFromDrain lift len bound le drain.proves a b

theorem Reads.path (h : Reads cap i fd cs tail r) (lift : Lifts q) (bound : cap < 2^63) :
    Buffered cap q cs tail r :=
  Protocol.Reading.path h.proves lift bound

theorem Input.path {idx : Nat} (h : Input cap idx cs tail r) (lift : Lifts q)
    (bound : cap < 2^63) : Buffered cap q cs tail r :=
  Protocol.Single.path h.proves lift bound

theorem Inputs.path {idx n : Nat} (h : Inputs cap idx n cs tail r) (lift : Lifts q)
    (bound : cap < 2^63) : Buffered cap q cs tail r :=
  Protocol.Sequence.path h.proves lift bound

theorem Session.memory {count : Nat} (h : Session cap count cs r) (lift : Lifts q)
    (bound : cap < 2^63) : MemorySteps cap cs r.received r.accepted q :=
  Protocol.Admitted.memory h.proves lift bound

end Gnosis.Verifier.Stream.Copy
