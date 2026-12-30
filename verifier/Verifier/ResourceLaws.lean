import Verifier.SessionMachine
import Verifier.ResourceWitness

/-! Model the plan interface using only cursor data, payload bounds
and individual authorized memory actions. Prove each diagram directly
from one protocol edge, without assuming that any child ran. -/
namespace Gnosis.Verifier.Stream.Copy.ResourcePlan
open Gnosis.Language hiding Node
open Gnosis.Libraries.Memory
open Protocol (Node)
open Resource (Cursor Tick)

def Pre (cap : Nat) : Node -> Cursor -> Prop
  | .drain off bs cs _ _ _, x =>
    off + bs.length <= cap /\ exists h a b,
      x = .live (window (off + bs.length) off) cs h a b /\
      read h {base with offset := off} bs.length = some bs
  | .reads size _ _ cs _ _, x | .input size _ cs _ _, x | .inputs size _ _ cs _ _, x =>
    size = cap /\ exists old : Store, old.length = cap /\ exists a b, x = .live .empty cs [some old] a b
  | .session size _ cs _, x => size = cap /\ x = .live .empty cs [] [] []

def after (stop : Bool) : Window := if stop then .stopped else .empty

def Post (cap : Nat) : Node -> Cursor -> Cursor -> Prop
  | .drain _ _ _ tail out pending, .live _ _ h a b, y =>
    y = .live (if pending = [] then .empty else .stopped) tail h a (b ++ out)
  | .reads _ _ _ _ tail r, .live _ _ _ a b, y
  | .input _ _ _ tail r, .live _ _ _ a b, y
  | .inputs _ _ _ _ tail r, .live _ _ _ a b, y =>
    exists new : Store, new.length = cap /\
      y = .live (after r.stopped) tail [some new] (a ++ r.received) (b ++ r.accepted)
  | .session _ _ _ r, _, y =>
    exists h, (h = [] \/ h = [none]) /\ y = .live .empty [] h r.received r.accepted
  | _, _, _ => False

variable {J : Type} {cap : Nat} {q : Check}

def machine (cap : Nat) (q : Check) : Machine Cursor :=
  .mk Resource.point Resource.point_injective (Tick cap q) (Pre cap) (Post cap)

abbrev Valid (cap : Nat) (q : Check) := Plan.Valid (J := J) (machine cap q)

variable {a b c : Node}

theorem emptyLaw (e : Protocol.Base false a) : Valid cap q emptyPlan noChild a := by
  intro x h
  cases e with
  | done =>
    let .intro _ (.intro heap (.intro r (.intro s (.intro eq _)))) := h
    subst x
    exact .inl (by simp [Plan.means, machine, Post, window])
  | doneInputs =>
    let .intro _ (.intro old (.intro len (.intro r (.intro s eq)))) := h
    subst x
    exact .inl (.intro old (.intro len (by simp [after])))
  | eof =>
    let .intro same (.intro old (.intro len (.intro r (.intro s eq)))) := h
    subst x cap
    exact .inr (.intro _ (.intro (.access (.control (.emptyRead _ _ _ (by decide))) (.eof (by decide)))
      (.intro old (.intro len (by simp [after])))))

theorem stopLaw (lift : Lifts q) (e : Protocol.Base true a) : Valid cap q stopPlan noChild a := by
  intro x h
  cases e with
  | @stop off bs tail r pos bad =>
    let .intro size (.intro heap (.intro u (.intro v (.intro eq hit)))) := h
    subst x
    have ne : Not (bs = []) := by intro eq; subst bs; contradiction
    have allow : Allowed cap (window (off + bs.length) off) (send off bs.length r) .stopped := by
      rw [window, ite_eq_right (by omega)]
      simpa using Allowed.stop (off := off) size (by omega) bad
    refine .intro _ (.intro (.access (.output (out := v) off bs.length r (lift _ _ _ ?_)) allow)
      (.intro _ (.intro (.access (.control (.report 0)) .report) ?_)))
    . exact sendStopped v pos bad hit
    . simp [Plan.means, machine, Post, ne]

private theorem writeLaw (lift : Lifts q) (bound : cap < 2^63) {off k : Nat}
    {bs out pending : Data} {cs tail : Calls} (pos : 0 < k) (le : k <= bs.length) :
    Valid cap q emitPlan (fun _ => .drain (off+k) (bs.drop k) cs tail out pending)
      (.drain off bs (send off bs.length (Int64.ofNat k) :: cs) tail (bs.take k ++ out) pending) := by
  intro x h
  let .intro size (.intro heap (.intro u (.intro v (.intro eq hit)))) := h
  subst x
  have len : off+k+(bs.drop k).length = off+bs.length := by rw [List.length_drop]; omega
  have allow : Allowed cap (window (off + bs.length) off) (send off bs.length (Int64.ofNat k))
      (window (off + bs.length) (off+k)) := by
    rw [window, ite_eq_right (by omega)]
    simpa using Allowed.write (off := off) size (by omega) pos (by simpa using le)
  let .intro ok rest := sendPrefix (cap := cap) v pos le (by omega) hit
  refine .inr (.inl (.intro _ (.intro (.access (.output off bs.length _ (lift _ _ _ ok)) allow)
    (.intro ?_ ?_))))
  . refine .intro (by omega) (.intro heap (.intro u (.intro (v ++ bs.take k) (.intro ?_ ?_))))
    . rw [len]
    . exact rest
  . intro y result
    simpa only [Plan.means, machine, Post, List.append_assoc] using result

private theorem fill (lift : Lifts q) {old : Store} {fd : Int32} {bs : Data}
    {cs mid : Calls} {out pending : Data} (u v : Data) (len : old.length = cap)
    (pos : 0 < bs.length) (le : bs.length <= cap) :
    exists new : Store, new.length = cap /\
      Tick cap q () (.live .empty (receive cap fd (Int64.ofNat bs.length) :: cs) [some old] u v)
        (.live (.live bs.length 0) cs [some new] (u ++ bs) v) /\
      Pre cap (.drain 0 bs cs mid out pending)
        (.live (.live bs.length 0) cs [some new] (u ++ bs) v) := by
  let .intro new (.intro size (.intro act hit)) := fillChunk len le
  refine .intro new (.intro size
    (.intro (.access (.fill fd bs (lift _ _ _ act)) (.read pos le))
      (.intro (by omega) (.intro [some new] (.intro (u ++ bs) (.intro v (.intro ?_ hit)))))))
  simp [window, Nat.ne_of_lt pos]

private theorem allocateLaw (lift : Lifts q) {count i k : Nat} {cs : Calls} {r : Result} :
    Valid cap q emitPlan (fun _ => .inputs cap i k cs [release] r)
      (.session cap count (allocate cap 1 :: cs) r) := by
  intro x h
  let .intro _ eq := h
  subst x
  let old : Store := List.replicate cap none
  have request : Allocator.StepQuery cap [] (.malloc cap) [some old] (.address base) :=
    (Allocator.step_iff ..).mpr (by
      simp [Allocator.perform, malloc, Allocator.allocated, issue, next, old, base])
  refine .inr (.inr (.intro _ (.intro (.access (.alloc (lift _ _ _ request)) .allocateOk)
    (.intro (.intro rfl (.intro old (.intro (by simp [old]) (.intro [] (.intro [] rfl))))) ?_))))
  intro y postcondition
  let .intro new (.intro size eq) := postcondition
  subst y
  have freeStep : Allocator.StepQuery cap [some new] (.free base) [none] .done :=
    (Allocator.step_iff ..).mpr (by simp [Allocator.perform, free, base, lookup])
  exact .intro _ (.intro (.access (.free (lift _ _ _ freeStep)) .free)
    (.intro [none] (.intro (.inr rfl) (by simp))))

theorem emitLaw (lift : Lifts q) (bound : cap < 2^63) (e : Protocol.Next false a b) :
    Valid cap q emitPlan (fun _ => b) a := by
  cases e with
  | step pos le => exact writeLaw lift bound pos le
  | stdin | stop =>
    intro x h
    refine .inl (.intro h ?_)
    cases x <;> exact fun _ ok => ok
  | files | initial =>
    intro x h
    have eq := h.1
    subst cap
    exact allocateLaw lift x h
  | @abort size i fd bs cs tail out pending pos le ne =>
    intro x h
    let .intro same (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x cap
    let .intro new (.intro len' (.intro ticked ready)) :=
      fill (fd := fd) (cs := cs) (mid := tail) (out := out) (pending := pending)
        lift u v len pos le
    refine .inr (.inl (.intro _ (.intro ticked (.intro ready ?_))))
    intro y ok
    exact .intro new (.intro len' (by simpa [machine, Post, ne, after] using ok))
  | @file size i cs tail r fd _ _ =>
    intro x h
    let .intro same (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x cap
    refine .inr (.inr (.intro _ (.intro (.access (.control (.openInput _ _)) .openFile)
      (.intro (.intro rfl (.intro old (.intro len (.intro u (.intro v rfl))))) ?_))))
    intro y ok
    let .intro new (.intro len' eq) := ok
    subst y
    exact .intro _ (.intro (.access (.control (.close _ _)) .close) (.intro new (.intro len' rfl)))

theorem faultLaw (e : Protocol.Next true a b) : Valid cap q faultPlan (fun _ => b) a := by
  intro x h
  cases e with
  | error =>
    let .intro same (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x cap
    exact .inl (.intro _ (.intro (.access (.control (.emptyRead _ _ _ (by decide))) (.eof (by decide)))
      (.intro _ (.intro (.access (.control (.report _)) .report)
        (.intro old (.intro len (by simp [after])))))))
  | missing =>
    let .intro _ (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x
    exact .inl (.intro _ (.intro (.access (.control (.openInput _ _)) .openFile)
      (.intro _ (.intro (.access (.control (.report _)) .report)
        (.intro old (.intro len (by simp [after])))))))
  | closeError =>
    let .intro same (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x cap
    refine .inr (.intro _ (.intro (.access (.control (.openInput _ _)) .openFile)
      (.intro (.intro rfl (.intro old (.intro len (.intro u (.intro v rfl))))) ?_)))
    intro y ok
    let .intro new (.intro len' eq) := ok
    subst y
    exact .intro _ (.intro (.access (.control (.close _ _)) .close)
      (.intro _ (.intro (.access (.control (.report _)) .report) (.intro new (.intro len' rfl)))))
  | noMemory =>
    let .intro same eq := h
    subst x cap
    exact .inl (.intro _ (.intro (.access (.control (.noMemory _)) .failed)
      (.intro _ (.intro (.access (.control (.report _)) .report) (.intro [] (.intro (.inl rfl) rfl))))))

theorem joinLaw (lift : Lifts q) (e : Protocol.Join a b c) :
    Valid cap q joinPlan (children b c) a := by
  intro x h
  cases e with
  | @next size i n cs mid tail l r running =>
    let .intro same (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x cap
    refine .inl (.intro (.intro rfl (.intro old (.intro len (.intro u (.intro v rfl))))) ?_)
    intro y ok
    let .intro new (.intro size' next) := ok
    subst y
    rw [running]
    refine .intro (.intro rfl (.intro new (.intro size' (.intro _ (.intro _ rfl))))) ?_
    intro z valid
    let .intro last (.intro n' final) := valid
    exact .intro last (.intro n' (by simpa [Result.thenDo, Result.push] using final))
  | @more size i fd bs cs mid tail out r pos le =>
    let .intro same (.intro old (.intro len (.intro u (.intro v eq)))) := h
    subst x cap
    let .intro new (.intro len' (.intro ticked ready)) :=
      fill (fd := fd) (cs := cs) (mid := mid) (out := out) (pending := []) lift u v len pos le
    refine .inr (.intro _ (.intro ticked (.intro ready ?_)))
    intro y ok
    change y = .live .empty mid [some new] (u ++ bs) (v ++ out) at ok
    subst y
    refine .intro (.intro rfl (.intro new (.intro len' (.intro _ (.intro _ rfl))))) ?_
    intro z valid
    let .intro last (.intro n' final) := valid
    exact .intro last (.intro n' (by simpa [Result.push] using final))

end Gnosis.Verifier.Stream.Copy.ResourcePlan
