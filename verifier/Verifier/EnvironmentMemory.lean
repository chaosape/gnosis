import Verifier.EnvironmentPrefix
import Verifier.StreamMemory

/-! A forward simulation from individual replies to authorized heap
accesses. At a partial boundary the buffer may still be allocated.
No suffix or assumption of termination is needed. -/
namespace Gnosis.Verifier.Stream.Copy.Environment
open Gnosis.Language
open Gnosis.Libraries.Memory

def Allocated (cap : Nat) (h : Heap) :=
  exists store : Store, store.length = cap /\ h = [some store]

def Storage (cap : Nat) (h : Heap) (a b : Data) : State -> Prop
  | .start _ => h = [] /\ a = [] /\ b = []
  | .done => h = [] \/ h = [none]
  | .diagnostic _ next => Storage cap h a b next
  | .writing _ off x xs => Allocated cap h /\ off + (x :: xs).length <= cap /\
      read h {base with offset := off} (x :: xs).length = some (x :: xs)
  | _ => Allocated cap h

variable {cap n : Nat} {s t : State} {e : Event} {es : List Event}
  {q : Check} {h : Heap} {a b : Data}

private theorem filesLive (i left : Nat) (ok : Allocated cap h) :
    Storage cap h a b (files i left) := by cases left <;> exact ok

private theorem ending (src : InputRef) (stop : Bool) (ok : Allocated cap h) :
    Storage cap h a b (finish src stop) := by cases src <;> exact ok

private theorem writes {src : InputRef} {off : Nat} {bs : Data} (ok : Allocated cap h)
    (size : off + bs.length <= cap) (hit : read h {base with offset := off} bs.length = some bs) :
    Storage cap h a b (flush src off bs) := by
  cases bs with
  | nil => exact ok
  | cons => exact And.intro ok (.intro size hit)

theorem Step.access (step : Step cap s e t) (lift : Lifts q) (size : cap < 2^63)
    (stored : Storage cap h a b s) (cs : Calls) :
    exists new, Access cap q (e.call :: cs) h a b cs new (a ++ input e) (b ++ output e) /\
      Storage cap new (a ++ input e) (b ++ output e) t := by
  cases step <;> simp only [input, output, List.append_nil]
  case failed =>
    let .intro heap (.intro _ _) := stored
    subst h
    exact .intro _ (.intro (.control (.noMemory _)) (Or.inl rfl))
  case stdin | paths =>
    let .intro heap (.intro empty noneOut) := stored
    subst h a b
    let old : Store := List.replicate cap none
    have request : Allocator.StepQuery cap [] (.malloc cap) [some old] (.address base) :=
      (Allocator.step_iff ..).mpr (by
        simp [Allocator.perform, malloc, Allocator.allocated, issue, next, old, base])
    exact .intro _ (.intro (.alloc (lift _ _ _ request)) (Exists.intro old (.intro (by simp [old]) rfl)))
  case missing => exact .intro _ (.intro (.control (.openInput _ _)) (filesLive _ _ stored))
  case opened => exact .intro _ (.intro (.control (.openInput _ _)) stored)
  case eof | error =>
    exact .intro _ (.intro (.control (.emptyRead _ _ _ (by decide))) (ending _ false stored))
  case chunk src x xs fits =>
    let .intro old (.intro len heap) := stored
    subst h
    let .intro new (.intro length (.intro act hit)) := fillChunk len fits
    exact .intro _ (.intro (.fill src.fd _ (lift _ _ _ act)) (And.intro
      (.intro new (.intro length rfl)) (.intro (by simpa using fits) hit)))
  case sent src off x xs k pos le =>
    let .intro ok (.intro fits hit) := stored
    let .intro act rest := sendPrefix (cap := cap) b pos le (by omega) hit
    exact .intro _ (.intro (.output off _ _ (lift _ _ _ act)) (writes ok
      (by rw [List.length_drop]; omega) rest))
  case blocked src off x xs r bad =>
    let .intro ok (.intro _ hit) := stored
    exact .intro _ (.intro (.output off _ _ (lift _ _ _ (sendStopped b (Nat.succ_pos _) bad hit)))
      (ending src true ok))
  case closed | closeError => exact .intro _ (.intro (.control (.close _ _)) (filesLive _ _ stored))
  case report => exact .intro _ (.intro (.control (.report _)) stored)
  case free =>
    let .intro old (.intro _ heap) := stored
    subst h
    have act : Allocator.StepQuery cap [some old] (.free base) [none] .done :=
      (Allocator.step_iff ..).mpr (by simp [Allocator.perform, Gnosis.Libraries.Memory.free, base, lookup])
    exact .intro _ (.intro (.free (lift _ _ _ act)) (Or.inr rfl))

theorem Run.storage (run : Run cap s es t) (lift : Lifts q) (size : cap < 2^63)
    (stored : Storage cap h a b s) :
    exists new, Path cap q (calls es) h a b [] new (a ++ es.flatMap input) (b ++ es.flatMap output) /\
      Storage cap new (a ++ es.flatMap input) (b ++ es.flatMap output) t := by
  induction run generalizing h a b with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil]
    exact .intro h (.intro .nil stored)
  | @cons s e u es t step _ ih =>
    let .intro mid (.intro act ok) := step.access lift size stored (calls es)
    let .intro new (.intro rest post) := ih ok
    simp only [List.flatMap_cons, <- List.append_assoc]
    exact .intro new (.intro (.seq (.one act) rest) post)

theorem Run.memory (run : Run cap (.start n) es t) (lift : Lifts q) (size : cap < 2^63) :
    exists h, Path cap q (calls es) [] [] [] [] h (es.flatMap input) (es.flatMap output) /\
      Storage cap h (es.flatMap input) (es.flatMap output) t :=
  run.storage lift size (And.intro rfl (.intro rfl rfl))

end Gnosis.Verifier.Stream.Copy.Environment
