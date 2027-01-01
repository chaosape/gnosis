import Verifier.WindowRegistry

/-! An executable simulator at the SL boundary. A receive command
supplies the external payload. A load command has no result field.
A send command supplies the count and cannot choose the emitted bytes. -/
namespace Gnosis.Verifier.Stream.WindowAdapter
open Gnosis.Runtime.Window
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO (Device)
open Statement.Buffers (request release)
open Symbolic.Resource (memory Transfer transfer_iff)

inductive Command where
  | alloc (size : Nat)
  | refuse (size : Int64)
  | free (id : Nat)
  | read (fd : Int32) (id size : Nat) (payload : List UInt8) (reply : Int64)
  | load (id offset : Nat)
  | write (fd : Int32) (id offset size : Nat) (reply : Int64)

def ceiling : Nat := 2^63 - 1

def Command.run (limit : Nat) (q : Registry) : Command -> Option (Prod StreamCall Registry)
  | .alloc n => do
    if 0 < n /\ n <= limit /\ n < 2^63 /\ q.issued + 1 < 2^63 then
      return (request (.ofNat n) (.ofNat (q.issued + 1)),q.grow n)
    else none
  | .refuse n => some (request n (-1),q)
  | .free i => do
    if i < 2^63 then
      let _ <- q.slots i
      return (release (.ofNat i),q.set i none)
    else none
  | .read fd i n bs r => do
    if i < 2^63 /\ n < 2^63 then
      let b <- q.slots i
      let next <- Runtime.Window.receive b (.mk 0 n ceiling) bs r.toInt
      return (Statement.IO.input fd i n r,
        {q.set i (some next) with history := .received fd i bs :: q.history})
    else none
  | .load i off => do
    if i < 2^63 /\ off < 2^63 then
      let b <- q.slots i
      let x <- byte b (.mk off 0 ceiling)
      return (Statement.IO.byte i off x,q)
    else none
  | .write fd i off n r => do
    if i < 2^63 /\ off < 2^63 /\ n < 2^63 then
      let b <- q.slots i
      let part <- send b (.mk off n ceiling) r.toInt
      return (Statement.IO.output fd i off n r,
        {q with history := .accepted fd i part :: q.history})
    else none

def execute (limit : Nat) (q : Registry) : List Command -> Option (Prod Calls Registry)
  | [] => some ([],q)
  | x :: xs => do
    let (e,mid) <- x.run limit q
    let (cs,out) <- execute limit mid xs
    return (e :: cs,out)

variable {s t : Device} {q u : Registry} {limit : Nat} {c : StreamCall} {cs : Calls}
  {x : Command} {xs : List Command}

theorem simulate (rep : Represents q s) (run : x.run limit q = some (c,u)) :
    exists t, Statement.IO.Step limit s c t /\ Represents u t := by
  cases x <;> simp [Command.run,Option.bind_eq_some_iff,-Int64.ofNat_add] at run
  case refuse =>
    let .intro eq same := run
    subst c u
    exact .intro _ (.intro (.buffer (.refused .rfl .rfl)) rep)
  case alloc n =>
    let .intro (.intro pos (.intro fits (.intro size id))) (.intro eq same) := run
    subst c u
    refine .intro _ (.intro (.buffer (.alloc size id pos
      ((Language.Memory.transition_iff .rfl .rfl).mpr ?_))) (rep.grow n))
    simp [Allocator.perform,malloc,issue,next,Allocator.allocated,fits,rep.count]
  case free i =>
    let .intro id (.intro (.intro b hit) (.intro eq same)) := run
    subst c u
    let .intro data (.intro live _) := (rep.get hit).live
    exact .intro _ (.intro (Helpers.liveRelease id (.intro data live)) (rep.free hit))
  case read fd i n bs r =>
    let .intro (.intro id size) (.intro b (.intro hit (.intro next (.intro accepted (.intro eq same))))) := run
    subst c u
    let .intro t (.intro step (.intro log new)) :=
      receiveSound (fd := fd) (limit := limit) (rep.get hit) id size
        (by unfold ceiling; omega) accepted
    exact .intro t (.intro step (rep.fill id size step log new))
  case load i off =>
    let .intro (.intro id idx) (.intro b (.intro hit (.intro v (.intro load (.intro eq same))))) := run
    subst c u
    exact .intro _ (.intro ((loadAgreement (rep.get hit) id idx).mp load) rep)
  case write fd i off n r =>
    let .intro (.intro id (.intro idx size)) (.intro b (.intro hit (.intro part
      (.intro sent (.intro eq same))))) := run
    subst c u
    exact .intro _ (.intro ((sendAgreement (rep.get hit) id idx size
      (by unfold ceiling; omega) part).mp sent) (rep.sent fd i part))

theorem forward (rep : Represents q s) (run : execute limit q xs = some (cs,u)) :
    exists t, Api.Path (Statement.IO.Step limit) s cs t /\ Represents u t := by
  induction xs generalizing q s cs with
  | nil =>
    simp [execute] at run
    rw [run.1,<- run.2]
    exact .intro s (.intro (.nil _) rep)
  | cons x xs ih =>
    simp [execute,Option.bind_eq_some_iff] at run
    let .intro e (.intro mid (.intro head (.intro rest (.intro more eq)))) := run
    subst cs
    let .intro a (.intro step rel) := simulate rep head
    let .intro t (.intro later after) := ih rel more
    exact .intro t (.intro (.cons step later) after)

/-- Every actual SL transition can be driven from the same represented
state. The driver cannot pick a replacement value for a byte load. -/
theorem reproduce (rep : Represents q s) (step : Statement.IO.Step limit s c t) :
    exists x u, Command.run limit q x = some (c,u) /\ Represents u t := by
  cases step with
  | buffer life =>
    cases life with
    | @refused _ n _ _ => exact .intro (.refuse n) (.intro q (.intro rfl rep))
    | @alloc _ _ n i small id pos trans =>
      have run := (Language.Memory.transition_iff .rfl .rfl).mp trans
      simp only [Allocator.perform, Option.map_eq_some_iff] at run
      let .intro pair (.intro hit eq) := run
      unfold malloc at hit
      split at hit
      case isFalse => contradiction
      rename_i fits
      cases hit
      cases eq
      refine .intro (.alloc n) (.intro _ (.intro ?_ (rep.grow n)))
      have room : q.issued + 1 < 2^63 := by rw [rep.count]; exact id
      rw [Command.run,ite_eq_left (And.intro pos (.intro fits (.intro small room)))]
      simp [rep.count]
    | @free _ _ i id trans =>
      have run := (Language.Memory.transition_iff .rfl .rfl).mp trans
      simp only [Allocator.perform, Option.map_eq_some_iff, Prod.mk.injEq, and_true,
        exists_eq_right] at run
      let .intro _ (.intro live eq) := free_exact.mp run
      let .intro b hit := rep.existsBlock live
      rw [eq]
      refine .intro (.free i) (.intro _ (.intro ?_ (rep.free hit)))
      rw [Command.run,ite_eq_left id,hit]
      rfl
  | @receive fd i n r h bs id small pos fits le status store =>
    let .intro old (.intro live _) := fits
    let .intro b hit := rep.existsBlock (.intro old live)
    have move := Statement.IO.Step.receive (limit := limit) (fd := fd) (s := s) id small pos fits le status store
    let .intro payload (.intro next (.intro log (.intro run (.intro new _)))) :=
      receiveAgreement (rep.get hit) id small (maxCount := ceiling) (by unfold ceiling; omega) move
    refine .intro (.read fd i n payload r) (.intro _ (.intro ?_ (rep.fill id small move log new)))
    rw [Command.run,ite_eq_left (And.intro id small),hit]
    simp [run]
  | @observe i off v id idx range =>
    let .intro data (.intro live _) := read_exact.mp range.2.2
    let .intro b hit := rep.existsBlock (i := i) (.intro data live)
    have run := (loadAgreement (limit := limit) (maxCount := ceiling) (rep.get hit) id idx).mpr
      (.observe id idx range)
    refine .intro (.load i off) (.intro _ (.intro ?_ rep))
    rw [Command.run,ite_eq_left (And.intro id idx),hit]
    simp [run]
  | @send fd i off n r k bytes id idx size pos le status slice =>
    let .intro data (.intro live _) := read_exact.mp slice.2.2
    let .intro b hit := rep.existsBlock (i := i) (.intro data live)
    have run := (sendAgreement (limit := limit) (fd := fd) (r := r) (maxCount := ceiling)
      (rep.get hit) id idx size (by unfold ceiling; omega) (bytes.take k)).mpr
      (.send id idx size pos le status slice)
    refine .intro (.write fd i off n r) (.intro _ (.intro ?_ (rep.sent fd i (bytes.take k))))
    rw [Command.run,ite_eq_left (And.intro id (.intro idx size)),hit]
    simp [run]

theorem backward (rep : Represents q s) (path : Api.Path (Statement.IO.Step limit) s cs t) :
    exists xs u, execute limit q xs = some (cs,u) /\ Represents u t := by
  induction path generalizing q with
  | nil => exact .intro [] (.intro _ (.intro rfl rep))
  | cons head _ ih =>
    let .intro x (.intro mid (.intro step rel)) := reproduce rep head
    let .intro xs (.intro out (.intro more after)) := ih rel
    exact .intro (x :: xs) (.intro out (.intro (by simp [execute,step,more]) after))

theorem replay (limit : Nat) (cs : Calls) (t : Device) :
    Transfer limit cs t -> exists xs u, execute limit {} xs = some (cs.filter memory,u) /\
      u.history = t.history /\ Represents u t := by
  intro tr
  let .intro xs (.intro u (.intro run rep)) := backward initial ((transfer_iff ..).mp tr)
  exact .intro xs (.intro u (.intro run (.intro rep.log rep)))

theorem refinement (run : execute limit {} xs = some (cs,u)) :
    (include_str "../../runtime/platforms/posix/window.h") = Gnosis.Runtime.Window.source /\
    exists t, Transfer limit cs t /\ u.history = t.history /\ Represents u t := by
  let .intro t (.intro path rep) := forward initial run
  have keep : cs.filter memory = cs := by
    clear run rep
    generalize ({} : Device) = s at path
    induction path with
    | nil => rfl
    | @cons _ _ _ e _ first _ ih =>
      have yes : memory e := by
        cases first with
        | buffer act => cases act <;> rfl
        | receive | send | observe => rfl
      rw [List.filter_cons_of_pos yes,ih]
  refine .intro source (.intro t (.intro ((transfer_iff ..).mpr ?_) (.intro rep.log rep)))
  rw [keep]; exact path

end Gnosis.Verifier.Stream.WindowAdapter
