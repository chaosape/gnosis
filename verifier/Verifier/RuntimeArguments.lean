import Runtime.Arguments
import Verifier.InputEffects
import Verifier.OptionLoop
import Verifier.ArgumentEffects

/-! A forward simulation from the runtime argument programs to the
quoted SL services. No premise postulates that a request succeeds. -/
namespace Gnosis.Verifier.Cli.Adapter
open Gnosis.Language Gnosis.Libraries Gnosis.Verifier.Stream
open Gnosis.Runtime.Arguments (initial select read checked word Amount Body)
open Gnosis.Libraries.Arguments (View)
abbrev Raw := Gnosis.Runtime.Arguments.State
abbrev Response := Gnosis.Runtime.Arguments.Result

structure Represents (t : Raw) (s : Driver.State) : Prop where
  room : t.base <= t.raw.length
  count : t.count = (s.argv.words.length : Int) + 1
  used : t.used = s.selected
  words : t.raw.drop t.base = s.argv.words
  strings : forall w, List.Mem w t.raw -> w.length + 2 < 2^63

theorem startup {v : View} (size : OptionCode.Sized v) :
    Represents (initial v.words) (.mk false v size.1) :=
  .mk (Nat.zero_le _) rfl rfl List.drop_zero size.2

variable {t : Raw} {s : Driver.State}

private theorem validSelect (i : Int) (fresh : t.used = false)
    (ok : 1 <= i) (limit : i <= t.count) (small : t.count < 2^31)
    (space : t.base + (i-1).toNat <= t.raw.length) :
    select.run t i 0 = some (.mk (t.count - (i-1) - 1)
      {t with base := t.base + (i-1).toNat, count := t.count - (i-1), used := true} false) := by
  have offset : checked (i-1) = some (i-1) := by rw [checked,ite_eq_left (by omega)]
  have left : checked (t.count - (i-1)) = some (t.count - (i-1)) := by
    rw [checked,ite_eq_left (by omega)]
  have answer : checked (t.count - (i-1) - 1) = some (t.count - (i-1) - 1) := by
    rw [checked,ite_eq_left (by omega)]
  simp [select,Runtime.Arguments.skip,Body.run,Runtime.Arguments.Test.eval,Amount.eval,
    fresh,show Not (i < 1) by omega,show Not (t.count < i) by omega,
    offset,left,answer,show Not (i-1 < 0) by omega,
    bind,Option.bind,pure]
  omega

private theorem reject (i : Int) (bad : t.used = true \/ i < 1 \/ t.count < i) :
    select.run t i 0 = some (.mk (-1) t true) := by
  rcases bad with h | h | h <;>
    simp [select,Body.run,Runtime.Arguments.Test.eval,Amount.eval,h,bind,Option.bind,pure]
  all_goals split <;> first | rfl | split <;> rfl

theorem selection (rep : Represents t s) (i : Int32) :
    exists r, select.run t i.toInt 0 = some r /\
      r.answer = (Driver.advance s i).1.toInt /\
      Represents r.after (Driver.advance s i).2 /\
      (r.invalid = true <-> r.answer = -1) /\ (r.invalid = true -> r.after = t) := by
  have len := congrArg List.length rep.words
  rw [List.length_drop] at len
  have room := rep.room
  have small := s.size
  unfold fits at small
  have count := rep.count
  unfold Driver.advance
  split
  . rename_i bad
    refine .intro _ (.intro (reject _ ?_) (.intro rfl (.intro rep (.intro (by simp) (fun _ => rfl)))))
    simpa [rep.used,rep.count,or_assoc] using bad
  rename_i good
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true] at good
  have h := validSelect (t := t) i.toInt (rep.used.trans good.1.1)
    (by omega) (by omega) (by omega) (by omega)
  refine .intro _ (.intro h (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
  . simp only [suffix,List.length_drop]
    rw [Int32.toInt_ofNat_of_lt (by omega)]
    omega
  . refine .mk (by simp only; omega) ?_ rfl ?_ rep.strings
    . simp only [suffix,List.length_drop]
      omega
    . simp only [suffix,<- rep.words,List.drop_drop]
      rw [show (i.toInt - 1).toNat = i.toInt.toNat - 1 by omega]
  . simp
    omega
  . intro h
    contradiction

private theorem invalidRead (i k : Int) (bad : i < 1 \/ t.count <= i \/ k < 0) :
    read.run t i k = some (.mk (-1) t false) := by
  rcases bad with h | h | h <;>
    simp [Runtime.Arguments.read,Body.run,Runtime.Arguments.Test.eval,Amount.eval,h,bind,Option.bind,pure]
  all_goals split <;> first | rfl | split <;> rfl

private theorem validRead (i k : Int) (first : 1 <= i) (last : i < t.count)
    (off : 0 <= k) {w : List UInt8} (hit : word t i = some w) (small : w.length < 2^64) :
    read.run t i k = some (.mk (match w[k.toNat]? with
      | none => -1
      | some b => b.toNat) t false) := by
  simp [Runtime.Arguments.read,Body.run,Runtime.Arguments.Test.eval,Amount.eval,
    show Not (i < 1) by omega,show Not (t.count <= i) by omega,
    show Not (k < 0) by omega,hit,show Not (2^64 <= w.length) by omega,
    bind,Option.bind,pure]
  by_cases out : w.length <= k.toNat
  . simp [out]
  simp [out,List.getElem?_eq_getElem (Nat.lt_of_not_le out)]

theorem byte (rep : Represents t s) (i : Int32) (k : Int64) :
    read.run t i.toInt k.toInt =
      some (.mk (Statement.Argv.value s.argv i k).toInt t false) := by
  rw [Statement.Argv.value_int,Arguments.result]
  by_cases bad : i.toInt < 1 \/ k.toInt < 0
  . rw [invalidRead _ _ (by omega)]
    simp [Arguments.get,bad]
  rw [Arguments.get,ite_eq_right (by simpa using bad)]
  have count := rep.count
  by_cases over : t.count <= i.toInt
  . rw [invalidRead _ _ (.inr (.inl over))]
    rw [List.getElem?_eq_none
      (show s.argv.words.length <= i.toInt.toNat - 1 by omega)]
    rfl
  have inside : i.toInt.toNat - 1 < s.argv.words.length := by omega
  have get := List.getElem?_eq_getElem inside
  have hit : word t i.toInt = some s.argv.words[i.toInt.toNat - 1] := by
    rw [word,ite_eq_right (by omega),<- List.getElem?_drop,rep.words]
    exact get
  have small := rep.strings _ (List.mem_of_mem_drop (by rw [rep.words]; exact List.getElem_mem inside))
  rw [validRead _ _ (by omega) (by omega) (by omega) hit (by omega)]
  rw [get]
  rfl

theorem selectSL (rep : Represents t s) (i : Int32) :
    exists r u, select.run t i.toInt 0 = some r /\ Represents r.after u /\
      Driver.permits s i (.i32 (.ofInt r.answer)) (Driver.code u) := by
  let .intro r (.intro run (.intro val (.intro after _))) := selection rep i
  refine .intro r (.intro _ (.intro run (.intro after ?_)))
  rw [Driver.permits_iff,val, Int32.ofInt_toInt]
  exact .intro rfl rfl

theorem byteSL (rep : Represents t s) (i : Int32) (k : Int64) :
    exists r, read.run t i.toInt k.toInt = some r /\ r.after = t /\
      ApiEmbedding.quoted Arguments.theory Arguments.stepSlot
        (Effects.packet (Arguments.code s.argv)
          (Primitive.call (Statement.Argv.call i k (.ofInt r.answer))) (Arguments.code s.argv)) := by
  refine .intro _ (.intro (byte rep i k) (.intro rfl ?_))
  rw [ApiEmbedding.quoted_iff, Statement.Argv.agreement.transition]
  exact .intro s.argv (.intro rfl (.intro rfl
    (by rw [Statement.Argv.valid]; exact Int64.ofInt_toInt _)))


inductive Request where
  | choose (first : Int32)
  | probe (index : Int32) (offset : Int64)

def Request.run (t : Raw) : Request -> Option Response
  | .choose i => select.run t i.toInt 0
  | .probe i k => read.run t i.toInt k.toInt

def Request.event (answer : Int) : Request -> StreamCall
  | .choose i => Driver.shift i (.ofInt answer)
  | .probe i k => Statement.Argv.call i k (.ofInt answer)

def execute (t : Raw) : List Request -> Option (Prod Calls Raw)
  | [] => some ([],t)
  | x :: xs => do
    let r <- x.run t
    let (cs,u) <- execute r.after xs
    return (x.event r.answer :: cs,u)

inductive Allowed : Driver.State -> StreamCall -> Driver.State -> Prop where
  | choose {s i v u} : Driver.permits s i (.i32 v) (Driver.code u) ->
      Allowed s (Driver.shift i v) u
  | probe {s i k b} : ApiEmbedding.quoted Arguments.theory Arguments.stepSlot
        (Effects.packet (Arguments.code s.argv)
          (Primitive.call (Statement.Argv.call i k b)) (Arguments.code s.argv)) ->
      Allowed s (Statement.Argv.call i k b) s

theorem step (rep : Represents t s) (request : Request) :
    exists r u, request.run t = some r /\ Represents r.after u /\
      Allowed s (request.event r.answer) u := by
  cases request with
  | choose i =>
    let .intro r (.intro u (.intro run (.intro after valid))) := selectSL rep i
    exact .intro r (.intro u (.intro run (.intro after (.choose valid))))
  | probe i k =>
    let .intro r (.intro run (.intro same valid)) := byteSL rep i k
    exact .intro r (.intro s (.intro run (.intro (by rw [same]; exact rep) (.probe valid))))

theorem trace (rep : Represents t s) (requests : List Request) :
    exists calls raw u, execute t requests = some (calls,raw) /\ Represents raw u /\
      Api.Path Allowed s calls u := by
  induction requests generalizing t s with
  | nil => exact .intro [] (.intro t (.intro s (.intro rfl (.intro rep (.nil _)))))
  | cons x xs ih =>
    let .intro r (.intro v (.intro run (.intro next event))) := step rep x
    let .intro cs (.intro raw (.intro u (.intro recRun (.intro endState path)))) := ih next
    refine .intro _ (.intro raw (.intro u (.intro ?_ (.intro endState (.cons event path)))))
    simp [execute,run,recRun]

/-- The C source included in the launcher is exactly the rendering
of the two programs in the trace theorem. -/
theorem source : (include_str "../../runtime/platforms/posix/argument_view.h") =
    Runtime.Arguments.source := by decide +kernel

theorem refinement {v : View} (size : OptionCode.Sized v) (requests : List Request) :
    (include_str "../../runtime/platforms/posix/argument_view.h") = Runtime.Arguments.source /\
    exists calls raw u, execute (initial v.words) requests = some (calls,raw) /\
      Represents raw u /\ Api.Path Allowed (.mk false v size.1) calls u :=
  .intro source (trace (startup size) requests)

end Gnosis.Verifier.Cli.Adapter
