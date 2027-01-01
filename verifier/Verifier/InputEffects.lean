import Libraries.InputView
import Verifier.CliHandoff
import Verifier.PrefixSafety

/-! The one-shot argument-view service. SL determines both the reply
and the entire successor tree, including for rejected requests. -/
namespace Gnosis.Verifier.Cli.Driver
open Gnosis.Language Gnosis.Verifier.Stream Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)

def shift (first count : Int32) : StreamCall :=
  .mk .selectInputs [.i32 first] (.i32 count)

structure State where
  selected : Bool
  argv : View
  size : fits argv

def code (s : State) := InputView.code s.selected s.argv.words

def advance (s : State) (i : Int32) : Prod Int32 State :=
  if s.selected || i.toInt < 1 || (s.argv.words.length : Int) + 1 < i.toInt then (-1,s)
  else
    let v := suffix s.argv (i.toInt.toNat - 1)
    (Int32.ofNat v.words.length, .mk true v (by
      have h := s.size
      unfold fits at *
      simp only [v, suffix, List.length_drop]
      omega))

private theorem enc (s : State) (i : Int32) :
    let result := InputView.select s.selected s.argv.words i.toInt
    InputView.answer result = Scalar.signedCode (advance s i).1.toInt /\
      InputView.after (code s) result = code (advance s i).2 := by
  unfold InputView.select advance
  split
  . exact .intro rfl rfl
  . refine .intro ?_ rfl
    have size := s.size
    unfold fits at size
    have small : (s.argv.words.drop (i.toInt.toNat - 1)).length < 2^31 := by
      rw [List.length_drop]
      omega
    dsimp only [suffix]
    rw [Int32.toInt_ofNat_of_lt small]
    simp [InputView.answer, Scalar.signedCode]

theorem code_inj {s t : State} (h : code s = code t) : s = t := by
  have same : s.argv = t.argv :=
    Arguments.code_inj (congrArg (Object.Data.fork .leaf) (Object.Data.fork.inj h).2)
  have flag := (Object.Data.fork.inj h).1
  cases s with | mk a x hx =>
    cases t with | mk b y hy =>
      cases same
      congr
      cases a <;> cases b <;> first | rfl | contradiction

def Step (s : State) (e : StreamCall) (t : State) :=
  exists i, e = shift i (advance s i).1 /\ t = (advance s i).2

theorem agreement : Statement.Agreement InputView.theory InputView.stepSlot code Step where
  injective := code_inj
  transition := by
    intro s e d
    unfold code
    rw [Effects.packet, InputView.exact]
    constructor
    . intro h
      let .intro i (.intro call state) := h
      rw [(enc s i).1] at call
      have state := state.trans (enc s i).2
      exact .intro _ (.intro state (.intro i (.intro (Primitive.call_injective call) rfl)))
    . intro h
      let .intro t (.intro eq (.intro i (.intro call state))) := h
      refine .intro i ?_
      dsimp only
      rw [(enc s i).1, call, eq, state]
      exact .intro rfl (enc s i).2.symm

def permits (s : State) (i : Int32) (v : Value) (d : Object.Data) :=
  ApiEmbedding.quoted InputView.theory InputView.stepSlot
    (Effects.packet (code s) (Primitive.call (.mk .selectInputs [.i32 i] v)) d)

theorem permits_iff (s : State) (i : Int32) (v : Value) (d : Object.Data) :
    permits s i v d <-> v = .i32 (advance s i).1 /\ d = code (advance s i).2 := by
  rw [permits, ApiEmbedding.quoted_iff, agreement.transition]
  simp [Step, shift, and_assoc]
  exact and_comm

theorem safe (s : State) (i : Int32) :
    Statement.Safe Step (fun _ => True) (fun v t => permits s i v (code t))
      s (receive .selectInputs [.i32 i]) := by
  apply Statement.Safe.service trivial
  . exact .intro _ (.intro _ (.intro i (.intro rfl rfl)))
  . intro v t h
    have valid : permits s i v (code t) := by
      rw [permits, ApiEmbedding.quoted_iff, agreement.transition]
      exact .intro _ (.intro rfl h)
    refine .intro ?_ (.intro trivial valid)
    rw [((permits_iff ..).mp valid).1]
    rfl

def Selection (argv view : View) (first count : Int32) :=
  ApiEmbedding.quoted InputView.theory InputView.stepSlot
    (Effects.packet (InputView.code false argv.words) (Primitive.call (shift first count))
      (InputView.code true view.words))

theorem selection {argv view : View} {first n : Int32} (size : fits argv)
    (start : launch argv first = .start view n) : Selection argv view first n := by
  let .intro off (.intro bound (.intro idx (.intro v eq))) := (launch_iff size).mp start
  subst first view n
  apply (permits_iff (.mk false argv size) (Int32.ofNat (off+1)) _ _).mpr
  unfold fits at size
  have pos : (Int32.ofNat (off+1)).toInt = (off : Int) + 1 := by
    rw [Int32.toInt_ofNat_of_lt (by omega)]
    omega
  simp only [advance, pos, show ((off : Int) + 1).toNat - 1 = off by omega]
  simp [bound, code, suffix, show Not ((off : Int) + 1 < 1) by omega,
    show Not (argv.words.length < off) by omega]

theorem selection_iff {argv view : View} {first n : Int32} (size : fits argv) :
    Selection argv view first n <-> launch argv first = .start view n := by
  refine .intro ?_ (selection size)
  intro h
  have exactReply := (permits_iff (.mk false argv size) first (.i32 n)
    (InputView.code true view.words)).mp h
  unfold advance at exactReply
  split at exactReply
  . cases (Object.Data.fork.inj exactReply.2).1
  . rename_i ok
    simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at ok
    let off := first.toInt.toNat - 1
    have same : view = suffix argv off :=
      Arguments.code_inj (congrArg (Object.Data.fork .leaf) (Object.Data.fork.inj exactReply.2).2)
    apply (launch_iff size).mpr
    unfold fits at size
    have bound : off <= argv.words.length := by unfold off; omega
    refine .intro off (.intro bound (.intro ?_ (.intro same ?_)))
    . apply Int32.toInt_inj.mp
      rw [Int32.toInt_ofNat_of_lt (by omega)]
      unfold off
      omega
    . rw [Value.i32.inj exactReply.1]
      simp only [suffix, List.length_drop, off]

theorem rejection {argv : View} {first : Int32} (size : fits argv)
    (reject : launch argv first = .exit 1) :
    permits (.mk false argv size) first (.i32 (-1)) (Arguments.code argv) := by
  apply (permits_iff ..).mpr
  simp only [launch] at reject
  split at reject
  . simp at reject
  split at reject
  . rename_i bad
    unfold fits at size
    simp only [Int32.lt_iff_toInt_lt, Int32.toInt_ofNat_of_lt size,
      show (1 : Int32).toInt = 1 from rfl] at bad
    have outside : first.toInt < 1 \/ (argv.words.length : Int) + 1 < first.toInt := by omega
    simp [advance, outside, code, InputView.code, Arguments.code]
  . contradiction

end Gnosis.Verifier.Cli.Driver
