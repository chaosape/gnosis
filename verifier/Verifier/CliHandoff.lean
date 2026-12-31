import Verifier.CliArguments
import Verifier.ArgumentEffects

/-! The one-based selector ABI in runtime/platforms/posix/entry.c.
The program name is excluded from both views. The C startup code,
including signal setup, is outside this mathematical model. -/
namespace Gnosis.Verifier.Cli
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Gnosis.Language.Cli (Command)

def suffix (argv : View) (n : Nat) : View where
  words := argv.words.drop n
  clean := fun w hit => argv.clean w (List.mem_of_mem_drop hit)

inductive Launch where
  | exit (status : Int32)
  | start (argv : View) (count : Int32)

def fits (argv : View) := argv.words.length + 1 < 2^31

def launch (argv : View) (first : Int32) : Launch :=
  let argc := Int32.ofNat (argv.words.length + 1)
  if first = -1 then .exit 0
  else if first < 1 \/ argc < first then .exit 1
  else .start (suffix argv (first - 1).toInt.toNat) (argc - (first - 1) - 1)

variable {argv view : View} {first n : Int32}

theorem launch_at (size : fits argv) (off : Nat) (bound : off <= argv.words.length) :
    launch argv (Int32.ofNat (off+1)) =
      .start (suffix argv off) (Int32.ofNat (argv.words.length - off)) := by
  unfold fits at size
  let argc := Int32.ofNat (argv.words.length + 1)
  let index := Int32.ofNat (off+1)
  have total : argc.toInt = (argv.words.length : Int) + 1 := by
    unfold argc
    rw [Int32.toInt_ofNat_of_lt size]
    omega
  have pos : index.toInt = (off : Int) + 1 := by
    unfold index
    rw [Int32.toInt_ofNat_of_lt (by omega)]; omega
  have oneInt : (1 : Int32).toInt = 1 := rfl
  have zeroInt : (0 : Int32).toInt = 0 := rfl
  have lo : 1 <= index := by rw [Int32.le_iff_toInt_le]; omega
  have hi : index <= argc := by rw [Int32.le_iff_toInt_le]; omega
  have minus : (index - 1).toInt = off := by
    rw [Int32.toInt_sub_of_le _ _ (by decide) lo, pos]; omega
  have pre : 0 <= index - 1 := by rw [Int32.le_iff_toInt_le, minus]; omega
  have le : index - 1 <= argc := by rw [Int32.le_iff_toInt_le, minus]; omega
  have left := Int32.toInt_sub_of_le _ _ pre le
  have one : 1 <= argc - (index - 1) := by rw [Int32.le_iff_toInt_le]; omega
  have valid : Not (index = -1) := by
    intro eq
    rw [eq] at lo
    contradiction
  have ok : Not (index < 1 \/ argc < index) := by
    simp only [Int32.lt_iff_toInt_lt]
    omega
  unfold launch
  rw [ite_eq_right valid, ite_eq_right ok, minus, Int.toNat_natCast]
  congr 1
  apply Int32.toInt_inj.mp
  rw [Int32.toInt_sub_of_le _ _ (by decide) one, Int32.toInt_ofNat_of_lt (by omega)]
  omega

theorem launch_iff (size : fits argv) :
    launch argv first = .start view n <->
    exists off, off <= argv.words.length /\ first = Int32.ofNat (off+1) /\
      view = suffix argv off /\ n = Int32.ofNat (argv.words.length - off) := by
  constructor
  . intro h
    have valid : 1 <= first.toInt /\ first.toInt <= (argv.words.length : Int) + 1 := by
      simp only [launch] at h
      split at h
      . contradiction
      split at h
      . contradiction
      rename_i good
      unfold fits at size
      simp only [Int32.lt_iff_toInt_lt, Int32.toInt_ofNat_of_lt size, show (1 : Int32).toInt = 1 from rfl] at good
      omega
    let off := first.toInt.toNat - 1
    have bound : off <= argv.words.length := by unfold off; omega
    have eq : first = Int32.ofNat (off+1) := by
      unfold fits at size
      apply Int32.toInt_inj.mp
      rw [Int32.toInt_ofNat_of_lt (by omega)]
      unfold off; omega
    rw [eq, launch_at size off bound] at h
    cases h
    exact .intro off (.intro bound (.intro eq (.intro rfl rfl)))
  . intro h
    let .intro off (.intro bound (.intro eq (.intro words count))) := h
    rw [eq, words, count, launch_at size off bound]

/-- Index j+1 of the new view denotes the original slot off+j+1.
This also covers end-of-vector and all negative byte offsets. -/
theorem shifted (size : fits argv) (run : launch argv first = .start view n) (j : Nat)
    (bounded : first.toInt.toNat + j < 2^31) (k : Int64) :
    Statement.Argv.value view (Int32.ofNat (j+1)) k =
      Statement.Argv.value argv (Int32.ofNat (first.toInt.toNat + j)) k := by
  let .intro off (.intro bound (.intro eq (.intro words count))) := (launch_iff size).mp run
  unfold fits at size
  have val : first.toInt.toNat = off+1 := by
    rw [eq, Int32.toInt_ofNat_of_lt (by omega), Int.toNat_natCast]
  apply Int64.toInt_inj.mp
  rw [Statement.Argv.value_int, Statement.Argv.value_int,
    Int32.toInt_ofNat_of_lt (by omega), Int32.toInt_ofNat_of_lt bounded]
  unfold Libraries.Arguments.result
  have test (m : Nat) (pos : 1 <= m) : Not ((m : Int) < 1) := by omega
  simp only [Libraries.Arguments.get, words, suffix, test (j+1) (by omega),
    test (first.toInt.toNat + j) (by omega), Int.toNat_natCast, Nat.add_sub_cancel,
    List.getElem?_drop, show first.toInt.toNat + j - 1 = off+j by omega]

def firstOperand (argv : View) (r : Result) :=
  Int32.ofNat (argv.words.length - r.operands.length + 1)

structure Handoff (argv : View) (r : Result) (view : View) : Prop where
  start : launch argv (firstOperand argv r) = .start view (Int32.ofNat r.operands.length)
  selected : view.words = r.operands
  unique : forall i count, launch argv i = .start view count ->
    i = firstOperand argv r /\ count = Int32.ofNat r.operands.length

theorem selectSuffix {r : Result} (size : fits argv)
    (taken : List Arg) (split : argv.words = taken ++ r.operands) :
    Handoff argv r (suffix argv taken.length) := by
  have len := congrArg List.length split
  rw [List.length_append] at len
  have bound : taken.length <= argv.words.length := by omega
  have words : (suffix argv taken.length).words = r.operands := by
    simp [suffix, split]
  have firstEq : firstOperand argv r = Int32.ofNat (taken.length+1) := by
    unfold firstOperand
    rw [show argv.words.length - r.operands.length = taken.length by omega]
  refine .mk ?_ words ?_
  . rw [firstEq, launch_at size _ bound, show argv.words.length - taken.length =
      r.operands.length by omega]
  . intro i count run
    let .intro off (.intro le (.intro index (.intro eq argCount))) := (launch_iff size).mp run
    rw [eq] at words
    have actual := congrArg List.length words
    simp only [suffix, List.length_drop] at actual
    rw [index, firstEq, argCount, actual, show off = taken.length by omega]
    exact .intro rfl rfl

variable {command : Command} {path : List String} {r : Result}

theorem Invocation.handoff (size : fits argv) (ok : Invocation command argv.words (path,r)) :
    exists view, Handoff argv r view := by
  let .intro _ (.intro taken (.intro _ (.intro split _))) := ok.accounting
  exact .intro _ (selectSuffix size _ split)

/-- The verified controller's reference policy includes child command
words, option values and the terminator in the consumed prefix. -/
theorem Verified.handoff {impl spec binding proof : String}
    (v : Verified impl spec binding proof) (size : fits argv)
    (ok : invoke v.select command argv.words = some (path,r)) :
    exists view, Handoff argv r view :=
  Invocation.handoff size (v.invoke_iff.mp ok)

end Gnosis.Verifier.Cli
