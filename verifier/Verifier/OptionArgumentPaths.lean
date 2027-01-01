import Verifier.OptionPaths

/-! Validate argument queries after the option loop against the same
immutable argument vector. An exact first word suffices even with an
unbounded prefix of option occurrences. -/
namespace Gnosis.Verifier.Cli.OptionCode.Paths
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Symbolic (Domain Term World Trace)

def Matches (domain : Domain) (r : Result) :=
  Covers domain.count r.operands.length /\
  forall word, domain.first = some word -> r.operands.head? = some word

def atOffset (word : Arg) (k : Int64) : Int64 :=
  if k.toInt < 0 then -1 else
    match word[k.toInt.toNat]? with
    | none => -1
    | some b => Int64.ofInt (Int.ofNat b.toNat)

variable {cmd : Gnosis.Language.Cli.Command} {argv : View}
  {r : Result} {path : List String} {word : Arg} {domain : Domain}

theorem firstByte (ok : Invocation cmd argv.words (path,r)) (size : Sized argv)
    (atHead : r.operands.head? = some word) (k : Int64) :
    Statement.Argv.value argv (firstOperand argv r) k = atOffset word k := by
  let .intro _ (.intro taken (.intro _ (.intro eq _))) := ok.accounting
  have limit := size.1
  unfold fits at limit
  have pos : (firstOperand argv r).toInt =
      ((argv.words.length - r.operands.length : Nat) : Int) + 1 := by
    rw [firstOperand, Int32.toInt_ofNat_of_lt (by omega)]
    omega
  have idx : argv.words[(firstOperand argv r).toInt.toNat - 1]? = some word := by
    rw [show (firstOperand argv r).toInt.toNat - 1 =
        argv.words.length - r.operands.length by omega]
    rw [eq, List.length_append, Nat.add_sub_cancel, <- List.head?_drop,
      List.drop_left, atHead]
  have good : Not ((firstOperand argv r).toInt < 1) := by omega
  by_cases neg : k.toInt < 0
  . simp [atOffset, Statement.Argv.value, Libraries.Arguments.result,
      Libraries.Arguments.get, neg]
  simp only [atOffset, Statement.Argv.value, Libraries.Arguments.result,
    Libraries.Arguments.get, neg, good, idx, ite_false, decide_false, Bool.false_or,
    Bool.false_eq_true]
  change Int64.ofInt (match word[k.toInt.toNat]? with | none => -1 | some b => (b.toNat : Int)) = _
  cases word[k.toInt.toNat]? <;> rfl

def correct (d : Domain) : Symbolic.Event -> Bool
  | .part _ | .reuse .. | .suffix => false
  | .call .argByte args v =>
    match d.first, args, v with
    | some word, [i, .lit (.i64 k)], .lit (.i64 b) =>
      i == .param "cursor" 1 0 && b == atOffset word k
    | _, _, _ => false
  | _ => true

def Valid (argv : View) (cs : Calls) :=
  forall e, List.Mem e cs -> e.op = .argByte -> Statement.Argv.Valid argv e

private theorem probe (ok : Invocation cmd argv.words (path,r)) (size : Sized argv)
    (hit : Matches domain r) (w : World) {args : List Term} {v : Term}
    (check : correct domain (.call .argByte args v)) :
    let u := {w with params := parameterAt argv r}
    Statement.Argv.Valid argv (.mk .argByte (args.map (Term.val u)) (v.val u)) := by
  simp only [correct] at check
  split at check
  case _ =>
    rename_i word i k b h
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    rw [check.1, check.2, <- firstByte ok size (hit.2 _ h)]
    have pos : 1 <= firstOperand argv r := by
      have limit := size.1
      unfold fits at limit
      rw [Int32.le_iff_toInt_le, firstOperand, Int32.toInt_ofNat_of_lt (by omega)]
      have one : (1 : Int32).toInt = 1 := rfl
      omega
    simp only [List.map_cons, List.map_nil, Term.val, parameterAt, Symbolic.parameter,
      show Not ("cursor" = "length") by decide, ite_false, pos, ite_true, Int32.sub_zero]
    exact .intro (firstOperand argv r) (.intro k rfl)
  case _ => contradiction

theorem valid (ok : Invocation cmd argv.words (path,r)) (size : Sized argv)
    (hit : Matches domain r) (w : World) (block : Valid argv w.segment)
    {t : Trace} (check : t.all (correct domain) = true) :
    Valid argv (Symbolic.calls {w with params := parameterAt argv r} t) := by
  induction t with
  | nil => exact fun _ h => nomatch h
  | cons e t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at check
    intro a mem kind
    cases e with
    | part | reuse | suffix => exact False.elim (Bool.false_ne_true check.1)
    | block =>
      exact (List.mem_append.mp mem).elim
        (fun h => block _ h kind) (fun h => ih check.2 _ h kind)
    | call op args v =>
      cases mem with
      | head =>
        change op = .argByte at kind
        subst op
        exact probe ok size hit w check.1
      | tail _ h => exact ih check.2 _ h kind

end Gnosis.Verifier.Cli.OptionCode.Paths
