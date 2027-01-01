import Verifier.FoldTotals

/-! Relate the symbolic row to ordinary service calls. Its visible replies
are the supplied ones. No evaluator choice or proof annotation occurs
in the rendering of the numbers. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language
open Symbolic (Charge Keys Replies Every)
open Gnosis.Verifier.Cli (Arg)

variable {k : Policy}

def issue (s : Spec) (st : State) (v : Visit k) (i : Nat) (o : Offer) : StreamCall :=
  let reply := Value.i32 (Echo.reply (v.output i))
  let fd := Value.i32 k.print.out
  match o with
  | .number last x =>
    let value := if last then st.sums x else
      Int64.ofNat (Scan.count s.classOf (testFor s x) s.initial v.input)
    .mk .putInt [fd,.i64 value] reply
  | .byte b => .mk .putByte [fd,.i64 (Int64.ofNat b.toNat)] reply

def issueAll (s : Spec) (st : State) (v : Visit k) (off : Nat) : List Offer -> Calls
  | [] => []
  | x :: xs => issue s st v (xs.length + off) x :: issueAll s st v off xs

def render (s : Spec) (active : Keys) (st : State) (v : Visit k) :=
  if v.b.missing then [] else
    let last := v.b.kind == .finish
    issueAll s st v (if last then 1 else 3) (row k.print active last) ++
      (if last then [] else emit st.cursor v) ++
      [issue s st v 0 (.byte k.print.ending)] ++
      (if bad active v then [.mk .report [.i32 0] .unit] else [])

theorem offer_eq (s : Spec) (st : State) (v : Visit k) (n i : Nat) (o : Offer)
    (valid : i = 1 -> v.b.kind = .finish) (t : Symbolic.Trace) :
    Symbolic.calls (world s st v) (offer k.print.out n (Symbolic.failed n (replies v)) i o :: t) =
      issue s st v i o :: Symbolic.calls (world s st v) t := by
  have eq : replies v i = v.output i := by
    by_cases h : i = 1
    . simp [replies,h,valid h]
    simp [replies,h]
  have bit : (Symbolic.Term.charge n (Symbolic.failed n (replies v)) (.bit i)).val (world s st v) =
      .i32 (Echo.reply (v.output i)) := by
    rw [Symbolic.Term.val,show (world s st v).replies = replies v from rfl,
      Symbolic.restrict_actual, Charge.bit_eq, eq]
    rfl
  cases o with
  | byte b => simp only [offer, Symbolic.calls, bit]; rfl
  | number last x =>
    simp only [offer,Symbolic.calls,bit,issue,List.map_cons,List.map_nil]
    cases last
    . have num : (world s st v).longs x = _ := field s x v.input v.cs
      simp only [Bool.false_eq_true, ite_false, Symbolic.Term.val,num]
    rfl

theorem render_eq (s : Spec) (active : Keys) (st : State) (v : Visit k) :
    Symbolic.calls (world s st v) (display k.print active v.b (bad active v)) =
      render s active st v := by
  let n := width k.print active v.b
  let off := if v.b.kind == .finish then 1 else 3
  have many (xs : List Offer) :
      Symbolic.calls (world s st v) (offers k.print.out n (bad active v) off xs) =
      issueAll s st v off xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ok : xs.length + off = 1 -> v.b.kind = .finish := by
        unfold off
        split <;> simp_all
      rw [offers,issueAll,show bad active v = Symbolic.failed n (replies v) from rfl,
        offer_eq _ _ _ _ _ _ ok]
      exact congrArg _ ih
  unfold display render
  split
  . rfl
  simp only [Symbolic.append]
  have line := offer_eq s st v n 0 (.byte k.print.ending) (by intro h; cases h) []
  unfold n off at many
  unfold n at line
  rw [many, show bad active v = Symbolic.failed (width k.print active v.b) (replies v) from rfl,
    line]
  split <;> split <;> simp only [Symbolic.calls, List.append_nil] <;> rfl

-- Individual replies are unconstrained across rows. Use the cursor and
-- prior totals of the current row, then move to the next operand unless
-- an output operation failed. A failed open has no rendered row.
def requests (s : Spec) (active : Keys) (st : State) (v : Visit k) :=
  Symbolic.calls (world s st v) (probes v.b ++ acquire v.b ++ process v.b) ++ render s active st v

def observe (s : Spec) (k : Policy) (active : Keys) (many : Bool) (fin : Replies) (st : State) :
    List (Visit k) -> Calls
  | [] => if many then render s active st (footer k fin) else []
  | v :: tail => requests s active st v ++
      if stop active v then [] else observe s k active many fin (advance s active many st v) tail

theorem observe_eq (s : Spec) (active : Keys) (many : Bool) (fin : Replies) (st : State)
    (vs : List (Visit k)) :
    (run s k active many fin st vs).1 = observe s k active many fin st vs := by
  have rowEq (v : Visit k) (u : State) : record s active u v = requests s active u v := by
    rw [record,events,Symbolic.append,render_eq,requests]
  induction vs generalizing st with
  | nil =>
    cases many
    . rfl
    rw [run,observe,ite_eq_left rfl,ite_eq_left rfl,rowEq]
    rfl
  | cons v vs ih =>
    simp only [run,observe]
    split
    . rw [List.append_nil]; exact rowEq v st
    rw [rowEq, ih]

open Gnosis.Verifier.Cli (Result)
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli.OptionCode (options)
open Gnosis.Verifier.Cli.OptionCode.Paths (flags)

def expected (s : Spec) (k : Policy) (cmd : Cli.Command) (argv : View) (r : Result)
    (fin : Replies) (vs : List (Visit k)) : EntryCase :=
  let on := flags (options cmd) r
  let many := decide (1 < r.operands.length)
  let start := initial (indexAt argv r) r.operands.length
  .mk argv (entryCalls k (observe s k on many fin start vs)) (exitCode (errors k on many fin vs))

theorem expected_eq (s : Spec) (cmd : Cli.Command) (argv : View) (r : Result)
    (fin : Replies) (vs : List (Visit k)) (ok : matchesArgs vs r.operands) :
    target s k cmd argv r fin vs = expected s k cmd argv r fin vs := by
  have status := (accounting s cmd argv r fin ok).1
  dsimp only [target,expected]
  rw [status]
  simp only [schedule, observe_eq]

-- A schedule of service outcomes does not need to supply a proof or
-- an execution trace. Each input can always be read in one-byte chunks.
structure Response where
  arg : Arg
  branch : Branch
  fd : Int32
  input : List UInt8
  output : Replies
  label : Replies

def Response.allowed (r : Response) :=
  r.branch.kind = classify r.arg /\ legal r.branch /\ 3 <= r.fd /\ r.input.length < 2^63

def response (v : Visit k) : Response := .mk v.arg v.b v.desc v.input v.output v.labelErrors

theorem cover (k : Policy) (rs : List Response) (legalRows : Every rs Response.allowed)
    (clean : forall x, List.Mem x (rs.map Response.arg) -> Not (List.Mem 0 x)) :
    exists vs : List (Visit k), vs.map response = rs /\ matchesArgs vs (rs.map Response.arg) /\
      Every vs canonical := by
  induction rs with
  | nil => exact .intro [] (.intro rfl (.intro (.intro rfl (fun _ h => nomatch h)) (fun _ h => nomatch h)))
  | cons r rs ih =>
    let .intro eq (.intro legalB (.intro owned small)) := legalRows r (.head _)
    let .intro tail (.intro ok (.intro args codes)) :=
      ih (fun x m => legalRows x (.tail _ m)) (fun x m => clean x (.tail _ m))
    let i := ({k.channel with fd := useFD r.branch r.fd} : Channel).input
    let .intro cs (.intro reads canon) := Reads.coverCanonical i r.input r.branch.failed
    let v : Visit k := .mk r.output r.label r.arg (clean _ (.head _)) r.branch legalB r.fd
      owned r.input cs small reads
    refine .intro (v :: tail) (.intro (by rw [List.map_cons,ok]; rfl)
      (.intro (.intro (by rw [List.map_cons,args.1]; rfl) ?_) ?_))
    . intro x m
      cases m with
      | head => exact eq
      | tail _ h => exact args.2 _ h
    intro x m
    cases m with
    | head => exact fun _ => canon
    | tail _ h => exact codes _ h

end Gnosis.Verifier.Stream.Scan.Fold
