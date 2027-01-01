import Verifier.CliExit
import Verifier.ServiceTrace

/-! Every early message replays in the argument and output services,
for any memory limit. Its projection contains no buffer operations. -/
namespace Gnosis.Verifier.Cli.OptionCode.Exit.Message
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Symbolic (Replies)
open Symbolic.Resource (memory Accounted transfer_iff)

private inductive Permitted (argv : View) : StreamCall -> Prop where
  | read (i pos) : Permitted argv (Statement.Argv.read argv i pos)
  | send (fd : Int32) (b : Int64) (err : Bool) : 0 <= b -> b <= 255 ->
    Permitted argv (.mk .putByte [.i32 fd,.i64 b] (.i32 (Echo.reply err)))

private abbrev Legal (argv : View) (cs : Calls) := Symbolic.Every cs (Permitted argv)

variable {argv : View} {e : StreamCall} {cs ds : Calls}

private theorem nil : Legal argv [] := fun _ h => nomatch h

private theorem cons (one : Permitted argv e) (tail : Legal argv cs) : Legal argv (e :: cs) := by
  intro x m
  cases m with
  | head => exact one
  | tail _ h => exact tail _ h

private theorem append (one : Legal argv cs) (tail : Legal argv ds) : Legal argv (cs ++ ds) :=
  fun x m => (List.mem_append.mp m).elim (one x) (tail x)

private theorem inRange (argv : View) (i : Int32) (pos : Int64) :
    -1 <= (Statement.Argv.value argv i pos).toInt /\
    (Statement.Argv.value argv i pos).toInt <= 255 := by
  rw [Statement.Argv.value_int]
  unfold Gnosis.Libraries.Arguments.result
  split
  . decide
  rename_i b _
  have := b.toNat_lt
  omega

theorem sanitized (argv : View) (i : Int32) (pos : Int64) :
    let b := Statement.Argv.value argv i pos
    (Quote.sanitize b).toInt = if b.toInt < 32 then 63 else
      if 126 < b.toInt then 63 else if b.toInt = 39 then 63 else b.toInt := by
  have bound := inRange argv i pos
  generalize Statement.Argv.value argv i pos = b at *
  have cmp (n : Int64) (lo : 0 <= n.toInt) (hi : n.toInt <= 126) :
      (b - n).toInt = b.toInt - n.toInt := by
    rw [Int64.toInt_sub]
    apply Int.bmod_eq_of_le <;> omega
  have low := cmp 32 (by decide) (by decide)
  have high := cmp 126 (by decide) (by decide)
  simp only [Quote.sanitize,Int64.lt_iff_toInt_lt, low,high, Int64.toInt_zero,beq_iff_eq,
    <- Int64.toInt_inj]
  change (if b.toInt - 32 < 0 then (63 : Int64) else
    if 0 < b.toInt - 126 then 63 else if b.toInt = 39 then 63 else b).toInt = _
  repeat' first | split | omega | rfl

private theorem quotedBody (argv : View) (i : Int32) (f : Replies) (n k : Nat) :
    Legal argv (Quote.part argv i f k n) := by
  induction n generalizing k with
  | zero =>
    rw [Quote.part]
    split
    . exact cons (.send _ _ _ (by decide) (by decide)) (cons (.send _ _ _ (by decide) (by decide))
        (cons (.send _ _ _ (by decide) (by decide)) nil))
    exact nil
  | succ n ih =>
    rw [Quote.part]
    dsimp only
    split
    . refine cons (.send _ _ _ ?_ ?_) (cons (.read ..) (ih (k+1)))
      all_goals
        rw [Int64.le_iff_toInt_le,sanitized]
        simp only [Int64.toInt_zero,show (255 : Int64).toInt = 255 from rfl]
        repeat' first | split | omega | rfl
    exact nil

private theorem quote (argv : View) (i : Int32) (f : Replies) :
    Legal argv (Quote.calls argv i f) :=
  cons (.read ..) (cons (.send _ _ _ (by decide) (by decide)) (cons (.send _ _ _ (by decide) (by decide))
    (append (quotedBody _ _ _ _ _) (cons (.send _ _ _ (by decide) (by decide)) nil))))

private theorem sent (fd : Int32) (f : Replies) (offset : Nat) (bs : List UInt8) :
    Legal argv (outputs fd f offset bs) := by
  induction bs with
  | nil => exact nil
  | cons b bs ih =>
    have := b.toNat_lt
    refine cons (.send _ _ _ ?_ ?_) ih
    all_goals
      rw [Int64.le_iff_toInt_le,Int64.toInt_ofNat_of_lt (by omega)]
      simp only [Int64.toInt_zero, show (255 : Int64).toInt = 255 from rfl]
      omega

private theorem accounted (h : Legal argv cs) (limit : Nat) : Accounted limit cs [] := by
  have quiet : cs.filter memory = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hit
    cases h x hit <;> exact fun h => Bool.noConfusion h
  constructor
  . refine .intro {} (.intro ((transfer_iff ..).mpr ?_) rfl)
    rw [quiet]
    exact .nil _
  intro u path
  have empty := (transfer_iff ..).mp path
  rw [quiet] at empty
  cases empty
  exact .intro (.inl rfl) rfl

theorem services (m : Message) (argv : View) (i : Int32) (err q : Replies) (limit : Nat) :
    ServiceTrace.Complete argv limit (m.expected argv i err q).calls [] := by
  have ok : Legal argv (m.expected argv i err q).calls := by
    refine append (append (sent _ _ _ _) ?_) (sent _ _ _ _)
    split
    . exact quote _ _ _
    exact nil
  refine ServiceTrace.complete ?_ ?_ (OutputTrace.Valid.guarantee ?_) (accounted ok limit)
  . intro x hit
    cases ok x hit with
    | read => exact .inr (.inl rfl)
    | send => exact .inr (.inr rfl)
  . intro x hit eq
    cases ok x hit with
    | read => exact .intro _ (.intro _ rfl)
    | send => contradiction
  intro x hit
  cases ok x hit with
  | read => exact trivial
  | send fd b err lo hi =>
    exact .intro lo (.intro hi (by cases err <;> decide))

end Gnosis.Verifier.Cli.OptionCode.Exit.Message
