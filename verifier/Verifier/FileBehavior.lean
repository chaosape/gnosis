import Compiler.BlockAgreement
import Compiler.IRFuel
import Compiler.Fuel
import Verifier.ArgumentProbes

/-! One transfer theorem for arbitrary typed entry services. A response
policy may depend on the entire prior interaction. Two runs may have
different lengths or issue different requests. They must agree only on
the answer to the same request after the same history. -/
namespace Gnosis.Verifier.Stream.File
open Gnosis.Language Gnosis.Compiler.Machine

def Compatible : List Compiler.Machine.Event -> List Compiler.Machine.Event -> Prop
  | a :: xs, b :: ys =>
    a.symbol = b.symbol -> a.args = b.args -> a.answer = b.answer /\ Compatible xs ys
  | _, _ => True

theorem compatibleSelf (es : List Compiler.Machine.Event) : Compatible es es := by
  induction es with
  | nil => exact True.intro
  | cons _ _ ih => exact fun _ _ => .intro rfl ih

/-- Neither the file requests nor its exit status occur in the
environment assumption. In particular an extra call is observable. -/
theorem determine {t : Trace Word} {xs ys : List Compiler.Machine.Event} {x y : Word}
    (done : t.follow xs = some (.done x)) (plan : Fits t ys y)
    (answers : Compatible xs ys) : xs = ys /\ x = y := by
  induction plan generalizing xs with
  | timeout => cases xs <;> simp [Trace.follow] at done
  | done =>
    cases xs with
    | nil => cases done; exact .intro rfl rfl
    | cons => contradiction
  | @ask sym args k w cs v _ ih =>
    cases xs with
    | nil => simp [Trace.follow] at done
    | cons a xs =>
      cases a with
      | mk s as r =>
        simp [Trace.follow] at done
        let .intro eq rest := answers done.1.1.symm done.1.2.symm
        change r = w at eq
        subst r
        let .intro same out := ih done.2 rest
        exact .intro (by rw [done.1.1,done.1.2,same]) out

def Completed (ir entry : String) (argc : Nat) (xs : List Compiler.Machine.Event) (w : Word) :=
  exists fuel, (IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel).bind
    (fun t => t.follow xs) = some (.done w)

/-- At every budget the file follows the expected prefix or exhausts
the budget. Fits has no fault case. -/
def Safe (ir entry : String) (argc : Nat) (expected : List Compiler.Machine.Event) (w : Word) :=
  forall fuel, exists t, IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel = some t /\
    Fits t expected w

/-- Once the finite environment supplies the replies, sufficiently
large budgets always finish. No fairness of an external device is inferred. -/
def Terminates (ir entry : String) (argc : Nat) (expected : List Compiler.Machine.Event) (w : Word) :=
  exists bound, forall fuel, bound <= fuel ->
    (IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel).bind
      (fun t => t.follow expected) = some (.done w)

structure Included (ir entry : String) (argc : Nat) (expected : List Compiler.Machine.Event)
    (w : Word) : Prop where
  safety : Safe ir entry argc expected w
  progress : Terminates ir entry argc expected w
  unique : forall xs x, Completed ir entry argc xs x -> Compatible xs expected ->
    xs = expected /\ x = w

def Realizes (ir entry : String) (row : EntryCase) :=
  exists pre, Statement.Argv.Checks row.argv pre /\
    Included ir entry row.argv.words.length (events (pre ++ row.calls)) (.w32 row.status.toBitVec)

end Gnosis.Verifier.Stream.File

namespace Gnosis.Compiler.Machine.IR

theorem Extends.toBelow {t u : Tree} (h : Extends t u) : Below t u := by
  induction h with
  | timeout => exact .timeout
  | done => exact .done
  | fault => exact .fault
  | ask _ ih => exact .ask ih

end Gnosis.Compiler.Machine.IR

namespace Gnosis.Verifier.Stream.File
open Gnosis.Compiler.Machine

/-- One successful replay on the decoded file determines every
compatible completion. No source program or compiler equation is needed. -/
theorem includedOfReplay {ir entry : String} {m : IR.Module} {argc fuel : Nat}
    {tape : List Event} {result : Word} (dec : IR.decode ir = some m)
    (run : (IR.execute m entry [.w32 (Int32.ofNat argc).toBitVec] fuel).follow tape =
      some (.done result)) : Included ir entry argc tape result := by
  let args := [Word.w32 (Int32.ofNat argc).toBitVec]
  have start (n : Nat) : IR.run ir entry args n = some (IR.execute m entry args n) := by
    simp [IR.run,dec]
  have later (n) (le : fuel <= n) : (IR.execute m entry args n).follow tape = some (.done result) :=
    (IR.executeLater m entry args le).toBelow.complete run
  have safe : Safe ir entry argc tape result := by
    intro n
    exact .intro _ (.intro (start n)
      ((IR.executeLater m entry args (Nat.le_max_left n fuel)).toBelow.fits
        (later _ (Nat.le_max_right n fuel))))
  refine .mk safe (.intro fuel ?_) ?_
  . intro n le
    rw [start n]
    exact later n le
  . intro xs x done compatible
    let .intro n actual := done
    let .intro t (.intro file plan) := safe n
    rw [file] at actual
    exact determine actual plan compatible

end Gnosis.Verifier.Stream.File
