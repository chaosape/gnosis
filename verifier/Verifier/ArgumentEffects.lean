import Verifier.StatementEffects
import Libraries.Arguments

/-! Each consumed argByte call must agree with an immutable argument
vector. The comparison theorem inverts arbitrary successor trees. -/
namespace Gnosis.Verifier.Stream.Statement.Argv
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)

def value (argv : View) (i : Int32) (k : Int64) :=
  Int64.ofInt (Arguments.result argv i.toInt k.toInt)

def call (i : Int32) (k r : Int64) : StreamCall :=
  .mk .argByte [.i32 i, .i64 k] (.i64 r)

def read (argv : View) (i : Int32) (k : Int64) := call i k (value argv i k)

def Valid (argv : View) (e : StreamCall) := exists i k, e = read argv i k
def Step (argv : View) (e : StreamCall) (next : View) := argv = next /\ Valid argv e

variable {argv next : View} {i : Int32} {k r : Int64} {e : StreamCall}

theorem value_int (argv : View) (i : Int32) (k : Int64) :
    (value argv i k).toInt = Arguments.result argv i.toInt k.toInt := by
  apply Int64.toInt_ofInt_of_le <;> unfold Arguments.result <;> split
  all_goals first | decide | omega | (rename_i b _; have := b.toNat_lt; omega)

theorem valid : Valid argv (call i k r) <-> r = value argv i k := by
  simp [Valid, read, call, and_assoc]

theorem value_present {b : UInt8} (hit : Arguments.get argv i.toInt k.toInt = some b) :
    (value argv i k).toInt = b.toNat /\ 0 < (value argv i k).toInt := by
  rw [value_int, (Arguments.read_present hit).2]
  have := (Arguments.read_present hit).1
  exact .intro rfl (by omega)

theorem missing : value argv i k = -1 <-> Arguments.get argv i.toInt k.toInt = none := by
  rw [Int64.toInt_inj.symm, value_int]
  unfold Arguments.result
  cases Arguments.get argv i.toInt k.toInt with
  | none => exact .intro (fun _ => rfl) (fun _ => rfl)
  | some b =>
    change ((b.toNat : Int) = -1) <-> _
    simp

theorem agreement :
    Agreement Arguments.theory Arguments.stepSlot Arguments.code Step where
  injective := Arguments.code_inj
  transition := by
    intro s e t
    have enc (i : Int32) (k : Int64) :
        Arguments.call (Scalar.signedCode i.toInt) (Scalar.signedCode k.toInt)
          (Scalar.signedCode (Arguments.result s i.toInt k.toInt)) = Primitive.call (read s i k) := by
      rw [<- value_int]
      rfl
    have inj (x : StreamCall) : Primitive.call e = Primitive.call x <-> e = x :=
      .intro Primitive.call_injective (congrArg _)
    rw [Effects.packet, Arguments.exact]
    simp only [enc, inj, Step, Valid, <- and_assoc, exists_and_right, exists_eq_right']

def Checks (argv : View) (cs : Calls) :=
  forall e, List.Mem e cs -> Valid argv e

theorem allowed (cs : Calls) : Api.Path Step argv cs next <-> argv = next /\ Checks argv cs := by
  induction cs generalizing argv with
  | nil =>
    constructor
    . intro h; cases h; exact .intro rfl (fun _ hit => nomatch hit)
    . intro h; rw [h.1]; exact .nil _
  | cons e es ih =>
    constructor
    . intro h
      cases h with
      | cons step tail =>
        rw [<- step.1] at tail
        refine .intro (ih.mp tail).1 ?_
        intro x hit
        cases hit with
        | head => exact step.2
        | tail _ mem => exact (ih.mp tail).2 x mem
    . intro h
      exact .cons (.intro rfl (h.2 _ (.head _)))
        (ih.mpr (.intro h.1 (fun _ hit => h.2 _ (.tail _ hit))))

def Runs (argv : View) :=
  WithEffects Arguments.theory Arguments.stepSlot (Arguments.code argv) (Arguments.code argv)

variable {ty : Ty} {a : Stmt} {env : EvalEnv} {cs rest : Calls} {z : EvalResult}

theorem exact :
    Runs argv ty a env cs z rest <->
      Finishes ty a env cs z rest /\ exists used, cs = used ++ rest /\ Checks argv used := by
  simp only [Runs, agreement.exact, allowed, true_and]

theorem consumed {prefixCalls : Calls} :
    Runs argv ty a env (prefixCalls ++ rest) z rest <->
      Finishes ty a env (prefixCalls ++ rest) z rest /\ Checks argv prefixCalls := by
  simp only [exact, List.append_cancel_right_eq, exists_eq_left']

theorem eventual (scope : Supported a) (p : Program) :
    Runs argv ty a env cs z rest <->
      (exists n, forall m, n <= m ->
        Primitive.Success (evalStmt {} p ty env m a) {remainingCalls := cs} z
          {remainingCalls := rest}) /\
      exists used, cs = used ++ rest /\ Checks argv used := by
  rw [exact, Statement.eventual scope p]

end Gnosis.Verifier.Stream.Statement.Argv
