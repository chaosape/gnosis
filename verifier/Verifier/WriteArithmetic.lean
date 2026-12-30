import Verifier.StreamExpression
import Verifier.StatementAgreement

/-! Arithmetic in loop certificates uses the same wrapping i64 operations
as the implementation. The three indeterminates stand for bytes already
sent, bytes left in this chunk and the result of the current write. -/
namespace Gnosis.Verifier.Stream.Copy.Arithmetic
open Gnosis.Language

structure Form where
  sent : Int64
  pending : Int64
  amount : Int64
  bias : Int64
  deriving DecidableEq

namespace Form

def const (c : Int64) : Form := .mk 0 0 0 c
def position : Form := .mk 1 0 0 0
def remaining : Form := .mk 0 1 0 0
def result : Form := .mk 0 0 1 0

def add (a b : Form) : Form :=
  .mk (a.sent + b.sent) (a.pending + b.pending) (a.amount + b.amount) (a.bias + b.bias)
def sub (a b : Form) : Form :=
  .mk (a.sent - b.sent) (a.pending - b.pending) (a.amount - b.amount) (a.bias - b.bias)

def eval (s r k : Int64) (a : Form) : Int64 :=
  a.sent * s + a.pending * r + a.amount * k + a.bias

variable {s r k : Int64}

@[simp] theorem literal (c : Int64) : eval s r k (const c) = c := by simp [eval, const]
@[simp] theorem pos : eval s r k position = s := by simp [eval, position]
@[simp] theorem rem : eval s r k remaining = r := by simp [eval, remaining]
@[simp] theorem amt : eval s r k result = k := by simp [eval, result]

@[simp] theorem plus (a b : Form) : eval s r k (a.add b) = eval s r k a + eval s r k b := by
  simp only [eval, add, Int64.add_mul]
  ac_rfl

@[simp] theorem minus (a b : Form) : eval s r k (a.sub b) = eval s r k a - eval s r k b := by
  simp only [eval, sub, Int64.sub_mul]
  simp only [Int64.sub_eq_add_neg, Int64.neg_add]
  ac_rfl

end Form

inductive Term (V : Type) where
  | var (v : V)
  | num (n : Int64)
  | add (x y : Term V)
  | sub (x y : Term V)

namespace Term
variable {V : Type}

def expr (name : V -> String) : Term V -> Expr
  | .var v => .var (name v)
  | .num n => .i64Lit n
  | .add x y => .binary .i64Add (expr name x) (expr name y)
  | .sub x y => .binary .i64Sub (expr name x) (expr name y)

def normalize (ctx : V -> Form) : Term V -> Form
  | .var v => ctx v
  | .num n => .const n
  | .add x y => (normalize ctx x).add (normalize ctx y)
  | .sub x y => (normalize ctx x).sub (normalize ctx y)

theorem pureExpr (t : Term V) (name : V -> String) : StreamOnly (t.expr name) := by
  induction t <;> simp_all [expr, StreamOnly]

theorem calculates (t : Term V) {ctx : V -> Form} {name : V -> String}
    {env : EvalEnv} {s r k : Int64} {cs : Calls}
    (lookup : forall v, env.lookup? (name v) = some (.i64 (Form.eval s r k (ctx v)))) :
    Calculates (t.expr name) env cs (.i64 (Form.eval s r k (t.normalize ctx))) cs := by
  induction t with
  | var v => exact .var (lookup v)
  | num n => rw [normalize, Form.literal]; exact .i64
  | add a b ih jh => rw [normalize, Form.plus]; exact .add64 ih jh
  | sub a b ih jh => rw [normalize, Form.minus]; exact .sub64 ih jh

end Term
end Gnosis.Verifier.Stream.Copy.Arithmetic
