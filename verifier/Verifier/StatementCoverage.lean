import Verifier.StatementExecution

/-! Decide coverage on the linked AST, independently of the parser,
application contract and type checker. This also checks inactive branches
and every embedded callee body. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language

mutual
def expression : Expr -> Bool
  | .builtin _ _ => false
  | .stream _ xs => arguments xs
  | .unary _ e => expression e
  | .binary _ a b => expression a && expression b
  | _ => true

def arguments : List Expr -> Bool
  | [] => true
  | x :: xs => expression x && arguments xs
end

mutual
theorem expression_iff (e : Expr) : expression e = true <-> StreamOnly e := by
  cases e <;> simp only [expression, StreamOnly]
  case unary _ a => exact expression_iff a
  case binary _ a b => rw [Bool.and_eq_true, expression_iff a, expression_iff b]
  case stream _ args => exact arguments_iff args
  all_goals simp

theorem arguments_iff (xs : List Expr) : arguments xs = true <-> StreamArgs xs := by
  cases xs with
  | nil => simp [arguments, StreamArgs]
  | cons a b => rw [arguments, StreamArgs, Bool.and_eq_true, expression_iff a, arguments_iff b]
end

def accepts : Stmt -> Bool
  | .bind _ e s | .local _ _ e s | .effect e s => expression e && accepts s
  | .assign _ e | .discard e | .return e => expression e
  | .ite c a b | .whileDo c a b => expression c && accepts a && accepts b
  | .seq a b => accepts a && accepts b
  | .invoke _ a b _ fn next => expression a && expression b && accepts fn && accepts next
  | .unresolved => false

theorem accepts_iff (s : Stmt) : accepts s = true <-> Supported s := by
  induction s <;> simp [accepts, Supported, expression_iff, *, and_assoc]

def covers (p : Program) := p.functions.all (fun fn => accepts fn.body)

theorem covers_iff (p : Program) :
    covers p = true <-> forall fn, List.Mem fn p.functions -> Supported fn.body := by
  simp [covers, List.all_eq_true, accepts_iff]
  rfl

/-- An accepted function table has an exact return judgment for any
choice of entry, arguments and scripted interactions. This compares
semantics. A separate contract must establish which calls are legal. -/
def Corresponds (p : Program) :=
  forall (name : String) (args : List Value) (cs : Calls) (v : Value) (rest : Calls),
    Returns {p with entry := name} args cs v rest <->
      exists n, forall m, n <= m -> executeWithFuel {p with entry := name} args {} m cs =
        (.returned v, {remainingCalls := rest})

theorem coveredEntry {p : Program} (ok : covers p = true) : Corresponds p := by
  intro name args cs v rest
  apply entry_iff
  intro fn hit
  exact (covers_iff p).mp ok fn (List.mem_of_find?_eq_some hit)

def checkCoverage (p : Program) : Except String (PLift (covers p = true)) :=
  if h : covers p then .ok (.up h)
  else .error "impl: SL stream execution requires resolved calls and excludes legacy builtins"

end Gnosis.Verifier.Stream.Statement
