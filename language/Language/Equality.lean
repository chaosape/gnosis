import Language.Core

/-! Structural program equality includes every operand and nested call. -/
namespace Gnosis.Language

mutual
private def exprEq (x y : Expr) : Decidable (x = y) := by
  cases x <;> cases y <;> try exact .isFalse (by intro eq; contradiction)
  all_goals try exact .isTrue rfl
  all_goals simp only [Expr.unary.injEq, Expr.binary.injEq, Expr.builtin.injEq,
    Expr.stream.injEq, Expr.var.injEq, Expr.i32Lit.injEq, Expr.i64Lit.injEq,
    Expr.u32Lit.injEq, Expr.boolLit.injEq]
  all_goals try infer_instance
  case unary.unary =>
    rename_i _ a _ b
    letI := exprEq a b
    infer_instance
  case binary.binary =>
    rename_i _ a b _ c d
    letI := exprEq a c
    letI := exprEq b d
    infer_instance
  all_goals
    rename_i _ xs _ ys
    letI := exprsEq xs ys
    infer_instance
private def exprsEq : (xs ys : List Expr) -> Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | [], _ :: _ | _ :: _, [] => .isFalse (by intro eq; contradiction)
  | x :: xs, y :: ys => by
    letI := exprEq x y
    letI := exprsEq xs ys
    simp only [List.cons.injEq]
    infer_instance
end

instance : DecidableEq Expr := exprEq
deriving instance DecidableEq for Stmt
deriving instance DecidableEq for Function
deriving instance DecidableEq for Program

end Gnosis.Language
