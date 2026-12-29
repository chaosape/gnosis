import Verifier.ExpressionQuotation

/-! A syntax-derived bound separates insufficient expression depth from
failure at every depth. It bounds expression recursion, never loop iterations. -/
namespace Gnosis.Verifier.Stream.Embedded
open Gnosis.Language

mutual
def depth : Expr -> Nat
  | .unary _ e => depth e + 1
  | .binary _ l r => max (depth l) (depth r) + 1
  | .stream _ es | .builtin _ es => argsDepth es + 1
  | _ => 1

def argsDepth : List Expr -> Nat
  | [] => 0
  | e :: es => max (depth e) (argsDepth es) + 1
end

theorem sufficient (env : EvalEnv) (m : Nat) :
    (forall e s v t, Expression noService env m e s v t ->
      depth e <= m /\ Expression noService env (depth e) e s v t) /\
    (forall es s vs t, Arguments noService env m es s vs t ->
      argsDepth es <= m /\ Arguments noService env (argsDepth es) es s vs t) := by
  induction m with
  | zero =>
    constructor
    . intro _ _ _ _ h; cases h
    . intro es s vs t h
      cases es with
      | nil => exact .intro (Nat.le_refl 0) h
      | cons => cases h
  | succ m ih =>
    constructor
    . intro e s v t h
      cases e <;> rw [Expression] at h <;> simp only [depth]
      case builtin => let .intro _ (.intro _ (.intro _ bad)) := h; cases bad
      case unary =>
        let .intro a (.intro u (.intro child step)) := h
        have first := ih.1 _ _ _ _ child
        exact .intro (Nat.succ_le_succ first.1) (.intro a (.intro u (.intro first.2 step)))
      case binary op l r =>
        let .intro a (.intro u (.intro left (.intro b (.intro w (.intro right step))))) := h
        have one := ih.1 _ _ _ _ left
        have two := ih.1 _ _ _ _ right
        have l' := (weaken (svc := noService) env (Nat.le_max_left (depth l) (depth r))).1 _ _ _ _ one.2
        have r' := (weaken (svc := noService) env (Nat.le_max_right (depth l) (depth r))).1 _ _ _ _ two.2
        exact .intro (Nat.succ_le_succ (Nat.max_le.mpr (.intro one.1 two.1)))
          (.intro a (.intro u (.intro l' (.intro b (.intro w (.intro r' step))))))
      case stream =>
        let .intro vs (.intro u (.intro args step)) := h
        have part := ih.2 _ _ _ _ args
        exact .intro (Nat.succ_le_succ part.1) (.intro vs (.intro u (.intro part.2 step)))
      all_goals exact .intro (Nat.succ_le_succ (Nat.zero_le m)) h
    . intro es s vs t h
      cases es with
      | nil => exact .intro (Nat.zero_le _) h
      | cons e es =>
        let .intro a (.intro u (.intro left (.intro b (.intro w (.intro right step))))) := h
        have one := ih.1 _ _ _ _ left
        have two := ih.2 _ _ _ _ right
        have l := (weaken (svc := noService) env (Nat.le_max_left (depth e) (argsDepth es))).1 _ _ _ _ one.2
        have r := (weaken (svc := noService) env (Nat.le_max_right (depth e) (argsDepth es))).2 _ _ _ _ two.2
        rw [argsDepth]
        exact .intro (Nat.succ_le_succ (Nat.max_le.mpr (.intro one.1 two.1)))
          (.intro a (.intro u (.intro l (.intro b (.intro w (.intro r step))))))

theorem atDepth (env : EvalEnv) (n : Nat) (e : Expr) (cs : Calls) (v : Value) (rest : Calls) :
    Eval env n e cs v rest <-> depth e <= n /\ QuotedExpression e env cs v rest := by
  constructor
  . intro h
    have run := (eval_iff env n e {remainingCalls := cs} v rest).mp h
    exact .intro ((sufficient env n).1 _ _ _ _ run).1 (.intro n h)
  . intro h
    let .intro le (.intro m path) := h
    have run := (eval_iff env m e {remainingCalls := cs} v rest).mp path
    exact (eval_iff env n e {remainingCalls := cs} v rest).mpr
      ((weaken (svc := noService) env le).1 _ _ _ _ ((sufficient env m).1 _ _ _ _ run).2)

theorem rejected (p : Program) (env : EvalEnv) (e : Expr) (s : RuntimeState) (scope : StreamOnly e)
    (n : Nat) (le : depth e <= n) :
    (Not (exists v rest, QuotedExpression e env s.remainingCalls v rest)) <->
    exists msg t, (evalExpr {} p env n e).run s = (.error msg,t) := by
  rw [<- failure p env n e s scope]
  simp only [atDepth, le, true_and]

end Gnosis.Verifier.Stream.Embedded
