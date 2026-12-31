import Verifier.StreamPrimitive

/-! Increasing either fuel counter preserves a successful interpreter
execution. No source shape hypotheses, operational proof or protocol
assumptions enter this lemma. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Primitive

private def Extends {A : Type} (a b : Eval A) :=
  forall s v t, Success a s v t -> Success b s v t

private theorem same {A : Type} (m : Eval A) : Extends m m := fun _ _ _ h => h

private theorem impossible {A : Type} (msg : String) (m : Eval A) :
    Extends (failEval msg) m := by
  intro _ _ _ h
  exact ((fail_iff ..).mp h).elim

private theorem next {A B : Type} {a b : Eval A} {f g : A -> Eval B}
    (h : Extends a b) (k : forall v, Extends (f v) (g v)) :
    Extends (a >>= f) (b >>= g) := by
  intro s v t run
  rw [bind_iff] at run
  let .intro x (.intro u (.intro left right)) := run
  exact (bind_iff ..).mpr (.intro x (.intro u (.intro (h _ _ _ left) (k x _ _ _ right))))

variable {p : Program} {script : Script} {ty : Ty} {env : EvalEnv}
  {n m : Nat} {c : Expr} {a b : Stmt}

private theorem expressions (script : Script) (p : Program) (env : EvalEnv) (le : n <= m) :
    (forall e, Extends (evalExpr script p env n e) (evalExpr script p env m e)) /\
    (forall es, Extends (evalExprList script p env n es) (evalExprList script p env m es)) := by
  induction n generalizing m with
  | zero =>
    constructor
    . intro e; rw [evalExpr]; exact impossible _ _
    . intro es
      cases es with
      | nil => simp only [evalExprList]; exact same _
      | cons => rw [evalExprList]; exact impossible _ _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have smaller := ih (Nat.le_of_succ_le_succ le)
      constructor
      . intro e
        cases e <;> simp only [evalExpr]
        all_goals first
          | exact same _
          | exact next (smaller.1 _) (fun _ => same _)
          | exact next (smaller.1 _) (fun _ => next (smaller.1 _) (fun _ => same _))
          | exact next (smaller.2 _) (fun _ => same _)
      . intro es
        cases es <;> simp only [evalExprList]
        . exact same _
        . exact next (smaller.1 _) (fun _ => next (smaller.2 _) (fun _ => same _))

private theorem loop (le : n <= m)
    (child : forall env stmt, Extends (evalStmt script p ty env n stmt)
      (evalStmt script p ty env m stmt)) {k j : Nat} (bound : k <= j) :
    Extends (evalStmt.loop script p ty n c a b k env)
      (evalStmt.loop script p ty m c a b j env) := by
  induction k generalizing j env with
  | zero => rw [evalStmt.loop.eq_1]; exact impossible _ _
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [evalStmt.loop.eq_2, evalStmt.loop.eq_2]
      apply next ((expressions _ _ _ le).1 _)
      intro v
      cases v <;> try exact same _
      rename_i flag
      cases flag
      . exact child _ _
      . apply next (child _ _)
        intro z
        cases z
        . exact ih (Nat.le_of_succ_le_succ bound)
        . exact same _

theorem fuel {s t : RuntimeState} {z : EvalResult} (le : n <= m)
    (h : Success (evalStmt script p ty env n a) s z t) :
    Success (evalStmt script p ty env m a) s z t := by
  suffices Extends (evalStmt script p ty env n a) (evalStmt script p ty env m a) from this s z t h
  clear h
  induction n generalizing m env a ty with
  | zero => rw [evalStmt.eq_1]; exact impossible _ _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have bound := Nat.le_of_succ_le_succ le
      have expr := (expressions script p env bound).1
      cases a <;> simp only [evalStmt]
      case whileDo => exact loop bound (fun _ _ => ih bound) bound
      case ite =>
        apply next (expr _)
        intro v
        cases v <;> try exact same _
        rename_i flag
        cases flag <;> exact ih bound
      case seq =>
        apply next (ih bound)
        intro r
        cases r
        . exact ih bound
        . exact same _
      case invoke =>
        apply next (expr _)
        intro x
        apply next (expr _)
        intro y
        apply next (ih bound)
        intro r
        cases r
        . exact same _
        . exact next (ih bound) (fun _ => same _)
      case discard => exact next (next (expr _) (fun _ => same _)) (fun _ => same _)
      all_goals first
        | exact same _
        | exact next (expr _) (fun _ => same _)
        | exact next (expr _) (fun _ => ih bound)
        | exact next (expr _) (fun _ => next (ih bound) (fun _ => same _))
        | exact next (expr _) (fun _ =>
            next (same _) (fun _ => next (ih bound) (fun _ => same _)))

end Gnosis.Verifier.Stream.Statement
