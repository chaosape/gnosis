import Verifier.StatementAgreement
import Language.Resolution
import Prover.Reasoning

/-! A finite-state proof rule for branch and assignment blocks. The
state representation can contain arbitrary framed program data. The
rules for reading and writing its observable part are explicit premises. -/
namespace Gnosis.Verifier.Stream.Decision
open Gnosis.Language Gnosis.Prover.Reasoning

/-- Evaluate a propositional invariant in the concrete state model of R.
This decides satisfaction in that model only. -/
def satisfies (facts : Nat -> Bool) : Form -> Bool
  | .atom k => facts k
  | .bottom => false
  | .both l r => satisfies facts l && satisfies facts r
  | .either l r => satisfies facts l || satisfies facts r
  | .arrow l r => !satisfies facts l || satisfies facts r

theorem reflects (facts : Nat -> Bool) (q : Form) :
    satisfies facts q = true <-> q.holds (fun k => facts k = true) := by
  induction q with
  | atom | bottom => simp [satisfies, Form.holds]
  | both _ _ l r | either _ _ l r => simp only [satisfies, Form.holds,
      Bool.and_eq_true, Bool.or_eq_true, l, r]
  | arrow a b l r =>
    rw [satisfies, Form.holds, <- l, <- r]
    cases satisfies facts a <;> simp

theorem forces (facts : Nat -> Bool) (q : Form) :
    satisfies facts q = true <->
      Logic.Reasoning.Higher.Forces (model fun k => facts k = true) ()
        Logic.Reasoning.Higher.Subst.empty q.formula :=
  (reflects facts q).trans (interpretation _ q).symm

inductive Code (K T : Type) where
  | skip
  | set (key : K) (value : T)
  | seq (a b : Code K T)
  | branch (test : T) (yes no : Code K T)

variable {K T S : Type}

structure Syntax (K T : Type) where
  name : K -> String
  expr : T -> Expr

structure Machine (K T S : Type) where
  test : S -> T -> Bool
  put : S -> K -> Bool -> S

def stmt (v : Syntax K T) : Code K T -> Stmt
  | .skip => .discard .unit
  | .set k t => .assign (v.name k) (v.expr t)
  | .seq a b => .seq (stmt v a) (stmt v b)
  | .branch t a b => .ite (v.expr t) (stmt v a) (stmt v b)

def run (v : Machine K T S) (s : S) : Code K T -> S
  | .skip => s
  | .set k t => v.put s k (v.test s t)
  | .seq a b => run v (run v s a) b
  | .branch t a b => if v.test s t then run v s a else run v s b

structure Represents (v : Syntax K T) (m : Machine K T S) (env : S -> EvalEnv) : Prop where
  read : forall s t cs, Calculates (v.expr t) (env s) cs (.bool (m.test s t)) cs
  write : forall s k b, (env s).assign (v.name k) (.bool b) = some (env (m.put s k b))

variable {v : Syntax K T} {m : Machine K T S} {env : S -> EvalEnv} {p : Program} {cs rest : Calls}

theorem sound (h : Represents v m env) (s : S) (code : Code K T) :
    Runs p (stmt v code) (env s) cs (.continued (env (run m s code))) cs := by
  induction code generalizing s with
  | skip => exact .discard .unit
  | set k t => exact .assign (h.read s t cs) (h.write s k _)
  | seq _ _ l r => exact .seq (l s) (r _)
  | branch t a b l r =>
    rw [stmt,run]
    apply Runs.branch (h.read s t cs)
    split
    . exact l s
    . exact r s

def attach (v : Syntax K T) (xs : List (Code K T)) (body : Stmt) :=
  xs.foldr (fun c k => .seq (stmt v c) k) body

theorem before (h : Represents v m env) (s : S) (xs : List (Code K T))
    {body : Stmt} {out : EvalResult}
    (tail : Runs p body (env (xs.foldl (run m) s)) cs out rest) :
    Runs p (attach v xs body) (env s) cs out rest := by
  induction xs generalizing s with
  | nil => exact tail
  | cons x xs ih => exact .seq (sound h s x) (ih _ tail)

theorem supported (p : Program) (ok : forall t, StreamOnly (v.expr t))
    (xs : List (Code K T)) {tail : Stmt}
    (body : Fragment false tail /\ Linking.Resolved p tail) :
    Fragment false (attach v xs tail) /\ Linking.Resolved p (attach v xs tail) := by
  have step (c : Code K T) : Fragment false (stmt v c) /\ Linking.Resolved p (stmt v c) := by
    induction c <;> simp_all [stmt,Fragment,Linking.Resolved,StreamOnly]
  induction xs with
  | nil => exact body
  | cons x xs ih =>
    exact .intro (.intro (step x).1 ih.1) (.intro (step x).2 ih.2)

end Gnosis.Verifier.Stream.Decision
