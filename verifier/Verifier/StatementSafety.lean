import Verifier.PrefixSafety
import Verifier.Scripted

/-! Pointwise safety rules for the shared statement interpreter. Quantify
the starting store and service state under the desired precondition.
All postconditions range over the actual successor service state. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

variable {S : Type} (step : S -> StreamCall -> S -> Prop) (inv : S -> Prop) (p : Program)

def SafeStmt (ty : Ty) (env : EvalEnv) (s : S) (a : Stmt) (post : EvalResult -> S -> Prop) :=
  forall n, Safe step inv post s (evalStmt {} p ty env n a)

def SafeExpr (env : EvalEnv) (s : S) (e : Expr) (post : Value -> S -> Prop) :=
  forall n, Safe step inv post s (evalExpr {} p env n e)

def SafeArgs (env : EvalEnv) (s : S) (args : List Expr) (post : List Value -> S -> Prop) :=
  forall n, Safe step inv post s (evalExprList {} p env n args)

variable {step inv p} {ty : Ty} {env : EvalEnv} {s t : S} {a b : Stmt} {e : Expr}
  {post : EvalResult -> S -> Prop} {q : Value -> S -> Prop}

theorem SafeArgs.nil {r : List Value -> S -> Prop} (before : inv s) (ok : r [] s) :
    SafeArgs step inv p env s [] r := by
  intro n; rw [evalExprList]; exact .done before ok

theorem SafeArgs.cons {r : List Value -> S -> Prop} {es : List Expr}
    (head : SafeExpr step inv p env s e q)
    (tail : forall v t, inv t -> q v t ->
      SafeArgs step inv p env t es (fun vs u => r (v :: vs) u)) :
    SafeArgs step inv p env s (e :: es) r := by
  intro n
  cases n <;> rw [evalExprList]
  . exact .limit (head 0).invariant .args
  . rename_i n
    exact (head n).bind fun v t ht hv =>
      (tail v t ht hv n).bind fun _ _ hu ok => .done hu ok

theorem SafeExpr.value {v : Value} (before : inv s)
    (eval : forall n, evalExpr {} p env (n+1) e = pure v) (ok : q v s) :
    SafeExpr step inv p env s e q := by
  intro n
  cases n with
  | zero => rw [evalExpr]; exact .limit before .expr
  | succ n => rw [eval]; exact .done before ok

theorem SafeExpr.stream {args : List Expr} {op : StreamOp} {r : List Value -> S -> Prop}
    (values : SafeArgs step inv p env s args r)
    (enabled : forall xs u, inv u -> r xs u -> Enabled step u op xs)
    (valid : forall xs u v t, inv u -> r xs u -> step u (.mk op xs v) t ->
      valueOfType op.signature.result v = true /\ inv t /\ q v t) :
    SafeExpr step inv p env s (.stream op args) q := by
  intro n
  cases n <;> rw [evalExpr]
  . exact .limit (values 0).invariant .expr
  . rename_i n
    exact (values n).bind fun xs u hu values =>
      .service hu (enabled xs u hu values) (fun v t => valid xs u v t hu values)

theorem SafeExpr.unary {op : UnOp} {r : Value -> S -> Prop}
    (arg : SafeExpr step inv p env s e r)
    (opOk : forall v u, inv u -> r v u -> exists w, evalUnary op v = pure w /\ q w u) :
    SafeExpr step inv p env s (.unary op e) q := by
  intro n
  cases n <;> rw [evalExpr]
  . exact .limit (arg 0).invariant .expr
  . rename_i n
    apply (arg n).bind
    intro v u hu hv
    let .intro w (.intro eq ok) := opOk v u hu hv
    rw [eq]; exact .done hu ok

theorem SafeExpr.binary {op : BinOp} {f : Expr} {r : Value -> S -> Prop}
    {right : Value -> S -> Value -> S -> Prop}
    (lhs : SafeExpr step inv p env s e r)
    (rhs : forall x u, inv u -> r x u -> SafeExpr step inv p env u f (right x u))
    (opOk : forall x u y t, inv u -> r x u -> inv t -> right x u y t ->
      exists z, evalBinary op x y = pure z /\ q z t) :
    SafeExpr step inv p env s (.binary op e f) q := by
  intro n
  cases n <;> rw [evalExpr]
  . exact .limit (lhs 0).invariant .expr
  . rename_i n
    apply (lhs n).bind
    intro x u hu hx
    apply (rhs x u hu hx n).bind
    intro y t ht hy
    let .intro z (.intro eq ok) := opOk x u y t hu hx ht hy
    rw [eq]; exact .done ht ok

namespace SafeStmt

theorem consequence {next : EvalResult -> S -> Prop}
    (h : SafeStmt step inv p ty env s a post)
    (f : forall z t, inv t -> post z t -> next z t) :
    SafeStmt step inv p ty env s a next := fun n => (h n).consequence f

theorem seq {mid : EvalEnv -> S -> Prop}
    (first : SafeStmt step inv p ty env s a (fun r t => match r with
      | .continued out => mid out t | .returned v => post (.returned v) t))
    (second : forall out t, inv t -> mid out t -> SafeStmt step inv p ty out t b post) :
    SafeStmt step inv p ty env s (.seq a b) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (first 0).invariant .stmt
  . rename_i n
    apply (first n).bind
    intro z u hu hz
    cases z with
    | continued out => exact second out u hu hz n
    | returned => exact .done hu hz

theorem ret (term : SafeExpr step inv p env s e q)
    (check : forall v t, inv t -> q v t -> valueOfType ty v = true /\ post (.returned v) t) :
    SafeStmt step inv p ty env s (.return e) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (term 0).invariant .stmt
  . rename_i n
    apply (term n).bind
    intro v t ht hv
    have ok := check v t ht hv
    simp only [requireValue, ok.1, ite_true, pure_bind]
    exact .done ht ok.2

theorem effect (term : SafeExpr step inv p env s e q)
    (next : forall v t, inv t -> q v t -> SafeStmt step inv p ty env t a post) :
    SafeStmt step inv p ty env s (.effect e a) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (term 0).invariant .stmt
  . rename_i n
    exact (term n).bind fun v t ht hv => next v t ht hv n

theorem discard (term : SafeExpr step inv p env s e q)
    (ok : forall v t, inv t -> q v t -> post (.continued env) t) :
    SafeStmt step inv p ty env s (.discard e) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (term 0).invariant .stmt
  . rename_i n
    change Safe _ _ _ _ ((evalExpr {} p env n e >>= fun _ => pure ()) >>= fun _ =>
      (pure (.continued env) : Eval EvalResult))
    rw [bind_assoc]
    exact (term n).bind fun v t ht hv => .done ht (ok v t ht hv)

theorem assign {name : String} (term : SafeExpr step inv p env s e q)
    (ok : forall v t, inv t -> q v t ->
      exists out, env.assign name v = some out /\ post (.continued out) t) :
    SafeStmt step inv p ty env s (.assign name e) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (term 0).invariant .stmt
  . rename_i n
    apply (term n).bind
    intro v t ht hv
    let .intro out (.intro hit valid) := ok v t ht hv
    rw [hit]; exact .done ht valid

theorem branch (guard : SafeExpr step inv p env s e q)
    (branches : forall v t, inv t -> q v t -> match v with
      | .bool true => SafeStmt step inv p ty env t a post
      | .bool false => SafeStmt step inv p ty env t b post
      | _ => False) :
    SafeStmt step inv p ty env s (.ite e a b) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (guard 0).invariant .stmt
  . rename_i n
    apply (guard n).bind
    intro v t ht hv
    have ok := branches v t ht hv
    cases v <;> try contradiction
    rename_i flag
    cases flag <;> exact ok n

theorem binding {name : String} (term : SafeExpr step inv p env s e q)
    (body : forall v t, inv t -> q v t ->
      SafeStmt step inv p ty (env.bind name v) t a (fun z => post z.leaveScope)) :
    SafeStmt step inv p ty env s (.bind name e a) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (term 0).invariant .stmt
  . rename_i n
    exact (term n).bind fun v t ht hv =>
      (body v t ht hv n).bind fun _ _ hu hz => .done hu hz

theorem localSlot {name : String} {kind : Ty} (term : SafeExpr step inv p env s e q)
    (body : forall v t, inv t -> q v t -> valueOfType kind v = true /\
      SafeStmt step inv p ty (env.bind name v) t a (fun z => post z.leaveScope)) :
    SafeStmt step inv p ty env s (.local name kind e a) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (term 0).invariant .stmt
  . rename_i n
    apply (term n).bind
    intro v t ht hv
    have ok := body v t ht hv
    simp only [requireValue, ok.1, ite_true, pure_bind]
    exact (ok.2 n).bind fun _ _ hu hz => .done hu hz

/-- An ordinary call receives its own locals. The continuation can only
use the result and the updated service state. A callee may not fall through. -/
theorem invoke {target : Target} {f : Expr} {name : String}
    {right : Value -> S -> Value -> S -> Prop}
    {result : Value -> S -> Prop}
    (first : SafeExpr step inv p env s e q)
    (second : forall x u, inv u -> q x u -> SafeExpr step inv p env u f (right x u))
    (callee : forall x u y t, inv u -> q x u -> inv t -> right x u y t ->
      SafeStmt step inv p .i32 (target.frame x y) t a (fun z w => match z with
        | .continued _ => False | .returned v => result v w))
    (next : forall v w, inv w -> result v w ->
      SafeStmt step inv p ty (env.bind name v) w b (fun z => post z.leaveScope)) :
    SafeStmt step inv p ty env s (.invoke target e f name a b) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit (first 0).invariant .stmt
  . rename_i n
    apply (first n).bind
    intro x u hu hx
    apply (second x u hu hx n).bind
    intro y t ht hy
    apply (callee x u y t hu hx ht hy n).bind
    intro z w hw hz
    cases z with
    | continued => contradiction
    | returned v => exact (next v w hw hz n).bind fun _ _ hi ok => .done hi ok

/-- The loop invariant is restored only on a continuing body. The guard
may consume resources on both exits. A return skips the continuation. -/
theorem loop {invariant : EvalEnv -> S -> Prop} {test : EvalEnv -> Value -> S -> Prop}
    (start : inv s) (initial : invariant env s)
    (guard : forall g u, inv u -> invariant g u -> SafeExpr step inv p g u e (test g))
    (branches : forall g v t, inv t -> test g v t -> match v with
      | .bool true => SafeStmt step inv p ty g t a (fun z w => match z with
        | .continued out => invariant out w | .returned x => post (.returned x) w)
      | .bool false => SafeStmt step inv p ty g t b post
      | _ => False) :
    SafeStmt step inv p ty env s (.whileDo e a b) post := by
  intro n
  cases n <;> rw [evalStmt]
  . exact .limit start .stmt
  . rename_i n
    suffices forall k g u, inv u -> invariant g u ->
        Safe step inv post u (evalStmt.loop {} p ty n e a b k g) from
      this n env s start initial
    intro k
    induction k with
    | zero => intro g u hu _; rw [evalStmt.loop.eq_1]; exact .limit hu .loop
    | succ k ih =>
      intro g u hu h
      rw [evalStmt.loop.eq_2]
      apply (guard g u hu h n).bind
      intro v t ht hv
      have ok := branches g v t ht hv
      cases v <;> try contradiction
      rename_i flag
      cases flag with
      | false => exact ok n
      | true =>
        apply (ok n).bind
        intro z w hw hz
        cases z with
        | continued out => exact ih out w hw hz
        | returned => exact .done hw hz

/-- A postcondition for *every* successful SL execution whose consumed
prefix follows the service. The caller may have supplied unused replies. -/
theorem finishes {cs used rest : Calls} {z : EvalResult}
    (h : SafeStmt step inv p ty env s a post) (scope : Supported a)
    (proof : Finishes ty a env cs z rest)
    (split : cs = used ++ rest) (path : Api.Path step s used t) :
    inv t /\ post z t := by
  subst cs
  let .intro n evidence := bounded.mp proof
  have run := (atFuel scope p n).mp evidence
  have closed := (Scripted.statements p n a env scope).trim (used := used) (rest := rest) run
  let .intro _ (.intro valid obs) := (h n).observe path closed rfl
  cases obs with
  | done ok => exact .intro valid ok

theorem withEffects {R : Api.Slots} {theory : Api.Program R} {slot : Slot R [U]}
    {encode : S -> Data} {cs rest : Calls} {z : EvalResult}
    (h : SafeStmt step inv p ty env s a post) (scope : Supported a)
    (service : Agreement theory slot encode step)
    (proof : WithEffects theory slot (encode s) (encode t) ty a env cs z rest) :
    inv t /\ post z t := by
  let .intro run (.intro _ (.intro split path)) := (service.exact ..).mp proof
  exact h.finishes scope run split path

end SafeStmt

end Gnosis.Verifier.Stream.Statement
