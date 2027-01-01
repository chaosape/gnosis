import Verifier.FiniteExpression

/-! Check a block under every incoming caller frame. Assignments can
update known locals. A call starts from its actual parameter frame.
Each loop checks its starting configuration and every proposed extra
head. A continuing iteration must restore one of those configurations. -/
namespace Gnosis.Verifier.Stream.Statement.Finite
open Gnosis.Language

variable {S : Type} {d : Table S} {step : S -> StreamCall -> S -> Prop}
  {p : Program} {env : EvalEnv} {s : S} {x : String} {v : Value}

private theorem update {a b : List (Prod String Value)} (tail : EvalEnv)
    (hit : EvalEnv.assign.go x v a = some b) :
    EvalEnv.assign.go x v (a ++ tail.locals) = some (b ++ tail.locals) := by
  induction a generalizing b with
  | nil => cases hit
  | cons head rest ih =>
    rw [List.cons_append, EvalEnv.assign.go]
    rw [EvalEnv.assign.go] at hit
    split at hit <;> rename_i h <;> simp only [h, ite_true]
    . cases hit; rfl
    . cases eq : EvalEnv.assign.go x v rest with
      | none => rw [eq] at hit; cases hit
      | some r =>
        rw [eq] at hit
        cases hit
        rw [ih eq]
        rfl

theorem assign {out : EvalEnv} (tail : EvalEnv) (hit : env.assign x v = some out) :
    (extend env tail).assign x v = some (extend out tail) := by
  unfold EvalEnv.assign at *
  cases eq : EvalEnv.assign.go x v env.locals with
  | none => rw [eq] at hit; cases hit
  | some r =>
    rw [eq] at hit
    cases hit
    simp only [extend, update tail eq]

def frame (tail : EvalEnv) : EvalResult -> EvalResult
  | .continued g => .continued (extend g tail)
  | .returned x => .returned x

def framed (tail : EvalEnv) (q : Test S EvalResult) (z : EvalResult) (s : S) :=
  exists y, z = frame tail y /\ q y s = true

def leave (q : Test S EvalResult) : Test S EvalResult
  | .continued (.mk []), _ => false
  | z, t => q z.leaveScope t

private theorem pop {tail : EvalEnv} {q : Test S EvalResult} {z : EvalResult}
    (ok : framed tail (leave q) z s) : framed tail q z.leaveScope s := by
  let .intro y (.intro eq hit) := ok
  subst z
  refine .intro y.leaveScope (.intro ?_ ?_)
  all_goals
    cases y with
    | returned => first | rfl | exact hit
    | continued g => cases g with
      | mk xs => cases xs <;> first | contradiction | rfl | exact hit

variable [DecidableEq S]

private def back (heads : Heads S) (q : Test S EvalResult) : Test S EvalResult
  | .continued out, u => decide (Membership.mem heads (out.locals,u))
  | .returned v, u => q (.returned v) u

def stmt (d : Table S) (ty : Ty) (env : EvalEnv) (s : S)
    (a : Stmt) (q : Test S EvalResult) : Bool :=
  match a with
  | .return e => expr d env s e fun v t => valueOfType ty v && q (.returned v) t
  | .discard e => expr d env s e fun _ t => q (.continued env) t
  | .assign x e => expr d env s e fun v t => (env.assign x v).any (fun g => q (.continued g) t)
  | .bind x e b => expr d env s e fun v t => stmt d ty (env.bind x v) t b (leave q)
  | .local x kind e b => expr d env s e fun v t =>
    valueOfType kind v && stmt d ty (env.bind x v) t b (leave q)
  | .effect e b => expr d env s e fun _ t => stmt d ty env t b q
  | .seq a b => stmt d ty env s a fun z t =>
    match z with
    | .continued out => stmt d ty out t b q
    | .returned v => q (.returned v) t
  | .ite e a b => expr d env s e fun v t =>
    match v with
    | .bool true => stmt d ty env t a q
    | .bool false => stmt d ty env t b q
    | _ => false
  | .whileDo e a b =>
    let heads := (env.locals,s) :: d.heads
    heads.all fun row => expr d (.mk row.1) row.2 e fun v t =>
      match v with
      | .bool true => stmt d ty (.mk row.1) t a (back heads q)
      | .bool false => stmt d ty (.mk row.1) t b q
      | _ => false
  | .invoke target a b name fn k => expr d env s a fun x u =>
    expr d env u b fun y t =>
      stmt d .i32 (target.frame x y) t fn fun z w =>
        match z with
        | .continued _ => false
        | .returned v => stmt d ty (env.bind name v) w k (leave q)
  | .unresolved => false

theorem stmt_safe (service : Covers d.moves step) {ty : Ty} {a : Stmt} (tail : EvalEnv)
    {q : Test S EvalResult} (before : allowed d s) (ok : stmt d ty env s a q = true) :
    SafeStmt step (allowed d) p ty (extend env tail) s a (framed tail q) := by
  induction a generalizing env s ty tail q <;> rw [stmt] at ok
  case discard =>
    exact .discard (expr_safe service tail before ok)
      (fun _ _ _ got => .intro (.continued env) (.intro rfl got))
  case assign x e =>
    apply SafeStmt.assign (expr_safe service tail before ok)
    intro v t _ got
    cases hit : env.assign x v with
    | none => simp [pass, hit] at got
    | some g =>
      simp only [pass, hit] at got
      exact .intro _ (.intro (assign tail hit) (.intro (.continued g) (.intro rfl got)))
  case bind x e a ih =>
    apply SafeStmt.binding (expr_safe service tail before ok)
    intro v t ht got
    exact (ih (env := env.bind x v) tail ht got).consequence fun _ _ _ hit => pop hit
  case effect e b ih =>
    apply SafeStmt.effect (expr_safe service tail before ok)
    exact fun _ _ ht got => ih tail ht got
  case seq a b left right =>
    let go : Test S EvalResult := fun z t => match z with
      | .continued out => stmt d ty out t b q
      | .returned v => q (.returned v) t
    apply SafeStmt.seq (mid := fun g t => exists u, g = extend u tail /\ stmt d ty u t b q = true)
    . apply (left (q := go) tail before ok).consequence
      intro z t _ got
      let .intro y (.intro eq hit) := got
      subst z
      cases y with
      | continued u => exact .intro u (.intro rfl hit)
      | returned v => exact .intro (.returned v) (.intro rfl hit)
    . intro g t ht ready
      let .intro u (.intro eq hit) := ready
      rw [eq]
      exact right tail ht hit
  case ite e a b left right =>
    apply SafeStmt.branch (expr_safe service tail before ok)
    intro v t ht hit
    cases v <;> try contradiction
    rename_i flag
    cases flag
    . exact right tail ht hit
    . exact left tail ht hit
  case whileDo e a b body after =>
    let heads := (env.locals,s) :: d.heads
    let condition : EvalEnv -> Test S Value := fun u v t => match v with
      | .bool true => stmt d ty u t a (back heads q)
      | .bool false => stmt d ty u t b q
      | _ => false
    apply SafeStmt.loop
      (invariant := fun g u => exists e, g = extend e tail /\ List.Mem (e.locals,u) heads)
      (test := fun g v t => exists e, g = extend e tail /\ condition e v t = true)
      before (.intro env (.intro rfl (.head _)))
    . intro g u hu ready
      let .intro known (.intro eq hit) := ready
      subst g
      have checked : expr d known u e (condition known) = true :=
        (List.all_eq_true.mp ok) (known.locals,u) hit
      intro n
      apply (expr_safe (p := p) service tail hu checked n).consequence
      exact fun _ _ _ got => .intro known (.intro rfl got)
    . intro g v t ht h
      let .intro known (.intro eq got) := h
      subst g
      cases v <;> try contradiction
      rename_i flag
      cases flag
      . exact after (env := known) tail ht got
      . apply (body (env := known) (q := back heads q) tail ht got).consequence
        intro z u _ ready
        let .intro y (.intro eq hit) := ready
        subst z
        cases y with
        | returned v => exact .intro (.returned v) (.intro rfl hit)
        | continued out =>
          exact .intro out (.intro rfl (of_decide_eq_true (p := Membership.mem heads (out.locals,u)) hit))
  case invoke target a b name fn k callee next =>
    let run : Test S EvalResult := fun z w => match z with
      | .continued _ => false
      | .returned v => stmt d ty (env.bind name v) w k (leave q)
    apply SafeStmt.invoke
      (right := fun x _ y t => stmt d .i32 (target.frame x y) t fn run = true)
      (result := fun v w => stmt d ty (env.bind name v) w k (leave q) = true)
      (expr_safe service tail before ok)
    . exact fun _ _ hu got => expr_safe service tail hu got
    . intro x u y t _ _ ht got
      have inner := callee (ty := .i32) (env := target.frame x y) (q := run) {} ht got
      rw [show extend (target.frame x y) {} = target.frame x y by simp [extend]] at inner
      apply inner.consequence
      intro z w _ ready
      let .intro r (.intro eq hit) := ready
      subst z
      cases r <;> first | contradiction | exact hit
    . intro v w hw hit
      exact (next tail hw hit).consequence fun _ _ _ got => pop got
  case unresolved => contradiction
  . rename_i x kind e a ih
    apply SafeStmt.localSlot (expr_safe service tail before ok)
    intro v t ht got
    have h := Bool.and_eq_true_iff.mp got
    exact .intro h.1 ((ih (env := env.bind x v) tail ht h.2).consequence fun _ _ _ hit => pop hit)
  .
    apply SafeStmt.ret (expr_safe service tail before ok)
    intro v t _ got
    have h := Bool.and_eq_true_iff.mp got
    exact .intro h.1 (.intro (.returned v) (.intro rfl h.2))


end Gnosis.Verifier.Stream.Statement.Finite
