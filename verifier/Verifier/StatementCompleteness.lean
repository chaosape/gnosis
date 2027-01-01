import Verifier.StatementReflection

/-! Build a single quoted SL derivation for every
successful run in the stream language, with the same depth and loop
budget. The interpreter is used only in the comparison theorems. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object
open Embedded (calls Consumes)
open Primitive (Success bind_iff fail_iff pure_iff require_iff)

variable {p : Program} {n : Nat} {ty : Ty} {env : EvalEnv} {s t : RuntimeState}
  {z : EvalResult} {c : Expr} {a b : Stmt}

private def Represents (p : Program) (ty : Ty) (n : Nat) (a : Stmt) :=
  forall {env s z t}, Success (evalStmt {} p ty env n a) s z t ->
    Statements.RunAt n (code ty a) (store env)
      (calls s.remainingCalls) (result z) (calls t.remainingCalls) /\ Consumes s t

private theorem consume {v : Value} (scope : StreamOnly c)
    (h : Success (evalExpr {} p env n c) s v t) : Consumes s t :=
  ((Embedded.exact p env n c s v t).mpr (.intro scope h)).2

private theorem encodeLoop (scope : StreamOnly c)
    (body : Represents p ty n a) (after : Represents p ty n b) (k : Nat)
    (h : Success (evalStmt.loop {} p ty n c a b k env) s z t) :
    Statements.Loop n k (Embedded.code c) (code ty a) (code ty b)
      (store env) (calls s.remainingCalls) (result z) (calls t.remainingCalls) /\ Consumes s t := by
  induction k generalizing env s with
  | zero => rw [evalStmt.loop.eq_1, fail_iff] at h; contradiction
  | succ k ih =>
    rw [evalStmt.loop.eq_2, bind_iff] at h
    let .intro v (.intro u (.intro test work)) := h
    cases v <;> try exact ((fail_iff ..).mp work).elim
    rename_i flag
    cases flag with
    | false =>
      have follow := after work
      refine .intro ?_ ((consume scope test).trans follow.2)
      exact Statements.loopStep.mpr (.intro _ (.inl (.intro (encodeExpr scope test) follow.1)))
    | true =>
      rw [bind_iff] at work
      let .intro r (.intro w (.intro child rest)) := work
      have first := body child
      have frame := (consume scope test).trans first.2
      cases r with
      | continued next =>
        have tail := ih rest
        refine .intro ?_ (frame.trans tail.2)
        exact Statements.loopStep.mpr (.intro _ (.inr (.intro (encodeExpr scope test)
          (.inl (.intro (store next) (.intro _ (.intro first.1 tail.1)))))))
      | returned v =>
        let .intro val eq := (pure_iff ..).mp rest
        rw [val, eq]
        refine .intro ?_ frame
        exact Statements.loopStep.mpr (.intro _ (.inr (.intro (encodeExpr scope test)
          (.inr (.intro (valueCode v) (.intro rfl first.1))))))

private theorem encode (p : Program) (n : Nat) (scope : Supported a) (ty : Ty) :
    Represents p ty n a := by
  induction n generalizing a ty with
  | zero => intro _ _ _ _ h; rw [evalStmt.eq_1, fail_iff] at h; contradiction
  | succ n ih =>
    intro env s z t h
    cases a <;> rw [Supported] at scope
    case unresolved => exact scope.elim
    case bind x e body =>
      rw [evalStmt.eq_3, bind_iff] at h
      let .intro v (.intro u (.intro expr more)) := h
      rw [bind_iff] at more
      let .intro r (.intro w (.intro child exit)) := more
      let .intro eq endAt := (pure_iff ..).mp exit
      rw [eq, endAt]
      have inside := ih scope.2 ty child
      refine .intro ?_ ((consume scope.1 expr).trans inside.2)
      exact Statements.bindAt.mpr (.intro _ (.intro _ (.intro (result r)
        (.intro (encodeExpr scope.1 expr) (.intro inside.1 ((pop r _).mpr rfl))))))
    . rename_i x target e body
      rw [evalStmt.eq_4, bind_iff] at h
      let .intro v (.intro u (.intro expr more)) := h
      rw [bind_iff] at more
      let .intro v' (.intro u' (.intro guard work)) := more
      let .intro check (.intro same sameState) := (require_iff ..).mp guard
      subst v' u'
      rw [bind_iff] at work
      let .intro r (.intro w (.intro child exit)) := work
      let .intro eq endAt := (pure_iff ..).mp exit
      rw [eq, endAt]
      have inside := ih scope.2 ty child
      let .intro d shape := (typed target v).mpr check
      refine .intro ?_ ((consume scope.1 expr).trans inside.2)
      apply Statements.localAt.mpr
      refine .intro d (.intro (calls u.remainingCalls) (.intro (result r) ?_))
      rw [<- shape]
      exact .intro (encodeExpr scope.1 expr) (.intro inside.1 ((pop r _).mpr rfl))
    case assign x e =>
      rw [evalStmt.eq_5, bind_iff] at h
      let .intro v (.intro u (.intro expr work)) := h
      cases eq : env.assign x v with
      | none => rw [eq] at work; exact ((fail_iff ..).mp work).elim
      | some out =>
        rw [eq] at work
        let .intro val endAt := (pure_iff ..).mp work
        rw [val, endAt]
        refine .intro ?_ (consume scope expr)
        have use := (write env x v (store out)).mpr (.intro out (.intro rfl eq))
        exact Statements.assignAt.mpr (.intro (store out)
          (.intro _ (.intro rfl (.intro (encodeExpr scope expr) use))))
    case effect e body =>
      rw [evalStmt.eq_6, bind_iff] at h
      let .intro v (.intro u (.intro expr child)) := h
      have inside := ih scope.2 ty child
      refine .intro ?_ ((consume scope.1 expr).trans inside.2)
      exact Statements.effectAt.mpr (.intro _ (.intro _ (.intro (encodeExpr scope.1 expr) inside.1)))
    case discard e =>
      rw [evalStmt.eq_2] at h
      change Success ((evalExpr {} p env n e >>= fun _ => pure ()) >>= fun _ =>
        (pure (.continued env) : Language.Eval EvalResult)) s z t at h
      simp only [bind_iff, pure_iff] at h
      let .intro _ (.intro u (.intro first (.intro val eq))) := h
      let .intro v (.intro w (.intro expr (.intro _ same))) := first
      rw [val, eq, same]
      refine .intro ?_ (consume scope expr)
      exact Statements.discardAt.mpr (.intro _ (.intro rfl (encodeExpr scope expr)))
    . rename_i e
      rw [evalStmt.eq_7, bind_iff] at h
      let .intro v (.intro u (.intro expr more)) := h
      rw [bind_iff] at more
      let .intro v' (.intro u' (.intro guard work)) := more
      let .intro check (.intro same sameState) := (require_iff ..).mp guard
      subst v' u'
      let .intro val eq := (pure_iff ..).mp work
      rw [val, eq]
      let .intro d shape := (typed ty v).mpr check
      refine .intro ?_ (consume scope expr)
      apply Statements.returnAt.mpr
      exact .intro d (by rw [<- shape]; exact .intro rfl (encodeExpr scope expr))
    case ite c a b =>
      rw [evalStmt.eq_8, bind_iff] at h
      let .intro v (.intro u (.intro test work)) := h
      cases v <;> try exact ((fail_iff ..).mp work).elim
      rename_i flag
      cases flag with
      | true =>
        have inside := ih scope.2.1 ty work
        refine .intro ?_ ((consume scope.1 test).trans inside.2)
        exact Statements.branchAt.mpr (.intro _ (.inl (.intro (encodeExpr scope.1 test) inside.1)))
      | false =>
        have inside := ih scope.2.2 ty work
        refine .intro ?_ ((consume scope.1 test).trans inside.2)
        exact Statements.branchAt.mpr (.intro _ (.inr (.intro (encodeExpr scope.1 test) inside.1)))
    case whileDo c body after =>
      rw [evalStmt.eq_9] at h
      have loop := encodeLoop scope.1 (ih scope.2.1 ty) (ih scope.2.2 ty) n h
      exact .intro (Statements.whileAt.mpr loop.1) loop.2
    case seq a b =>
      rw [evalStmt.eq_10, bind_iff] at h
      let .intro r (.intro u (.intro child next)) := h
      have first := ih scope.1 ty child
      cases r with
      | continued mid =>
        have later := ih scope.2 ty next
        refine .intro ?_ (first.2.trans later.2)
        exact Statements.seqAt.mpr
          (.intro (store mid) (.intro _ (.inl (.intro first.1 later.1))))
      | returned v =>
        let .intro val eq := (pure_iff ..).mp next
        rw [val, eq]
        refine .intro ?_ first.2
        exact Statements.seqAt.mpr
          (.intro (valueCode v) (.intro _ (.inr (.intro rfl (.intro rfl first.1)))))
    case invoke fn a b x callee next =>
      rw [evalStmt.eq_11, bind_iff] at h
      let .intro l (.intro u (.intro left more)) := h
      rw [bind_iff] at more
      let .intro d (.intro w (.intro right call)) := more
      rw [bind_iff] at call
      let .intro val (.intro o (.intro child resume)) := call
      cases val with
      | continued => exact ((fail_iff ..).mp resume).elim
      | returned v =>
        rw [bind_iff] at resume
        let .intro r (.intro y (.intro cont exit)) := resume
        let .intro eq endAt := (pure_iff ..).mp exit
        rw [eq, endAt]
        have one := ih scope.2.2.1 .i32 child
        have two := ih scope.2.2.2 ty cont
        refine .intro ?_ ((consume scope.1 left).trans
          ((consume scope.2.1 right).trans (one.2.trans two.2)))
        apply invokeAt.mpr
        exact .intro _ (.intro _ (.intro _ (.intro _ (.intro (valueCode v)
          (.intro _ (.intro (result r) (.intro (encodeExpr scope.1 left) (.intro (encodeExpr scope.2.1 right)
            (.intro (by rw [callFrame_values]; exact one.1) (.intro two.1 ((pop r _).mpr rfl)))))))))))

theorem complete (scope : Supported a)
    (h : Success (evalStmt {} p ty env n a) s z t) :
    Derives ty n a env s.remainingCalls z t.remainingCalls /\ Consumes s t := by
  have path := encode p n scope ty h
  refine .intro ?_ path.2
  unfold Derives
  rw [ApiEmbedding.quoted_iff, Api.adequate]
  exact path.1

theorem exact (scope : Supported a) (p : Program) (ty : Ty) (n : Nat)
    (env : EvalEnv) (s : RuntimeState) (z : EvalResult) (t : RuntimeState) :
    (Derives ty n a env s.remainingCalls z t.remainingCalls /\ Consumes s t) <->
      Success (evalStmt {} p ty env n a) s z t := by
  constructor
  . intro h
    have run := (sound h.1 p).1
    rw [<- h.2.frame] at run
    exact run
  . exact complete scope

end Gnosis.Verifier.Stream.Statement
