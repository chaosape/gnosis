import Verifier.StatementCode

/-! Reflect arbitrary intermediate SL trees. The input statement can
even have an unsupported subterm on a path that is never executed. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object
open Embedded (calls Consumes)
open Primitive (Success bind_iff fail_iff pure_iff require_iff)

variable {env : EvalEnv} {n : Nat} {ty : Ty}
  {s t : RuntimeState} {r last : Data} {p : Program} {a b : Stmt} {c : Expr}

def Decoded (action : Language.Eval EvalResult) (s : RuntimeState) (r last : Data) :=
  exists z, exists t : RuntimeState, r = result z /\ last = calls t.remainingCalls /\
    Success action s z t /\ Consumes s t

private theorem prior {action : Language.Eval EvalResult} {u : RuntimeState}
    (frame : Consumes s u) (path : Decoded action u r last)
    {outer : Language.Eval EvalResult}
    (go : forall z t, Success action u z t -> Success outer s z t) :
    Decoded outer s r last := by
  let .intro z (.intro t (.intro val (.intro endAt (.intro h rest)))) := path
  exact .intro z (.intro t (.intro val (.intro endAt (.intro (go z t h) (frame.trans rest)))))

private theorem leave {action : Language.Eval EvalResult} {u : RuntimeState} {inner : Data}
    (frame : Consumes s u) (path : Decoded action u inner last) (exit : Statements.Pop inner r)
    {outer : Language.Eval EvalResult}
    (go : forall z t, Success action u z t -> Success outer s z.leaveScope t) :
    Decoded outer s r last := by
  let .intro z (.intro t (.intro val (.intro endAt (.intro h rest)))) := path
  rw [val, pop] at exit
  exact .intro _ (.intro t (.intro exit (.intro endAt (.intro (go z t h) (frame.trans rest)))))

private theorem guardStep (p : Program) {flag : Bool}
    (h : Statements.Eval n (Embedded.code c) (store env) (calls s.remainingCalls)
      (Statements.boolean flag) last) :
    exists u : RuntimeState, last = calls u.remainingCalls /\
      Success (evalExpr {} p env n c) s (.bool flag) u /\ Consumes s u := by
  let .intro v (.intro u (.intro val (.intro eq (.intro step frame)))) := decodeExpr p h
  have same : Value.bool flag = v := value_injective val
  rw [same]
  exact .intro _ (.intro eq (.intro step frame))

private def Reflects (p : Program) (ty : Ty) (n : Nat) (a : Stmt) :=
  forall {env : EvalEnv} {s : RuntimeState} {r last : Data},
    Statements.RunAt n (code ty a) (store env) (calls s.remainingCalls) r last ->
    Decoded (evalStmt {} p ty env n a) s r last

private theorem reflectLoop
    (body : Reflects p ty n a) (after : Reflects p ty n b) (k : Nat)
    (h : Statements.Loop n k (Embedded.code c) (code ty a) (code ty b)
      (store env) (calls s.remainingCalls) r last) :
    Decoded (evalStmt.loop {} p ty n c a b k env) s r last := by
  induction k generalizing env s with
  | zero => exact (Statements.loopZero h).elim
  | succ k ih =>
    rw [evalStmt.loop.eq_2]
    let .intro m choice := Statements.loopStep.mp h
    rcases choice with exit | more
    . let .intro u (.intro eq (.intro test frame)) := guardStep p exit.1
      rw [eq] at exit
      apply prior frame (after exit.2)
      intro z t run
      exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro test run)))
    . let .intro u (.intro eq (.intro test frame)) := guardStep p more.1
      rw [eq] at more
      rcases more.2 with next | done
      . let .intro x (.intro i (.intro step later)) := next
        let .intro z (.intro w (.intro val (.intro mid (.intro one part)))) := body step
        cases z with
        | returned => cases val
        | continued updated =>
          have same : x = store updated := (Data.fork.inj val).2
          rw [same, mid] at later
          apply prior (frame.trans part) (ih later)
          intro z t run
          exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro test
            ((bind_iff ..).mpr (.intro _ (.intro _ (.intro one run)))))))
      . let .intro x (.intro ret step) := done
        let .intro z (.intro w (.intro val (.intro mid (.intro one part)))) := body step
        rw [ret] at val
        cases z with
        | continued => cases val
        | returned v =>
          refine .intro (.returned v) (.intro w (.intro (ret.trans val)
            (.intro mid (.intro ?_ (frame.trans part)))))
          exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro test
            ((bind_iff ..).mpr (.intro _ (.intro _ (.intro one rfl)))))))

private theorem reflect (p : Program) (n : Nat) (ty : Ty) (a : Stmt) :
    Reflects p ty n a := by
  induction n generalizing ty a with
  | zero => intro _ _ _ _ h; exact (Statements.zero h).elim
  | succ n ih =>
    intro env s r last h
    cases a <;> rw [code] at h
    case unresolved => exact (Statements.missing h).elim
    case whileDo =>
      rw [evalStmt.eq_9]
      exact reflectLoop (ih _ _) (ih _ _) n (Statements.whileAt.mp h)
    case bind x e body =>
      let .intro v (.intro m (.intro z (.intro expr (.intro inside endAt)))) := Statements.bindAt.mp h
      let .intro a (.intro u (.intro val (.intro eq (.intro step frame)))) := decodeExpr p expr
      rw [val, eq] at inside
      rw [evalStmt.eq_3]
      apply leave frame (ih ty body (env := env.bind x a) inside) endAt
      intro z t run
      exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro step
        ((bind_iff ..).mpr (.intro _ (.intro _ (.intro run rfl)))))))
    . rename_i x target e body
      let .intro d (.intro m (.intro z (.intro expr (.intro inside endAt)))) := Statements.localAt.mp h
      let .intro a (.intro u (.intro val (.intro eq (.intro step frame)))) := decodeExpr p expr
      have check := (typed target a).mp (.intro d val.symm)
      rw [val, eq] at inside
      rw [evalStmt.eq_4]
      apply leave frame (ih ty body (env := env.bind x a) inside) endAt
      intro z t run
      refine (bind_iff ..).mpr (.intro _ (.intro _ (.intro step ?_)))
      refine (bind_iff ..).mpr (.intro a (.intro u (.intro ((require_iff ..).mpr
        (.intro check (.intro rfl rfl))) ?_)))
      exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro run rfl)))
    case assign x e =>
      let .intro out (.intro v (.intro eq (.intro expr use))) := Statements.assignAt.mp h
      let .intro a (.intro u (.intro val (.intro endAt (.intro step frame)))) := decodeExpr p expr
      rw [val] at use
      let .intro updated (.intro same write) := (write ..).mp use
      rw [same] at eq
      refine .intro (.continued updated) (.intro u (.intro eq (.intro endAt (.intro ?_ frame))))
      rw [evalStmt.eq_5, bind_iff]
      exact .intro _ (.intro _ (.intro step (by rw [write]; rfl)))
    case effect e body =>
      let .intro v (.intro m (.intro expr inside)) := Statements.effectAt.mp h
      let .intro a (.intro u (.intro _ (.intro eq (.intro step frame)))) := decodeExpr p expr
      rw [eq] at inside
      rw [evalStmt.eq_6]
      apply prior frame (ih ty body inside)
      intro z t run
      exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro step run)))
    case discard e =>
      let .intro v (.intro eq expr) := Statements.discardAt.mp h
      let .intro a (.intro u (.intro _ (.intro endAt (.intro step frame)))) := decodeExpr p expr
      refine .intro (.continued env) (.intro u (.intro eq (.intro endAt (.intro ?_ frame))))
      rw [evalStmt.eq_2]
      change Success ((evalExpr {} p env n e >>= fun _ => pure ()) >>= fun _ =>
        (pure (.continued env) : Language.Eval EvalResult)) s _ _
      exact (bind_iff ..).mpr (.intro () (.intro u (.intro
        ((bind_iff ..).mpr (.intro _ (.intro _ (.intro step rfl)))) rfl)))
    . rename_i e
      let .intro d (.intro eq expr) := Statements.returnAt.mp h
      let .intro a (.intro u (.intro val (.intro endAt (.intro step frame)))) := decodeExpr p expr
      have check := (typed ty a).mp (.intro d val.symm)
      rw [val] at eq
      refine .intro (.returned a) (.intro u (.intro eq (.intro endAt (.intro ?_ frame))))
      rw [evalStmt.eq_7, bind_iff]
      refine .intro _ (.intro _ (.intro step ?_))
      exact (bind_iff ..).mpr (.intro a (.intro u (.intro ((require_iff ..).mpr
        (.intro check (.intro rfl rfl))) rfl)))
    case ite c l h' =>
      let .intro m branches := Statements.branchAt.mp h
      rw [evalStmt.eq_8]
      rcases branches with yes | no
      . let .intro u (.intro eq (.intro test frame)) := guardStep p yes.1
        rw [eq] at yes
        apply prior frame (ih ty l yes.2)
        intro z t run
        exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro test run)))
      . let .intro u (.intro eq (.intro test frame)) := guardStep p no.1
        rw [eq] at no
        apply prior frame (ih ty h' no.2)
        intro z t run
        exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro test run)))
    case seq a b =>
      let .intro x (.intro m paths) := Statements.seqAt.mp h
      rw [evalStmt.eq_10]
      rcases paths with next | done
      . let .intro z (.intro u (.intro val (.intro mid (.intro one frame)))) := ih ty a next.1
        cases z with
        | returned => cases val
        | continued updated =>
          have same : x = store updated := (Data.fork.inj val).2
          rw [same, mid] at next
          apply prior frame (ih ty b next.2)
          intro z t run
          exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro one run)))
      . rw [done.2.1] at done
        let .intro z (.intro u (.intro val (.intro endAt (.intro one frame)))) := ih ty a done.2.2
        have same := done.1.symm.trans val
        cases z with
        | continued => cases same
        | returned v =>
          exact .intro (.returned v) (.intro u (.intro val (.intro endAt (.intro
            ((bind_iff ..).mpr (.intro _ (.intro _ (.intro one rfl)))) frame))))
    case invoke fn a b x body next =>
      let .intro v (.intro i (.intro w (.intro j (.intro z (.intro k steps))))) :=
        invokeAt.mp h
      let .intro inner (.intro left (.intro right (.intro child (.intro resume exit)))) := steps
      let .intro l (.intro u (.intro lv (.intro li (.intro first f1)))) := decodeExpr p left
      rw [li] at right
      let .intro d (.intro y (.intro dv (.intro dj (.intro second f2)))) := decodeExpr p right
      rw [lv, dv, dj, callFrame_values] at child
      let .intro val (.intro o (.intro out (.intro more (.intro called f3)))) :=
        ih .i32 body (env := fn.frame l d) child
      cases val with
      | continued => cases out
      | returned value =>
        have same : z = valueCode value := (Data.fork.inj out).2
        rw [same, more] at resume
        rw [evalStmt.eq_11]
        apply leave (f1.trans (f2.trans f3)) (ih ty next (env := env.bind x value) resume) exit
        intro result t run
        refine (bind_iff ..).mpr (.intro _ (.intro _ (.intro first ?_)))
        refine (bind_iff ..).mpr (.intro _ (.intro _ (.intro second ?_)))
        refine (bind_iff ..).mpr (.intro _ (.intro _ (.intro called ?_)))
        exact (bind_iff ..).mpr (.intro _ (.intro _ (.intro run rfl)))

/-- A successful proof consumes exactly a prefix and preserves every
other field of the runtime. No statement shape hypothesis is needed. -/
theorem sound {z : EvalResult} {rest : Calls}
    (h : Derives ty n a env s.remainingCalls z rest) (p : Program) :
    Success (evalStmt {} p ty env n a) s z {s with remainingCalls := rest} /\
      exists used, s.remainingCalls = used ++ rest := by
  have proof := h
  unfold Derives at proof
  rw [ApiEmbedding.quoted_iff, Api.adequate] at proof
  let .intro v (.intro t (.intro val (.intro eq (.intro run frame)))) :=
    reflect p n ty a (env := env) (s := s) (r := result z) (last := calls rest) proof
  rw [result_inj val, ApiCode.list_injective Primitive.call_injective eq, <- frame.frame]
  exact .intro run frame.suffix

end Gnosis.Verifier.Stream.Statement
