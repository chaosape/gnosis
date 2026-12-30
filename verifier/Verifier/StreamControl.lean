import Verifier.ExpressionRules
import Verifier.ExpressionQuotation
import Verifier.Control

/-! Interpret the control tree of the stream language in SL. An instruction
is an expression, a local update or a scope boundary. Primitive steps are
quoted in R and related to the evaluator by QuotedExpression.exact.
No instruction evaluates a statement or a whole loop. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language
open Gnosis.Libraries.Control (Script)

inductive Instruction where
  | bind (name : String) (e : Expr)
  | slot (name : String) (ty : Ty) (e : Expr)
  | leave
  | assign (name : String) (e : Expr)
  | discard (e : Expr)
  | ret (e : Expr)
  | branch (c : Expr) (choice : Bool)
  | repeatWhile (c : Expr)
  | exit (c : Expr) (after : Stmt)

  | enter (fn : Target) (a b : Expr) (body : Stmt)
  | inside (i : Instruction)
  | resume (name : String)
  | missing

/-- Only the quoted small steps use an explicit stack. The evaluator
keeps suspended frames on its own recursion stack. -/
inductive Stack where
  | continued (env : EvalEnv)
  | returned (value : Value)
  | saved (env : EvalEnv) (inner : Stack)

def Stack.embed : EvalResult -> Stack
  | .continued env => .continued env
  | .returned v => .returned v

def Stack.active : Stack -> EvalResult
  | .continued env => .continued env
  | .returned v => .returned v
  | .saved _ inner => inner.active

theorem Stack.active_embed (r : EvalResult) : (embed r).active = r := by cases r <;> rfl

abbrev Point := Prod Stack Calls

inductive Step (p : Program) : Instruction -> Point -> Point -> Prop where
  | bind {env cs x e v more} : QuotedExpression e env cs v more ->
      Step p (.bind x e) (.continued env,cs) (.continued (env.bind x v),more)
  | slot {env cs x ty e v more} : QuotedExpression e env cs v more -> valueOfType ty v = true ->
      Step p (.slot x ty e) (.continued env,cs) (.continued (env.bind x v),more)
  | leave {r cs} : Step p .leave (Stack.embed r,cs) (Stack.embed r.leaveScope,cs)
  | assign {env cs x e v rest out} : QuotedExpression e env cs v rest -> Local.Write env x v out ->
      Step p (.assign x e) (.continued env,cs) (.continued out,rest)
  | discard {env cs e v rest} : QuotedExpression e env cs v rest ->
      Step p (.discard e) (.continued env,cs) (.continued env,rest)
  | ret {env cs e code rest} : QuotedExpression e env cs (.i32 code) rest ->
      Step p (.ret e) (.continued env,cs) (.returned (.i32 code),rest)
  | branch {c b env cs more} : QuotedExpression c env cs (.bool b) more ->
      Step p (.branch c b) (.continued env,cs) (.continued env,more)
  | again {c env cs more} : QuotedExpression c env cs (.bool true) more ->
      Step p (.repeatWhile c) (.continued env,cs) (.continued env,more)
  | exit {c env cs rest} : QuotedExpression c env cs (.bool false) rest ->
      Step p (.exit c (.discard .unit)) (.continued env,cs) (.continued env,rest)

  | enter {env cs fn a b f left right mid rest} :
      QuotedExpression a env cs left mid -> QuotedExpression b env mid right rest ->
      Step p (.enter fn a b f) (.continued env,cs)
        (.saved env (.continued (fn.frame left right)),rest)
  | inside {env i a b cs tail} : Step p i (a,cs) (b,tail) ->
      Step p (.inside i) (.saved env a,cs) (.saved env b,tail)
  | resume {env x v cs} :
      Step p (.resume x) (.saved env (.returned v),cs) (.continued (env.bind x v),cs)

def nested : Script Instruction -> Script Instruction
  | .atom i => .atom (.inside i)
  | .seq l r => .seq (nested l) (nested r)
  | .alt l r => .alt (nested l) (nested r)
  | .loop b => .loop (nested b)

def save (env : EvalEnv) (x : Point) : Point := (.saved env x.1,x.2)

theorem nestedRun {p : Program} {s : Script Instruction} {x y : Point} (env : EvalEnv)
    (h : Flow.Run (Step p) s x y) :
    Flow.Run (Step p) (nested s) (save env x) (save env y) := by
  induction s generalizing x y with
  | atom i => exact Flow.atom.mpr (.inside (Flow.atom.mp h))
  | seq a b l r =>
    let .intro mid (.intro first rest) := Flow.seq.mp h
    exact Flow.seq.mpr (.intro _ (.intro (l first) (r rest)))
  | alt a b l r => exact Flow.alt.mpr ((Flow.alt.mp h).imp l r)
  | loop b ih =>
    exact Flow.loopInduction (fun a z => Flow.Run (Step p) (.loop (nested b)) (save env a) (save env z))
      (fun _ => Flow.done) (fun _ _ _ head tail => Flow.more (ih head) tail) h

theorem nestedReflect {p : Program} {s : Script Instruction} {x y : Point} {env : EvalEnv}
    (h : Flow.Run (Step p) (nested s) (save env x) y) :
    exists z, y = save env z /\ Flow.Run (Step p) s x z := by
  induction s generalizing x y with
  | atom i =>
    rw [nested, Flow.atom] at h
    cases h with
    | inside step => exact .intro _ (.intro rfl (Flow.atom.mpr step))
  | seq a b l r =>
    let .intro mid (.intro first rest) := Flow.seq.mp h
    let .intro z (.intro eq one) := l first
    subst mid
    let .intro w (.intro last two) := r rest
    exact .intro w (.intro last (Flow.seq.mpr (.intro z (.intro one two))))
  | alt a b l r =>
    rcases Flow.alt.mp h with left | right
    . let .intro z (.intro eq run) := l left
      exact .intro z (.intro eq (Flow.alt.mpr (.inl run)))
    . let .intro z (.intro eq run) := r right
      exact .intro z (.intro eq (Flow.alt.mpr (.inr run)))
  | loop b ih =>
    refine Flow.loopInduction (s := nested b) (fun a w => forall u, a = save env u ->
      exists z, w = save env z /\ Flow.Run (Step p) (.loop b) u z) ?_ ?_ h x rfl
    . intro _ u eq; exact .intro u (.intro eq Flow.done)
    . intro a v w head later u eq
      subst a
      let .intro mid (.intro e one) := ih head
      let .intro z (.intro last rest) := later mid e
      exact .intro z (.intro last (Flow.more one rest))

def script : Stmt -> Script Instruction
  | .bind x e s => .seq (.atom (.bind x e)) (.seq (script s) (.atom .leave))
  | .local x ty e s => .seq (.atom (.slot x ty e)) (.seq (script s) (.atom .leave))
  | .assign x e => .atom (.assign x e)
  | .discard e => .atom (.discard e)
  | .return e => .atom (.ret e)
  | .seq s t => .seq (script s) (script t)
  | .ite c s t => .alt (.seq (.atom (.branch c true)) (script s))
      (.seq (.atom (.branch c false)) (script t))
  | .whileDo c s after => .seq (.loop (.seq (.atom (.repeatWhile c)) (script s)))
      (.atom (.exit c after))
  | .effect e s => .seq (.atom (.discard e)) (script s)

  | .invoke fn a b x f k =>
    .seq (.atom (.enter fn a b f)) (.seq (nested (script f))
      (.seq (.atom (.resume x)) (.seq (script k) (.atom .leave))))
  | .unresolved => .atom .missing

def Runs (p : Program) (s : Stmt) (env : EvalEnv) (cs : Calls)
    (r : EvalResult) (rest : Calls) :=
  Flow.Run (Step p) (script s) (.continued env,cs) (Stack.embed r,rest)

def Iterates (p : Program) (c : Expr) (s : Stmt)
    (env : EvalEnv) (cs : Calls) (out : EvalEnv) (rest : Calls) :=
  Runs p (.whileDo c s (.discard .unit)) env cs (.continued out) rest

variable {p : Program} {s t : Stmt} {c e : Expr} {env mid out : EvalEnv}
  {cs more rest : Calls} {v : Value} {r : EvalResult} {x : String}

theorem Runs.invoke {fn : Target} {a b : Expr} {left right val : Value} {c1 c2 c3 : Calls}
    (ha : Calculates a env cs left c1) (hb : Calculates b env c1 right c2)
    (call : Runs p s (fn.frame left right) c2 (.returned val) c3)
    (next : Runs p t (env.bind x val) c3 r rest) :
    Runs p (.invoke fn a b x s t) env cs r.leaveScope rest := by
  unfold Runs
  rw [script]
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.enter ha.quoted hb.quoted)) ?_))
  refine Flow.seq.mpr (.intro _ (.intro (nestedRun (p := p) (s := script s)
    (x := (.continued (fn.frame left right),c2)) (y := (.returned val,c3)) env call) ?_))
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.resume (v := val))) ?_))
  exact Flow.seq.mpr (.intro _ (.intro next (Flow.atom.mpr Step.leave)))

theorem Runs.seq (first : Runs p s env cs (.continued mid) more)
    (second : Runs p t mid more r rest) : Runs p (.seq s t) env cs r rest :=
  Flow.seq.mpr (.intro _ (.intro first second))

theorem Runs.bind (x : String) (he : Calculates e env cs v more)
    (body : Runs p s (env.bind x v) more r rest) :
    Runs p (.bind x e s) env cs r.leaveScope rest :=
  Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.bind he.quoted))
    (Flow.seq.mpr (.intro _ (.intro body (Flow.atom.mpr Step.leave))))))

theorem Runs.slot {ty : Ty} (x : String) (he : Calculates e env cs v more)
    (check : valueOfType ty v = true)
    (body : Runs p s (env.bind x v) more r rest) :
    Runs p (.local x ty e s) env cs r.leaveScope rest :=
  Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot he.quoted check))
    (Flow.seq.mpr (.intro _ (.intro body (Flow.atom.mpr Step.leave))))))

theorem Runs.assign (he : Calculates e env cs v rest) (update : env.assign x v = some out) :
    Runs p (.assign x e) env cs (.continued out) rest :=
  Flow.atom.mpr (Step.assign he.quoted ((Local.write_iff ..).mpr update))

theorem Runs.discard (he : Calculates e env cs v rest) :
    Runs p (.discard e) env cs (.continued env) rest :=
  Flow.atom.mpr (Step.discard he.quoted)

theorem Runs.ret {code : Int32} (he : Calculates e env cs (.i32 code) rest) :
    Runs p (.return e) env cs (.returned (.i32 code)) rest :=
  Flow.atom.mpr (Step.ret he.quoted)

theorem Runs.branch {b : Bool} (he : Calculates c env cs (.bool b) more)
    (step : Runs p (if b then s else t) env more r rest) :
    Runs p (.ite c s t) env cs r rest := by
  cases b
  . exact Flow.alt.mpr (.inr (Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.branch he.quoted)) step))))
  . exact Flow.alt.mpr (.inl (Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.branch he.quoted)) step))))

theorem Iterates.done (hc : Calculates c env cs (.bool false) rest) :
    Iterates p c s env cs env rest :=
  Flow.seq.mpr (.intro _ (.intro Flow.done (Flow.atom.mpr (Step.exit hc.quoted))))

theorem Iterates.step {afterTest : Calls} (hc : Calculates c env cs (.bool true) afterTest)
    (hb : Runs p s env afterTest (.continued mid) more)
    (tail : Iterates p c s mid more out rest) :
    Iterates p c s env cs out rest := by
  let .intro y (.intro steps exit) := Flow.seq.mp tail
  exact Flow.seq.mpr (.intro y (.intro (Flow.more
    (Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.again hc.quoted)) hb))) steps) exit))

theorem Iterates.runs (it : Iterates p c s env cs out rest) :
    Runs p (.whileDo c s (.discard .unit)) env cs (.continued out) rest := it

private def Evaluated (p : Program) (s : Stmt) (a b : Point) :=
  exists env, a.1 = .continued env /\ Evaluates p s env a.2 b.1.active b.2

private theorem loopSound {a b : Point}
    (ih : forall l r, Flow.Run (Step p) (script s) l r -> Evaluated p s l r)
    (steps : Flow.Run (Step p) (.loop (.seq (.atom (.repeatWhile c)) (script s))) a b) :
    forall out cs last, b = (.continued out,cs) -> QuotedExpression c out cs (.bool false) last ->
      exists env, a.1 = .continued env /\ EvaluatesLoop p c s env a.2 out last := by
  refine Flow.loopInduction (fun l r =>
    forall out cs last, r = (.continued out,cs) -> QuotedExpression c out cs (.bool false) last ->
      exists env, l.1 = .continued env /\ EvaluatesLoop p c s env l.2 out last) ?_ ?_ steps
  . intro u out cs last eq test
    subst u
    exact .intro out (.intro rfl (.done (test.sound p)))
  . intro u v w first later out cs last eq test
    let .intro m (.intro check body) := Flow.seq.mp first
    rw [Flow.atom] at check
    cases check with
    | again hc =>
      let .intro mid (.intro start tail) := later out cs last eq test
      let .intro current (.intro same run) := ih _ _ body
      simp only [Stack.continued.injEq] at same
      subst current
      rw [start] at run
      exact .intro _ (.intro rfl (.step (hc.sound p) run tail))

private theorem reflect (s : Stmt) {a b : Point}
    (path : Flow.Run (Step p) (script s) a b) : Evaluated p s a b := by
  induction s generalizing a b
  . rename_i x e s ih
    rw [script, Flow.seq] at path
    let .intro m (.intro l r) := path
    let .intro u (.intro body pop) := Flow.seq.mp r
    rw [Flow.atom] at l pop
    cases l with
    | bind h =>
      cases pop
      let .intro start (.intro eq run) := ih body
      simp only [Stack.continued.injEq] at eq
      subst start
      simp only [Stack.active_embed] at run
      exact .intro _ (.intro rfl (by rw [Stack.active_embed]; exact .bind x (h.sound p) run))
  . rename_i x ty e s ih
    rw [script, Flow.seq] at path
    let .intro m (.intro l r) := path
    let .intro u (.intro body pop) := Flow.seq.mp r
    rw [Flow.atom] at l pop
    cases l with
    | slot h check =>
      cases pop
      let .intro start (.intro eq run) := ih body
      simp only [Stack.continued.injEq] at eq
      subst start
      simp only [Stack.active_embed] at run
      exact .intro _ (.intro rfl (by rw [Stack.active_embed]; exact .slot x (h.sound p) (by simp [requireValue, check]) run))
  . rename_i x e
    rw [script, Flow.atom] at path
    cases path with
    | assign h change => exact .intro _ (.intro rfl (.assign (h.sound p) ((Local.write_iff ..).mp change)))
  . rename_i e s ih
    rw [script, Flow.seq] at path
    let .intro m (.intro op body) := path
    rw [Flow.atom] at op
    cases op with
    | discard h =>
      let .intro start (.intro eq run) := ih body
      simp only [Stack.continued.injEq] at eq
      subst start
      exact .intro _ (.intro rfl (.effect (h.sound p) run))
  . rename_i e
    rw [script, Flow.atom] at path
    cases path with
    | discard h => exact .intro _ (.intro rfl (.discard (h.sound p)))
  . rename_i e
    rw [script, Flow.atom] at path
    cases path with
    | ret h => exact .intro _ (.intro rfl (.ret (h.sound p)))
  . rename_i c s t yes no
    rw [script, Flow.alt, Flow.seq, Flow.seq] at path
    rcases path with l | r
    . let .intro m (.intro guard body) := l
      rw [Flow.atom] at guard
      cases guard with
      | branch h =>
        let .intro start (.intro eq run) := yes body
        simp only [Stack.continued.injEq] at eq
        subst start
        exact .intro _ (.intro rfl (.branch (h.sound p) run))
    . let .intro m (.intro guard body) := r
      rw [Flow.atom] at guard
      cases guard with
      | branch h =>
        let .intro start (.intro eq run) := no body
        simp only [Stack.continued.injEq] at eq
        subst start
        exact .intro _ (.intro rfl (.branch (h.sound p) run))
  . rename_i c s after ih _
    rw [script, Flow.seq] at path
    let .intro m (.intro body exit) := path
    rw [Flow.atom] at exit
    cases exit with
    | exit h =>
      let .intro start (.intro eq runs) := loopSound (fun _ _ => ih) body _ _ _ rfl h
      exact .intro start (.intro eq runs.runs)
  . rename_i s t first second
    rw [script, Flow.seq] at path
    let .intro m (.intro l r) := path
    let .intro start (.intro eq one) := first l
    let .intro mid (.intro same two) := second r
    rw [same] at one
    exact .intro _ (.intro eq (.seq one two))

  . rename_i fn a b x f k first second
    rw [script, Flow.seq] at path
    let .intro m (.intro enter rest) := path
    rw [Flow.atom] at enter
    cases enter with
    | enter ha hb =>
      let .intro y (.intro inner suffix) := Flow.seq.mp rest
      let .intro z (.intro eq call) := nestedReflect (x := (.continued _,_)) inner
      subst y
      let .intro u (.intro resume work) := Flow.seq.mp suffix
      let .intro v (.intro next pop) := Flow.seq.mp work
      rw [Flow.atom] at resume pop
      cases pop
      cases z with
      | mk state calls =>
        unfold save at resume
        cases resume
        let .intro _ (.intro e one) := first call
        let .intro _ (.intro k two) := second next
        simp only [Stack.continued.injEq] at e k
        subst_vars
        simp only [Stack.active_embed] at two
        refine .intro _ (.intro rfl ?_)
        rw [Stack.active_embed]
        exact .invoke (ha.sound p) (hb.sound p) one two
  . rw [script, Flow.atom] at path
    cases path

/-- Every quoted control path whose primitive steps hold predicts the
same result and exact residual calls in the independent interpreter. -/
theorem Runs.sound (path : Runs p s env cs r rest) : Evaluates p s env cs r rest := by
  let .intro start (.intro eq run) := reflect s path
  simp only [Stack.continued.injEq] at eq
  subst start
  rw [Stack.active_embed] at run
  exact run

end Gnosis.Verifier.Stream
