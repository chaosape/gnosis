import Libraries.Statements
import Verifier.StatementLocals
import Verifier.OperatorAgreement

/-! The SL statement query is indexed by the actual source depth, result
type and outstanding calls. SL checks every variable access in
its actual scope and derives every pure result from the operator rules. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object
open Embedded (calls Consumes)
open Primitive (Success)

def Supported : Stmt -> Prop
  | .bind _ e body | .local _ _ e body | .effect e body => StreamOnly e /\ Supported body
  | .assign _ e | .discard e | .return e => StreamOnly e
  | .ite c l h | .whileDo c l h => StreamOnly c /\ Supported l /\ Supported h
  | .seq a b => Supported a /\ Supported b
  | .invoke _ a b _ fn next => StreamOnly a /\ StreamOnly b /\ Supported fn /\ Supported next
  | .unresolved => False

def result : EvalResult -> Data
  | .continued env => Statements.cont (store env)
  | .returned v => Statements.ret (valueCode v)

def tag (ty : Ty) := tagCode ty.ctorIdx

/-- The resolved callee has one or two formals and an i32 return. -/
def code (ty : Ty) : Stmt -> Data
  | .bind x e b => taggedCode 0 (.fork (stringCode x) (.fork (Embedded.code e) (code ty b)))
  | .local x t e b => taggedCode 1
      (.fork (stringCode x) (.fork (tag t) (.fork (Embedded.code e) (code ty b))))
  | .assign x e => taggedCode 2 (.fork (stringCode x) (Embedded.code e))
  | .effect e b => taggedCode 3 (.fork (Embedded.code e) (code ty b))
  | .discard e => taggedCode 4 (Embedded.code e)
  | .return e => taggedCode 5 (.fork (tag ty) (Embedded.code e))
  | .ite c a b => taggedCode 6 (.fork (Embedded.code c) (.fork (code ty a) (code ty b)))
  | .whileDo c a b => taggedCode 7 (.fork (Embedded.code c) (.fork (code ty a) (code ty b)))
  | .seq a b => taggedCode 8 (.fork (code ty a) (code ty b))
  | .invoke fn a b x body next =>
      let payload := Data.fork (.fork (Embedded.code a) (Embedded.code b))
        (.fork (stringCode x) (.fork (code .i32 body) (code ty next)))
      match fn.second with
      | none => taggedCode 10 (.fork (stringCode fn.first) payload)
      | some h => taggedCode 9 (.fork (.fork (stringCode fn.first) (stringCode h)) payload)
  | .unresolved => .leaf

def callFrame (fn : Target) (v w : Data) : Data :=
  let tail := match fn.second with
    | none => Data.leaf
    | some h => Data.fork (.fork (stringCode h) w) .leaf
  .fork (.fork (stringCode fn.first) v) tail

theorem callFrame_values (fn : Target) (v w : Value) :
    callFrame fn (valueCode v) (valueCode w) = store (fn.frame v w) := by
  cases fn with
  | mk _ _ second => cases second <;> rfl

theorem invokeAt {n : Nat} {ty : Ty} {fn : Target} {a b : Expr} {x : String}
    {body next : Stmt} {env s r t : Data} :
    Statements.RunAt (n+1) (code ty (.invoke fn a b x body next)) env s r t <->
    exists v i w j z k inner, Statements.Eval n (Embedded.code a) env s v i /\
      Statements.Eval n (Embedded.code b) env i w j /\
      Statements.RunAt n (code .i32 body) (callFrame fn v w) j (Statements.ret z) k /\
      Statements.RunAt n (code ty next) (.fork (.fork (stringCode x) z) env) k inner t /\
      Statements.Pop inner r := by
  cases fn with
  | mk _ _ second =>
    cases second
    . exact Statements.invokeOneAt
    . exact Statements.invokeAt

def Derives (ty : Ty) (n : Nat) (a : Stmt) (env : EvalEnv) (cs : Calls)
    (r : EvalResult) (rest : Calls) :=
  ApiEmbedding.quoted Statements.theory Statements.runSlot
    (Statements.query n (code ty a) (store env) (calls cs) (result r) (calls rest))

theorem result_inj {x y : EvalResult} (h : result x = result y) : x = y := by
  cases x <;> cases y <;> simp [result, Statements.ret, Statements.cont, taggedCode, tagCode] at h
  . exact congrArg _ (store_inj.mp h)
  . exact congrArg _ (value_injective h)

theorem typed (ty : Ty) (v : Value) :
    (exists d, valueCode v = .fork (tag ty) d) <-> valueOfType ty v = true := by
  cases ty <;> cases v <;> simp [valueCode, taggedCode, tag, ProgramMachine.tagEq, valueOfType] <;> decide

theorem pop (r : EvalResult) (out : Data) :
    Statements.Pop (result r) out <-> out = result r.leaveScope := by
  cases r with
  | returned => simp [Statements.pop_iff, result, EvalResult.leaveScope,
      Statements.ret, Statements.cont, taggedCode, tagCode]
  | continued env =>
    cases env with
    | mk xs => cases xs <;> simp [Statements.pop_iff, result, store, envCode, EvalResult.leaveScope,
        Statements.ret, Statements.cont, taggedCode, tagCode, and_assoc]

variable {env : EvalEnv} {s t : RuntimeState} {n : Nat}
  {e : Expr} {v : Value} {p : Program} {a b : Data}

private theorem allowed {d : Data}
    (h : Lexical.Allowed (store env) d) : Embedded.Valid env d := by
  rcases h with op | localRow
  . exact .inr ((accept_iff _).mp op)
  let .intro x (.intro v (.intro eq lookup)) := localRow
  let .intro y (.intro w (.intro name (.intro value readAt))) := (read ..).mp lookup
  rw [eq, name, value]
  exact .inl (.intro y (.intro w (.intro rfl readAt)))

theorem decodeExpr (p : Program)
    (h : Statements.Eval n (Embedded.code e) (store env) (calls s.remainingCalls) a b) :
    exists v, exists t : RuntimeState, a = valueCode v /\ b = calls t.remainingCalls /\
      Success (evalExpr {} p env n e) s v t /\ Consumes s t := by
  let .intro rows (.intro mem path) := Statements.eval.mp h
  let .intro xs (.intro eq all) := (Lexical.rows_iff ..).mp mem
  have good : Embedded.Checked env xs := fun d hit => allowed (all d hit)
  rw [eq] at path
  let .intro v (.intro t (.intro val (.intro rest step))) := (Embedded.decode good n).1 e s _ _ path
  refine .intro v (.intro t (.intro val (.intro rest (.intro ?_ ((Embedded.consumes env n).1 _ _ _ _ step)))))
  rw [(exactEvaluation p env n).1]
  exact (((restrict env n interpreterService).1 e s v t).mp step).2

private theorem rowsFor {xs : List Data} (ok : Embedded.Checked env xs) :
    Lexical.Rows (store env) (Evaluation.table xs) := by
  refine (Lexical.rows_iff ..).mpr (.intro xs (.intro rfl ?_))
  intro d hit
  rcases ok d hit with lookup | op
  . let .intro x (.intro v (.intro eq use)) := lookup
    exact .inr (.intro _ (.intro _ (.intro eq ((read ..).mpr
      (.intro x (.intro v (.intro rfl (.intro rfl use))))))))
  . exact .inl ((accept_iff _).mpr op)

theorem encodeExpr (scope : StreamOnly e) (run : Success (evalExpr {} p env n e) s v t) :
    Statements.Eval n (Embedded.code e) (store env) (calls s.remainingCalls)
      (valueCode v) (calls t.remainingCalls) := by
  let .intro rows (.intro ok proof) := ((Embedded.exact p env n e s v t).mpr (.intro scope run)).1
  rw [ApiEmbedding.quoted_iff, Api.adequate] at proof
  exact Statements.eval.mpr (.intro _ (.intro (rowsFor ok) proof))

end Gnosis.Verifier.Stream.Statement
