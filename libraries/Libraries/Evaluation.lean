import Libraries.Api.Adequacy
import Libraries.Api.ServiceLaws

/-! Mutually recursive evaluation of expressions and arguments in SL.
The first input is a finite table of pure primitive results. The caller
must discharge each row against the same lexical environment. Only the
stream clause can remove a call. Its reply must have the requested tag. -/
namespace Gnosis.Libraries.Evaluation

open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 event)

abbrev slots : Slots := [[U], [U], [U]]
def memberSlot : Slot slots [U] := .here
def evalSlot : Slot slots [U] := .there .here
def argsSlot : Slot slots [U] := .there (.there .here)

private def ex3 {G : Scope} (b : Body slots (U :: U :: U :: G)) : Body slots G :=
  .someValue (.someValue (.someValue b))
private def ex4 {G : Scope} (b : Body slots (U :: U :: U :: U :: G)) : Body slots G :=
  .someValue (ex3 b)
private def ex5 {G : Scope} (b : Body slots (U :: U :: U :: U :: U :: G)) : Body slots G :=
  .someValue (ex4 b)
private def ex8 {G : Scope} (b : Body slots (U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Body slots G := ex4 (ex4 b)
private def ex9 {G : Scope} (b : Body slots (U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Body slots G := .someValue (ex8 b)
private def ex11 {G : Scope}
    (b : Body slots (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Body slots G := .someValue (.someValue (ex9 b))

private def packet {G : Scope} (rows n e s v t : Expr G) : Expr G :=
  .fork rows (.fork n (.fork e (.fork s (.fork v t))))

private def memberBody : Body slots [U] :=
  ex3 (.both (.equal v3 (.fork (.fork v2 v1) v0))
    (.either (.equal v2 v0) (.call memberSlot (.fork v1 v0))))

private def evalBody : Body slots [U] :=
  let literal := ex4 (.equal v4 (packet v3 (.fork .leaf v2) (event 0 v1) v0 v1 v0))
  let read := ex5 (.both
    (.equal v5 (packet v4 (.fork .leaf v3) (event 1 v2) v1 v0 v1))
    (.call memberSlot (.fork v4 (event 0 (.fork v2 v0)))))
  -- rows, depth, operator, operand, start, argument value, rest, result
  let unary := ex8 (.both
    (.equal v8 (packet v7 (.fork .leaf v6) (event 2 (.fork v5 v4)) v3 v0 v1))
    (.both (.call evalSlot (packet v7 v6 v4 v3 v2 v1))
      (.call memberSlot (.fork v7 (event 1 (.fork v5 (.fork v2 v0)))))))
  -- rows, depth, operator, left, right, start, a, middle, b, rest, result
  let binary := ex11 (.both
    (.equal v11 (packet v10 (.fork .leaf v9) (event 3 (.fork v8 (.fork v7 v6))) v5 v0 v1))
    (.both (.call evalSlot (packet v10 v9 v7 v5 v4 v3))
      (.both (.call evalSlot (packet v10 v9 v6 v3 v2 v1))
        (.call memberSlot (.fork v10 (event 2 (.fork v8 (.fork v4 (.fork v2 v0)))))))))
  -- rows, depth, request tag, reply tag, operands, start, values, payload, rest
  let stream := ex9 (.both
    (.equal v9 (packet v8 (.fork .leaf v7) (event 4 (.fork v6 (.fork v5 v4))) v3 (.fork v5 v1) v0))
    (.call argsSlot (packet v8 v7 v4 v3 v2 (.fork (.fork (.fork v6 v2) (.fork v5 v1)) v0))))
  .either literal (.either read (.either unary (.either binary stream)))

private def argsBody : Body slots [U] :=
  let nil := ex3 (.equal v3 (packet v2 v1 .leaf v0 .leaf v0))
  -- rows, depth, first, others, start, value, middle, values, rest
  let cons := ex9 (.both
    (.equal v9 (packet v8 (.fork .leaf v7) (.fork v6 v5) v4 (.fork v3 v1) v0))
    (.both (.call evalSlot (packet v8 v7 v6 v4 v3 v2))
      (.call argsSlot (packet v8 v7 v5 v2 v1 v0))))
  .either nil cons

def theory : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => memberBody
    | _, .there .here => evalBody
    | _, .there (.there .here) => argsBody
    | _, .there (.there (.there j)) => nomatch j

def table : List Data -> Data
  | [] => .leaf
  | x :: xs => .fork x (table xs)

def query (rows : List Data) (n : Nat) (e s v t : Data) :=
  Data.fork (table rows) (.fork (natCode n) (.fork e (.fork s (.fork v t))))

def Eval (rows : List Data) (n : Nat) (e s v t : Data) :=
  Holds theory evalSlot (query rows n e s v t)
def Args (rows : List Data) (n : Nat) (es s vs t : Data) :=
  Holds theory argsSlot (query rows n es s vs t)

def lookup (x v : Data) := taggedCode 0 (.fork x v)
def unary (op a v : Data) := taggedCode 1 (.fork op (.fork a v))
def binary (op a b v : Data) := taggedCode 2 (.fork op (.fork a (.fork b v)))
def reply (op vs v t : Data) := Data.fork (.fork (.fork op vs) v) t

theorem member (rows : List Data) (x : Data) :
    Holds theory memberSlot (.fork (table rows) x) <-> Membership.mem rows x := by
  have step (r : Data) : Holds theory memberSlot (.fork r x) <->
      exists a b, r = .fork a b /\ (a = x \/ Holds theory memberSlot (.fork b x)) := by
    change Run _ (single _) memberBody <-> _
    simp [memberBody, ex3, Run.existsValue, Run.pair, Run.test, Run.choice, Run.invoke,
      Expr.get, single, Api.bind, v0, v1, v2, v3, and_assoc]
  induction rows with
  | nil => rw [step]; simp [table]
  | cons a r ih => rw [step]; simp [table, ih, and_assoc, eq_comm]

variable {rows : List Data} {n : Nat} {e es s v t : Data}

private theorem unfoldArgs :
    Args rows (n+1) es s v t <->
      (es = .leaf /\ v = .leaf /\ t = s) \/
      (exists x xs a m b, es = .fork x xs /\ v = .fork a b /\
        Eval rows n x s a m /\ Args rows n xs m b t) := by
  change Run _ (single _) argsBody <-> _
  simp [argsBody, query, natCode, packet, ex3, ex4, ex8, ex9,
    Run.existsValue, Run.pair, Run.test, Run.choice, Run.invoke,
    Expr.get, single, Api.bind, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, and_assoc, Args, Eval]

theorem eval_zero : Not (Eval rows 0 e s v t) := by
  change Not (Run _ (single _) evalBody)
  simp [evalBody, query, natCode, packet, ex3, ex4, ex5, ex8, ex9, ex11,
    Run.existsValue, Run.pair, Run.test, Run.choice, Run.invoke, Expr.get, Expr.getLit,
    single, Api.bind, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, event,
    Services.pair, Services.fork, Services.tagTerm, Services.quote]

private theorem unfoldEval :
    Eval rows (n+1) e s v t <->
    (exists w, e = taggedCode 0 w /\ v = w /\ t = s) \/
    (exists x, e = taggedCode 1 x /\ t = s /\ Membership.mem rows (lookup x v)) \/
    (exists op x a, e = taggedCode 2 (.fork op x) /\
      Eval rows n x s a t /\ Membership.mem rows (unary op a v)) \/
    (exists op x y a m b, e = taggedCode 3 (.fork op (.fork x y)) /\
      Eval rows n x s a m /\ Eval rows n y m b t /\ Membership.mem rows (binary op a b v)) \/
    (exists op ty xs vs payload, e = taggedCode 4 (.fork op (.fork ty xs)) /\
      v = .fork ty payload /\ Args rows n xs s vs (reply op vs (.fork ty payload) t)) := by
  change Run _ (single _) evalBody <-> _
  simp [evalBody, query, natCode, packet, ex3, ex4, ex5, ex8, ex9, ex11,
    Run.existsValue, Run.pair, Run.test, Run.choice, Run.invoke, Expr.get, Expr.getLit,
    single, Api.bind, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, event,
    Services.pair, Services.fork, Services.tagTerm, Services.quote, and_assoc, taggedCode, member,
    lookup, unary, binary, reply, Eval, Args]

theorem args_zero : Args rows 0 es s v t <-> es = .leaf /\ v = .leaf /\ t = s := by
  change Run _ (single _) argsBody <-> _
  simp [argsBody, query, natCode, packet, ex3, ex4, ex8, ex9,
    Run.existsValue, Run.pair, Run.test, Run.choice, Run.invoke,
    Expr.get, single, Api.bind, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]

theorem nil : Args rows n .leaf s v t <-> v = .leaf /\ t = s := by
  cases n with
  | zero => simp [args_zero]
  | succ => rw [unfoldArgs]; simp

theorem cons {x xs : Data} :
    Args rows (n+1) (.fork x xs) s v t <->
    exists a m b, v = .fork a b /\ Eval rows n x s a m /\ Args rows n xs m b t := by
  rw [unfoldArgs]
  simp [and_assoc]

theorem literal {w : Data} :
    Eval rows (n+1) (taggedCode 0 w) s v t <-> v = w /\ t = s := by
  rw [unfoldEval]; simp [taggedCode, tagCode]

theorem read {x : Data} :
    Eval rows (n+1) (taggedCode 1 x) s v t <-> t = s /\ Membership.mem rows (lookup x v) := by
  rw [unfoldEval]; simp [taggedCode, tagCode]

theorem oneArg {op x : Data} :
    Eval rows (n+1) (taggedCode 2 (.fork op x)) s v t <->
      exists a, Eval rows n x s a t /\ Membership.mem rows (unary op a v) := by
  rw [unfoldEval]; simp [taggedCode, tagCode, and_assoc]

theorem twoArgs {op x y : Data} :
    Eval rows (n+1) (taggedCode 3 (.fork op (.fork x y))) s v t <->
      exists a m b, Eval rows n x s a m /\ Eval rows n y m b t /\
        Membership.mem rows (binary op a b v) := by
  rw [unfoldEval]; simp [taggedCode, tagCode, and_assoc]

theorem stream {op ty xs : Data} :
    Eval rows (n+1) (taggedCode 4 (.fork op (.fork ty xs))) s v t <->
      exists vs payload, v = .fork ty payload /\
        Args rows n xs s vs (reply op vs (.fork ty payload) t) := by
  rw [unfoldEval]; simp [taggedCode, tagCode, and_assoc]

theorem invalid : Not (Eval rows (n+1) .leaf s v t) := by
  rw [unfoldEval]; simp [taggedCode]

end Gnosis.Libraries.Evaluation
