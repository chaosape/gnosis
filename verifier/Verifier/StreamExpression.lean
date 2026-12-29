import Verifier.StreamWord
import Verifier.StreamPrimitive

/-! Successful expression evaluation. The depth is a witness for a finite
derivation. Operands thread the intermediate state in source order. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language Primitive

def Binary : BinOp -> Value -> Value -> Value -> Prop
  | .i32Add, .i32 a, .i32 b, v => exists r, v = .i32 r /\ Word.Add32 a b r
  | .i32Sub, .i32 a, .i32 b, v => exists r, v = .i32 r /\ Word.Add32 r b a
  | .i64Add, .i64 a, .i64 b, v => exists r, v = .i64 r /\ Word.Add64 a b r
  | .i64Sub, .i64 a, .i64 b, v => exists r, v = .i64 r /\ Word.Add64 r b a
  | .u32Sub, .u32 a, .u32 b, v => v = .u32 (a - b)
  | .u32Eq, .u32 a, .u32 b, v => v = .bool (a == b)
  | .i64Ule, .i64 a, .i64 b, v => v = .bool (a.toUInt64 <= b.toUInt64)
  | .i64Eq, .i64 a, .i64 b, v => v = .bool (a == b)
  | _, _, _, _ => False

private theorem binary_iff (op : BinOp) (a b v : Value) (s t : RuntimeState) :
    Success (evalBinary op a b) s v t <-> Binary op a b v /\ t = s := by
  cases op <;> cases a <;> cases b <;>
    simp only [evalBinary, Binary, fail_iff, false_and, pure_iff]
  case i32Add.i32.i32 => simp [Word.add32_iff]
  case i32Sub.i32.i32 => simp [Word.sub32_iff]
  case i64Add.i64.i64 => simp [Word.add64_iff]
  case i64Sub.i64.i64 => simp [Word.sub64_iff]

/-- Non-stream service handlers are explicit. The stream language gives
them no rules. Only the comparison with the wider interpreter supplies
its builtin evaluator. -/
abbrev Service := Builtin -> List Value -> RuntimeState -> Value -> RuntimeState -> Prop

def noService : Service := fun _ _ _ _ _ => False
def interpreterService : Service := fun op args => Success (evalBuiltin {} op args)

mutual

def Expression (svc : Service) (env : EvalEnv) : Nat -> Expr -> RuntimeState -> Value -> RuntimeState -> Prop
  | 0, _, _, _, _ => False
  | _+1, .var x, s, v, t => Local.Read env x v /\ t = s
  | _+1, .unit, s, v, t => v = .unit /\ t = s
  | _+1, .boolLit a, s, v, t => v = .bool a /\ t = s
  | _+1, .i32Lit a, s, v, t => v = .i32 a /\ t = s
  | _+1, .i64Lit a, s, v, t => v = .i64 a /\ t = s
  | _+1, .u32Lit a, s, v, t => v = .u32 a /\ t = s
  | _+1, .null, s, v, t => v = .ptr Ptr.null /\ t = s
  | n+1, .unary op e, s, v, t =>
      exists a u, Expression svc env n e s a u /\ (Unary op a v /\ t = u)
  | n+1, .binary op l r, s, v, t =>
      exists a u, Expression svc env n l s a u /\
        exists b w, Expression svc env n r u b w /\ (Binary op a b v /\ t = w)
  | n+1, .stream op es, s, v, t =>
      exists args u, Arguments svc env n es s args u /\ Reply op args u v t
  | n+1, .builtin op es, s, v, t =>
      exists args u, Arguments svc env n es s args u /\ svc op args u v t

def Arguments (svc : Service) (env : EvalEnv) :
    Nat -> List Expr -> RuntimeState -> List Value -> RuntimeState -> Prop
  | _, [], s, vs, t => vs = [] /\ t = s
  | 0, _ :: _, _, _, _ => False
  | n+1, e :: es, s, vs, t =>
      exists a u, Expression svc env n e s a u /\
        exists tail w, Arguments svc env n es u tail w /\ (vs = a :: tail /\ t = w)
end

theorem exactEvaluation (p : Program) (env : EvalEnv) (n : Nat) :
    (forall e s v t, Success (evalExpr {} p env n e) s v t <-> Expression interpreterService env n e s v t) /\
    (forall es s vs t, Success (evalExprList {} p env n es) s vs t <->
      Arguments interpreterService env n es s vs t) := by
  induction n with
  | zero =>
    constructor
    . intro e s v t; simp only [evalExpr, Expression, fail_iff]
    . intro es s vs t; cases es <;> simp only [evalExprList, Arguments, fail_iff, pure_iff]
  | succ n ih =>
    constructor
    . intro e s v t
      cases e <;> simp only [evalExpr, Expression, pure_iff, bind_iff, ih.1, ih.2,
        unary_iff, binary_iff, receive_iff, interpreterService]
      rename_i x
      rw [Local.read_iff]
      cases env.lookup? x <;> simp [pure_iff, fail_iff, eq_comm]
    . intro es s vs t
      cases es <;> simp only [evalExprList, Arguments, pure_iff, bind_iff, ih.1, ih.2]

theorem weaken {svc : Service} (env : EvalEnv) {n m : Nat} (le : n <= m) :
    (forall e s v t, Expression svc env n e s v t -> Expression svc env m e s v t) /\
    (forall es s vs t, Arguments svc env n es s vs t -> Arguments svc env m es s vs t) := by
  induction n generalizing m with
  | zero =>
    constructor
    . intro e s v t bad; cases bad
    . intro es s vs t
      cases es with
      | nil => simp only [Arguments, imp_self]
      | cons => intro bad; cases bad
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have prior := ih (m := m) (by omega)
      constructor
      . intro e s v t h
        cases e <;> simp only [Expression] at h |- <;> try exact h
        all_goals
          let .intro a (.intro u (.intro left rest)) := h
          first
          | exact .intro a (.intro u (.intro (prior.1 _ _ _ _ left) rest))
          | exact .intro a (.intro u (.intro (prior.2 _ _ _ _ left) rest))
          | let .intro b (.intro w (.intro right tail)) := rest
            exact .intro a (.intro u (.intro (prior.1 _ _ _ _ left)
              (.intro b (.intro w (.intro (prior.1 _ _ _ _ right) tail)))))
      . intro es s vs t h
        cases es with
        | nil => exact h
        | cons =>
          let .intro a (.intro u (.intro left (.intro b (.intro w (.intro right tail))))) := h
          exact .intro a (.intro u (.intro (prior.1 _ _ _ _ left)
            (.intro b (.intro w (.intro (prior.2 _ _ _ _ right) tail)))))

def Calculates (e : Expr) (env : EvalEnv) (cs : Calls) (v : Value) (rest : Calls) :=
  exists n, Expression noService env n e {remainingCalls := cs} v {remainingCalls := rest}

mutual

def StreamOnly : Expr -> Prop
  | .builtin _ _ => False
  | .stream _ xs => StreamArgs xs
  | .unary _ e => StreamOnly e
  | .binary _ l r => StreamOnly l /\ StreamOnly r
  | _ => True

def StreamArgs : List Expr -> Prop
  | [] => True
  | e :: es => StreamOnly e /\ StreamArgs es
end

/-- The exclusion is recursive, including nested arguments. -/
theorem restrict (env : EvalEnv) (n : Nat) (svc : Service) :
    (forall e s v t, Expression noService env n e s v t <->
      StreamOnly e /\ Expression svc env n e s v t) /\
    (forall es s vs t, Arguments noService env n es s vs t <->
      StreamArgs es /\ Arguments svc env n es s vs t) := by
  induction n with
  | zero =>
    constructor
    . intro e s v t; simp [Expression]
    . intro es s vs t; cases es <;> simp [Arguments, StreamArgs]
  | succ n ih =>
    constructor
    . intro e s v t
      cases e <;> simp only [StreamOnly, Expression, ih.1, ih.2, noService, and_false,
        exists_false, false_and, true_and, and_assoc, exists_and_left]
      grind
    . intro es s vs t
      cases es <;> simp only [Arguments, StreamArgs, ih.1, ih.2, true_and,
        and_assoc, exists_and_left]
      grind

/-- Agreement for any service semantics, stated without an interpreter. -/
theorem Calculates.usingService (svc : Service) (e : Expr) (env : EvalEnv) (cs : Calls)
    (v : Value) (rest : Calls) : Calculates e env cs v rest <->
      StreamOnly e /\ exists n, Expression svc env n e {remainingCalls := cs} v
        {remainingCalls := rest} := by
  simp only [Calculates, (restrict env _ svc).1, exists_and_left]

theorem Calculates.exact (p : Program) (e : Expr) (env : EvalEnv) (cs : Calls) (v : Value)
    (rest : Calls) : Calculates e env cs v rest <->
      StreamOnly e /\ Eventually p e env cs v rest := by
  rw [Calculates.usingService interpreterService]
  apply and_congr_right'
  constructor
  . intro ok
    let .intro n h := ok
    exact .intro n (fun f le => ((exactEvaluation p env f).1 ..).mpr
      ((weaken env le).1 _ _ _ _ h))
  . intro ok
    let .intro n h := ok
    exact .intro n (((exactEvaluation p env n).1 ..).mp (h n (Nat.le_refl _)))

theorem Calculates.sound {env e cs v rest} (h : Calculates e env cs v rest) (p : Program) :
    Eventually p e env cs v rest :=
  ((Calculates.exact p ..).mp h).2

end Gnosis.Verifier.Stream
