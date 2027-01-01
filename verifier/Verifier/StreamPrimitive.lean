import Libraries.Primitives
import Verifier.StreamLocals
import Verifier.StreamExecution

namespace Gnosis.Verifier.Stream.Primitive

open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries.Object Gnosis.Libraries.Primitives

def opCode : StreamOp -> Nat
  | .newBuffer => 0 | .freeBuffer => 1 | .openInput => 2 | .read => 3
  | .write => 4 | .close => 5 | .report => 6
  | .bufferByte => 7 | .argByte => 8 | .putByte => 9 | .putInt => 10 | .selectInputs => 11

def request (op : StreamOp) (args : List Value) : Data :=
  taggedCode (opCode op) (ApiCode.list valueCode args)

def call (c : StreamCall) : Data := .fork (request c.op c.args) (valueCode c.result)

theorem call_injective {a b : StreamCall} (eq : call a = call b) : a = b := by
  cases a with
  | mk x xs u =>
    cases b with
    | mk y ys v =>
      simp only [call, request, taggedCode, Data.fork.injEq] at eq
      have tag := tagCode_injective eq.1.1
      have same : x = y := by cases x <;> cases y <;> simp_all [opCode]
      rw [same, ApiCode.list_injective value_injective eq.1.2, value_injective eq.2]

def Take (cs : Calls) (op : StreamOp) (args : List Value) (v : Value) (rest : Calls) :=
  ApiEmbedding.quoted theory takeSlot
    (.fork (ApiCode.list call cs)
      (.fork (request op args) (.fork (valueCode v) (ApiCode.list call rest))))

theorem take_iff (cs : Calls) (op : StreamOp) (args : List Value) (v : Value) (rest : Calls) :
    Take cs op args v rest <-> cs = .mk op args v :: rest := by
  rw [Take, ApiEmbedding.quoted_iff, take_exact]
  change ApiCode.list call cs = ApiCode.list call (.mk op args v :: rest) <-> _
  exact .intro (ApiCode.list_injective call_injective) (congrArg _)

def Test (x : Int) (negative equal positive : Bool) (v : Value) : Prop :=
  exists d, ApiEmbedding.quoted theory signSlot (.fork (signed x) d) /\
    ((d = minus /\ v = .bool negative) \/ (d = zero /\ v = .bool equal) \/
      (d = plus /\ v = .bool positive))

theorem test_iff (x : Int) (negative equal positive : Bool) (v : Value) :
    Test x negative equal positive v <->
      v = .bool (if x < 0 then negative else if x = 0 then equal else positive) := by
  simp only [Test, ApiEmbedding.quoted_iff, sign_exact, exists_eq_left, sign]
  split <;> simp [minus, zero, plus] <;> split <;> simp_all

def Unary : UnOp -> Value -> Value -> Prop
  | .i32LtZero, .i32 x, v => Test x.toInt true false false v
  | .i32GeZero, .i32 x, v => Test x.toInt false true true v
  | .i32EqZero, .i32 x, v => Test x.toInt false true false v
  | .i32SgtZero, .i32 x, v => Test x.toInt false false true v
  | .i64SltZero, .i64 x, v => Test x.toInt true false false v
  | .i64SgtZero, .i64 x, v => Test x.toInt false false true v
  | .i32ToI64, .i32 x, v => v = .i64 x.toInt64
  | .i64Neg, .i64 x, v => v = .i64 (-x)
  | .ptrIsNull, .ptr x, v => v = .bool x.isNull
  | .boolNot, .bool x, v => v = .bool (!x)
  | _, _, _ => False

def Success {A : Type} (m : Eval A) (s : RuntimeState) (v : A) (t : RuntimeState) :=
  m.run s = (.ok v, t)

theorem pure_iff {A : Type} (x v : A) (s t : RuntimeState) :
    Success (pure x) s v t <-> v = x /\ t = s := by
  change ((Except.ok x : Except String A), s) = (.ok v,t) <-> _
  simp [eq_comm]

theorem fail_iff {A : Type} (msg : String) (v : A) (s t : RuntimeState) :
    Success (failEval msg) s v t <-> False := by
  change ((Except.error msg : Except String A), s) = (.ok v,t) <-> _
  simp

theorem bind_iff {A B : Type} (m : Eval A) (k : A -> Eval B) (s t : RuntimeState) (v : B) :
    Success (m >>= k) s v t <->
      exists a u, Success m s a u /\ Success (k a) u v t := by
  unfold Success
  rw [runBind]
  cases m.run s with
  | mk r u =>
    cases r with
    | error e =>
      constructor
      . intro h; cases h
      . intro h; let .intro _ (.intro _ (.intro eq _)) := h; cases eq
    | ok a =>
      constructor
      . intro h; exact .intro a (.intro u (.intro rfl h))
      . intro h
        let .intro _ (.intro _ (.intro eq done)) := h
        cases eq; exact done

theorem unary_iff (op : UnOp) (a v : Value) (s t : RuntimeState) :
    Success (evalUnary op a) s v t <-> Unary op a v /\ t = s := by
  cases op <;> cases a <;> simp only [evalUnary, Unary, fail_iff, false_and, pure_iff, test_iff]
  all_goals
    apply and_congr_left'
    apply iff_of_eq
    apply congrArg (fun b => v = Value.bool b)
    apply Bool.eq_iff_iff.mpr
    simp only [ge_iff_le, gt_iff_lt, decide_eq_true_eq, beq_iff_eq, Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt,
      Int32.le_iff_toInt_le, Int32.toInt_zero, Int64.toInt_zero, <- Int32.toInt_inj]
    split <;> try split
    all_goals simp <;> omega

/-- A stream reply consumes exactly one record and leaves all other
components of the runtime state unchanged. -/
def Reply (op : StreamOp) (args : List Value) (s : RuntimeState) (v : Value)
    (t : RuntimeState) :=
  valueOfType op.signature.result v = true /\
  exists rest, Take s.remainingCalls op args v rest /\ t = {s with remainingCalls := rest}

theorem require_iff (ty : Ty) (a v : Value) (s t : RuntimeState) :
    Success (requireValue ty a) s v t <->
      valueOfType ty a = true /\ v = a /\ t = s := by
  unfold requireValue
  split <;> simp_all [pure_iff, fail_iff]

theorem receive_iff (op : StreamOp) (args : List Value) (s t : RuntimeState) (v : Value) :
    Success (receive op args) s v t <-> Reply op args s v t := by
  have getStep (a b : RuntimeState) : Success get s a b <-> a = s /\ b = s :=
    pure_iff s a s b
  have setStep (a b c : RuntimeState) (u : Unit) : Success (set a) b u c <-> u = () /\ c = a :=
    pure_iff () u a c
  rw [receive, bind_iff]
  simp only [getStep, Reply, take_iff, and_assoc]
  cases h : s.remainingCalls with
  | nil => simp [h, fail_iff]
  | cons c rest =>
    cases c with
    | mk tag values result =>
      by_cases x : tag = op
      . subst tag
        by_cases y : values = args
        . subst values
          simp [h, bind_iff, require_iff, pure_iff, setStep, and_assoc, -bind_pure_comp]
          by_cases eq : v = result
          . rw [eq]
          . simp [eq, Ne.symm eq]
        . simp [h, y, fail_iff, bind_iff]
      . simp [h, x, fail_iff, bind_iff]

end Gnosis.Verifier.Stream.Primitive
