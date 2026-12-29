import Libraries.Evaluation
import Verifier.StreamExpression

/-! Encoding for the SL evaluator. A pure row must be justified without
using expression evaluation. Calls never come from this table. -/
namespace Gnosis.Verifier.Stream.Embedded
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object

def un (op : UnOp) := tagCode op.ctorIdx
def bin (op : BinOp) := tagCode op.ctorIdx
def requestTag (op : StreamOp) := tagCode (Primitive.opCode op)
def resultTag (op : StreamOp) := tagCode op.signature.result.ctorIdx

def values := ApiCode.list valueCode
def calls := ApiCode.list Primitive.call

mutual
def code : Expr -> Data
  | .var x => taggedCode 1 (stringCode x)
  | .unit => taggedCode 0 (valueCode .unit)
  | .boolLit b => taggedCode 0 (valueCode (.bool b))
  | .i32Lit x => taggedCode 0 (valueCode (.i32 x))
  | .i64Lit x => taggedCode 0 (valueCode (.i64 x))
  | .u32Lit x => taggedCode 0 (valueCode (.u32 x))
  | .null => taggedCode 0 (valueCode (.ptr Ptr.null))
  | .unary op e => taggedCode 2 (.fork (un op) (code e))
  | .binary op a b => taggedCode 3 (.fork (bin op) (.fork (code a) (code b)))
  | .stream op es => taggedCode 4 (.fork (requestTag op) (.fork (resultTag op) (codes es)))
  | .builtin _ _ => .leaf

def codes : List Expr -> Data
  | [] => .leaf
  | x :: xs => .fork (code x) (codes xs)
end

def Valid (env : EvalEnv) (d : Data) : Prop :=
  (exists x v, d = Evaluation.lookup (stringCode x) (valueCode v) /\ Local.Read env x v) \/
  (exists op a v, d = Evaluation.unary (un op) (valueCode a) (valueCode v) /\
    Primitive.Unary op a v) \/
  (exists op a b v, d = Evaluation.binary (bin op) (valueCode a) (valueCode b) (valueCode v) /\
    Binary op a b v)

def Checked (env : EvalEnv) (rows : List Data) :=
  forall d, Membership.mem rows d -> Valid env d

private theorem un_inj (x y : UnOp) : un x = un y <-> x = y := by
  simp only [un, ProgramMachine.tagEq]
  cases x <;> cases y <;> decide

private theorem bin_inj (x y : BinOp) : bin x = bin y <-> x = y := by
  simp only [bin, ProgramMachine.tagEq]
  cases x <;> cases y <;> decide

private theorem name_inj (x y : String) : stringCode x = stringCode y <-> x = y :=
  .intro name_injective (congrArg _)
private theorem value_inj (x y : Value) : valueCode x = valueCode y <-> x = y :=
  .intro value_injective (congrArg _)

variable {env : EvalEnv} {v : Data}

theorem validRead {x : String} : Valid env (Evaluation.lookup (stringCode x) v) <->
    exists u, v = valueCode u /\ Local.Read env x u := by
  simp [Valid, Evaluation.lookup, Evaluation.unary, Evaluation.binary, taggedCode, tagCode,
    name_inj, and_assoc]

theorem validUnary {op : UnOp} {a : Value} :
    Valid env (Evaluation.unary (un op) (valueCode a) v) <->
    exists u, v = valueCode u /\ Primitive.Unary op a u := by
  simp [Valid, Evaluation.lookup, Evaluation.unary, Evaluation.binary, taggedCode, tagCode,
    un_inj, value_inj, and_assoc]

theorem validBinary {op : BinOp} {a b : Value} :
    Valid env (Evaluation.binary (bin op) (valueCode a) (valueCode b) v) <->
    exists u, v = valueCode u /\ Binary op a b u := by
  simp [Valid, Evaluation.lookup, Evaluation.unary, Evaluation.binary, taggedCode, tagCode,
    bin_inj, value_inj, and_assoc]

theorem result_iff (op : StreamOp) (a : Value) :
    (exists d, valueCode a = .fork (resultTag op) d) <-> valueOfType op.signature.result a = true := by
  unfold resultTag
  generalize op.signature.result = ty
  cases ty <;> cases a <;> simp [valueCode, taggedCode, ProgramMachine.tagEq, valueOfType] <;> decide

private theorem op_inj {x y : StreamOp} (h : Primitive.opCode x = Primitive.opCode y) : x = y := by
  cases x <;> cases y <;> simp_all [Primitive.opCode]

theorem reply_iff (op : StreamOp) (vs : List Value) (s : RuntimeState) (v t : Data) :
    ((exists d, v = .fork (resultTag op) d) /\
      calls s.remainingCalls = Evaluation.reply (requestTag op) (values vs) v t) <->
    exists a, exists u : RuntimeState, v = valueCode a /\ t = calls u.remainingCalls /\ Primitive.Reply op vs s a u := by
  constructor
  . intro h
    let .intro ty head := h
    cases eq : s.remainingCalls with
    | nil => rw [eq] at head; cases head
    | cons h rest =>
      rw [eq] at head
      simp only [calls, ApiCode.list, Primitive.call, Primitive.request, taggedCode,
        Evaluation.reply, requestTag, values, Data.fork.injEq, ProgramMachine.tagEq] at head
      have same := op_inj head.1.1.1
      rw [<- head.1.2] at ty
      have args := ApiCode.list_injective value_injective head.1.1.2
      have take : s.remainingCalls = StreamCall.mk op vs h.result :: rest := by
        rw [eq, <- same, <- args]
      exact .intro h.result (.intro {s with remainingCalls := rest} (.intro head.1.2.symm
        (.intro head.2.symm (.intro ((result_iff ..).mp ty)
          (.intro rest (.intro ((Primitive.take_iff ..).mpr take) rfl))))))
  . intro ok
    let .intro a (.intro u (.intro ev (.intro et (.intro ty (.intro rest (.intro take out)))))) := ok
    rw [ev, et, out, (Primitive.take_iff ..).mp take]
    exact .intro ((result_iff ..).mpr ty) rfl

end Gnosis.Verifier.Stream.Embedded
