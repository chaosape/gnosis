import Language.Core
import Language.Model

/-! Scalar instructions shared by the executable target and LLVM printer.
Integer storage forgets signedness. The comparison opcode chooses it.
Pointer values are abstract handles, with zero reserved for null. -/
namespace Gnosis.Compiler.Machine
open Gnosis.Language

inductive Word where
  | void
  | bit (v : BitVec 1)
  | w32 (v : BitVec 32)
  | w64 (v : BitVec 64)
  | ptr (id : Nat)
  | unsupported
  deriving DecidableEq, Repr

def Word.encode : Value -> Word
  | .unit => .void
  | .bool b => .bit (BitVec.ofBool b)
  | .i32 x => .w32 x.toBitVec
  | .u32 x => .w32 x.toBitVec
  | .i64 x => .w64 x.toBitVec
  | .ptr p => .ptr p.id
  | .draw _ | .bytes _ => .unsupported

inductive Instr (A : Type) where
  | slt32 (x y : A)
  | sge32 (x y : A)
  | eq32 (x y : A)
  | sgt32 (x y : A)
  | sext (x : A)
  | slt64 (x y : A)
  | sgt64 (x y : A)
  | eqPtr (x y : A)
  | xor1 (x y : A)
  | add32 (x y : A)
  | sub32 (x y : A)
  | add64 (x y : A)
  | sub64 (x y : A)
  | ule64 (x y : A)
  | eq64 (x y : A)

def unary {A : Type} (op : UnOp) (x zero32 zero64 null truth : A) : Instr A :=
  match op with
  | .i32LtZero => .slt32 x zero32
  | .i32GeZero => .sge32 x zero32
  | .i32EqZero => .eq32 x zero32
  | .i32SgtZero => .sgt32 x zero32
  | .i32ToI64 => .sext x
  | .i64Neg => .sub64 zero64 x
  | .i64SltZero => .slt64 x zero64
  | .i64SgtZero => .sgt64 x zero64
  | .ptrIsNull => .eqPtr x null
  | .boolNot => .xor1 x truth

def binary {A : Type} (op : BinOp) (x y : A) : Instr A :=
  match op with
  | .u32Sub | .i32Sub => .sub32 x y
  | .u32Eq => .eq32 x y
  | .i32Add => .add32 x y
  | .i64Add => .add64 x y
  | .i64Sub => .sub64 x y
  | .i64Ule => .ule64 x y
  | .i64Eq => .eq64 x y

def bit (b : Bool) : Option Word := some (.bit (BitVec.ofBool b))

def Instr.eval : Instr Word -> Option Word
  | .slt32 (.w32 x) (.w32 y) => bit (x.toInt < y.toInt)
  | .sge32 (.w32 x) (.w32 y) => bit (x.toInt >= y.toInt)
  | .eq32 (.w32 x) (.w32 y) => bit (x == y)
  | .sgt32 (.w32 x) (.w32 y) => bit (x.toInt > y.toInt)
  | .sext (.w32 x) => some (.w64 (x.signExtend 64))
  | .slt64 (.w64 x) (.w64 y) => bit (x.toInt < y.toInt)
  | .sgt64 (.w64 x) (.w64 y) => bit (x.toInt > y.toInt)
  | .eqPtr (.ptr x) (.ptr y) => bit (x == y)
  | .xor1 (.bit x) (.bit y) => some (.bit (x ^^^ y))
  | .add32 (.w32 x) (.w32 y) => some (.w32 (x + y))
  | .sub32 (.w32 x) (.w32 y) => some (.w32 (x - y))
  | .add64 (.w64 x) (.w64 y) => some (.w64 (x + y))
  | .sub64 (.w64 x) (.w64 y) => some (.w64 (x - y))
  | .ule64 (.w64 x) (.w64 y) => bit (x.toNat <= y.toNat)
  | .eq64 (.w64 x) (.w64 y) => bit (x == y)
  | _ => none

def Instr.render : Instr String -> String
  | .slt32 x y => s!"icmp slt i32 {x}, {y}"
  | .sge32 x y => s!"icmp sge i32 {x}, {y}"
  | .eq32 x y => s!"icmp eq i32 {x}, {y}"
  | .sgt32 x y => s!"icmp sgt i32 {x}, {y}"
  | .sext x => s!"sext i32 {x} to i64"
  | .slt64 x y => s!"icmp slt i64 {x}, {y}"
  | .sgt64 x y => s!"icmp sgt i64 {x}, {y}"
  | .eqPtr x y => s!"icmp eq ptr {x}, {y}"
  | .xor1 x y => s!"xor i1 {x}, {y}"
  | .add32 x y => s!"add i32 {x}, {y}"
  | .sub32 x y => s!"sub i32 {x}, {y}"
  | .add64 x y => s!"add i64 {x}, {y}"
  | .sub64 x y => s!"sub i64 {x}, {y}"
  | .ule64 x y => s!"icmp ule i64 {x}, {y}"
  | .eq64 x y => s!"icmp eq i64 {x}, {y}"

end Gnosis.Compiler.Machine
