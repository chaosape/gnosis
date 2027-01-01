import Compiler.Machine

/-! Data for the emitted LLVM subset. Decoding and execution use no
source expressions, statement tree, named chunks or printer callbacks.
Signedness is on instructions. The data in an i32 slot is 32 bits. -/
namespace Gnosis.Compiler.Machine.IR
open Gnosis.Language

inductive Atom where
  | imm (w : Word)
  | reg (i : Nat)
  deriving DecidableEq, Repr

inductive Op where
  | slt32 | sge32 | eq32 | sgt32 | sext
  | slt64 | sgt64 | eqPtr | xor1 | add32 | sub32 | add64 | sub64 | ule64 | eq64
  deriving DecidableEq, Repr

abbrev Slot := Prod String Ty
abbrev Args := List (Prod Ty Atom)

inductive RHS where
  | load (slot : Slot)
  | op (code : Op) (a b : Atom)
  | service (name : String) (result : Ty) (args : Args)
  deriving DecidableEq, Repr

inductive Line where
  | assign (dst : Option Nat) (rhs : RHS)
  | store (slot : Slot) (value : Atom)
  | parameter (slot : Slot) (i : Nat)
  | call (name : String) (binary : Bool) (a b : Atom) (dst : Nat)
  | ret (ty : Ty) (a : Atom)
  | label (i : Nat)
  | branch (a : Atom) (yes no : Nat)
  | jump (i : Nat)
  deriving DecidableEq, Repr

structure Layout where
  slots : List Slot
  code : List Line
  deriving DecidableEq, Repr

structure Proc where
  name : String
  result : Ty
  args : List Ty
  layout : Layout
  deriving DecidableEq, Repr

abbrev Module := List Proc

def Op.args : Op -> Prod Ty Ty
  | .slt32 | .sge32 | .eq32 | .sgt32 | .add32 | .sub32 => (.i32,.i32)
  | .sext => (.i32,.unit)
  | .slt64 | .sgt64 | .add64 | .sub64 | .ule64 | .eq64 => (.i64,.i64)
  | .eqPtr => (.ptr,.ptr)
  | .xor1 => (.bool,.bool)

def Op.result : Op -> Ty
  | .sext | .add64 | .sub64 => .i64
  | .add32 | .sub32 => .i32
  | _ => .bool

def RHS.result : RHS -> Ty
  | .load s => s.2
  | .op c .. => c.result
  | .service _ t _ => t

/-- Modular arithmetic with no overflow promises. No instruction in
this fragment divides, shifts or converts an integer to a pointer. -/
def Op.eval : Op -> Word -> Word -> Option Word
  | .slt32, .w32 a, .w32 b => some (.bit (BitVec.ofBool (a.toInt < b.toInt)))
  | .sge32, .w32 a, .w32 b => some (.bit (BitVec.ofBool (a.toInt >= b.toInt)))
  | .eq32, .w32 a, .w32 b => some (.bit (BitVec.ofBool (a == b)))
  | .sgt32, .w32 a, .w32 b => some (.bit (BitVec.ofBool (a.toInt > b.toInt)))
  | .sext, .w32 a, .void => some (.w64 (a.signExtend 64))
  | .slt64, .w64 a, .w64 b => some (.bit (BitVec.ofBool (a.toInt < b.toInt)))
  | .sgt64, .w64 a, .w64 b => some (.bit (BitVec.ofBool (a.toInt > b.toInt)))
  | .eqPtr, .ptr a, .ptr b => some (.bit (BitVec.ofBool (a == b)))
  | .xor1, .bit a, .bit b => some (.bit (a ^^^ b))
  | .add32, .w32 a, .w32 b => some (.w32 (a+b))
  | .sub32, .w32 a, .w32 b => some (.w32 (a-b))
  | .add64, .w64 a, .w64 b => some (.w64 (a+b))
  | .sub64, .w64 a, .w64 b => some (.w64 (a-b))
  | .ule64, .w64 a, .w64 b => some (.bit (BitVec.ofBool (a.toNat <= b.toNat)))
  | .eq64, .w64 a, .w64 b => some (.bit (BitVec.ofBool (a == b)))
  | _, _, _ => none

end Gnosis.Compiler.Machine.IR
