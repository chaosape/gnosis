import Compiler.IRExecution
import Language.MemoryLayout

/-! Mathematical interpretation of decoded operations. Magnitudes are
unbounded naturals. Signed comparisons use the half-range boundary.
Only opaque token equality is modeled for pointers. -/
namespace Gnosis.Compiler.Machine.IR.IntegerModel

inductive Raw where
  | void
  | bit (x : Nat)
  | small (x : Nat)
  | wide (x : Nat)
  | token (x : Nat)
  | invalid

def read : Word -> Raw
  | .void => .void
  | .bit b => .bit b.toNat
  | .w32 n => .small n.toNat
  | .w64 n => .wide n.toNat
  | .ptr p => .token p
  | .unsupported => .invalid

def signed (w n : Nat) : Int :=
  if n < 2^(w-1) then n else (n : Int) - (2^w : Nat)

def flag (b : Bool) : Option Raw := some (.bit b.toNat)

def compute : Op -> Raw -> Raw -> Option Raw
  | .slt32, .small x, .small y => flag (signed 32 x < signed 32 y)
  | .sge32, .small x, .small y => flag (signed 32 x >= signed 32 y)
  | .sgt32, .small x, .small y => flag (signed 32 x > signed 32 y)
  | .slt64, .wide x, .wide y => flag (signed 64 x < signed 64 y)
  | .sgt64, .wide x, .wide y => flag (signed 64 x > signed 64 y)
  | .eq32, .small x, .small y => flag (x == y)
  | .eq64, .wide x, .wide y => flag (x == y)
  | .eqPtr, .token x, .token y => flag (x == y)
  | .ule64, .wide x, .wide y => flag (x <= y)
  | .sext, .small x, .void => some (.wide ((signed 32 x % (2^64 : Int)).toNat))
  | .xor1, .bit x, .bit y => flag (x != y)
  | .add32, .small x, .small y => some (.small ((x+y) % 2^32))
  | .add64, .wide x, .wide y => some (.wide ((x+y) % 2^64))
  | .sub32, .small x, .small y => some (.small ((x+2^32-y) % 2^32))
  | .sub64, .wide x, .wide y => some (.wide ((x+2^64-y) % 2^64))
  | _,_,_ => none

theorem signedValue {w : Nat} (positive : 0 < w) (v : BitVec w) :
    v.toInt = signed w v.toNat := by
  cases w with
  | zero => contradiction
  | succ k =>
    rw [BitVec.toInt_eq_toNat_cond,signed,Nat.pow_succ]
    simp only [Nat.add_sub_cancel]
    split <;> split <;> omega

private theorem diff {n : Nat} (a b : BitVec n) :
    (a-b).toNat = (a.toNat + 2^n - b.toNat) % 2^n := by
  rw [BitVec.toNat_sub]
  have := b.isLt
  congr 1
  omega

private theorem extend (v : BitVec 32) :
    (v.signExtend 64).toNat = (signed 32 v.toNat % (2^64 : Int)).toNat := by
  rw [<- signedValue (by decide) v]
  change (BitVec.ofInt 64 v.toInt).toNat = _
  rw [BitVec.toNat_ofInt]
  rfl

private theorem xorBit (a b : BitVec 1) : (a ^^^ b).toNat = (a.toNat != b.toNat).toNat := by
  revert a b
  decide

private theorem equalBits {w : Nat} (a b : BitVec w) : (a == b) = (a.toNat == b.toNat) := by
  apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_inj]

theorem agreement (op : Op) (x y : Word) :
    (op.eval x y).map read = compute op (read x) (read y) := by
  cases op <;> cases x <;> cases y <;> first | rfl | skip
  all_goals
    simp only [Op.eval, Option.map_some,read,compute,flag, BitVec.toNat_ofBool,
      diff, extend, xorBit, equalBits, signedValue (by decide : 0 < 32),
      signedValue (by decide : 0 < 64)]

theorem operation {regs : Registers} {a b : Atom} {x y z : Word} (op : Op)
    (ha : a.read regs = some x) (hb : b.read regs = some y) (layout : Layout)
    (bank : Blocks.Frames.Bank) :
    evaluate layout bank regs (.op op a b) = .done z <->
      compute op (read x) (read y) = some (read z) := by
  rw [<- agreement]
  simp only [evaluate,ha,hb,bind,Option.bind]
  cases e : op.eval x y with
  | none => simp [Trace.read]
  | some v =>
    have inj : read v = read z <-> v = z := by
      cases v <;> cases z <;> simp [read,BitVec.toNat_inj]
    simp [Trace.read,inj]

open Gnosis.Language.Memory
theorem storage (n x : Nat) : Blocks.Frames.bytes n x = little n x := by
  induction n generalizing x <;> simp [Blocks.Frames.bytes,little, *]

theorem word32 (v : Int32) :
    Blocks.Frames.pack (Word.encode (.i32 v)) = .scalar (Gnosis.Language.Memory.emit (.i32 v)) := by
  simp only [Word.encode,Blocks.Frames.pack,Gnosis.Language.Memory.emit,word,storage]
  rfl

theorem word64 (v : Int64) :
    Blocks.Frames.pack (Word.encode (.i64 v)) = .scalar (Gnosis.Language.Memory.emit (.i64 v)) := by
  simp only [Word.encode,Blocks.Frames.pack,Gnosis.Language.Memory.emit,wide,storage]
  rfl

end Gnosis.Compiler.Machine.IR.IntegerModel
