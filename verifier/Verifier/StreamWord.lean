import Libraries.Word
import Verifier.ProgramEmbedding

namespace Gnosis.Verifier.Stream.Word

open Gnosis.Libraries.Word

def Add (width a b result : Nat) :=
  ApiEmbedding.quoted theory addSlot (packet (bits width a) (bits width b) false (bits width result))

theorem add_iff (width a b result : Nat) :
    Add width a b result <-> result % 2^width = (a+b) % 2^width := by
  rw [Add, ApiEmbedding.quoted_iff, Gnosis.Libraries.Word.exact, Bool.toNat_false, Nat.add_zero]

def Add32 (a b result : Int32) :=
  Add 32 a.toUInt32.toNat b.toUInt32.toNat result.toUInt32.toNat

theorem add32_iff (a b result : Int32) : Add32 a b result <-> result = a + b := by
  rw [Add32, add_iff, Nat.mod_eq_of_lt result.toUInt32.toNat_lt, <- UInt32.toNat_add,
    UInt32.toNat_inj, <- Int32.toUInt32_add]
  exact .intro (fun eq => congrArg UInt32.toInt32 eq) (congrArg _)

theorem sub32_iff (a b result : Int32) : Add32 result b a <-> result = a - b := by
  rw [add32_iff]
  constructor
  . intro eq
    rw [eq, Int32.add_sub_cancel]
  . intro eq
    rw [eq, Int32.sub_add_cancel]

def Add64 (a b result : Int64) :=
  Add 64 a.toUInt64.toNat b.toUInt64.toNat result.toUInt64.toNat

theorem add64_iff (a b result : Int64) : Add64 a b result <-> result = a + b := by
  rw [Add64, add_iff, Nat.mod_eq_of_lt result.toUInt64.toNat_lt, <- UInt64.toNat_add,
    UInt64.toNat_inj, <- Int64.toUInt64_add]
  exact .intro (fun eq => congrArg UInt64.toInt64 eq) (congrArg _)

theorem sub64_iff (a b result : Int64) : Add64 result b a <-> result = a - b := by
  rw [add64_iff]
  constructor
  . intro eq
    rw [eq, Int64.add_sub_cancel]
  . intro eq
    rw [eq, Int64.sub_add_cancel]

end Gnosis.Verifier.Stream.Word
