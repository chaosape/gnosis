import Language.Core
import Language.Model
import Libraries.Memory.Heap

namespace Gnosis.Language.Memory

open Gnosis.Libraries.Memory

/-- Translation for any indexed family. Each index fixes the type of the
decoded value. The caller supplies the index independently of the bytes. -/
structure Layout {I : Type} (D : I -> Type) where
  emit : {i : I} -> D i -> List UInt8
  parse : (i : I) -> List UInt8 -> Option (D i)
  roundTrip : forall {i} (x : D i), parse i (emit x) = some x

namespace Layout

variable {I : Type} {D : I -> Type} (rep : Layout D) {i : I}

def store (h : Heap) (p : Address) (x : D i) := write h p (rep.emit x)

def load (h : Heap) (p : Address) (i : I) (width : Nat) : Option (D i) :=
  (read h p width).bind (rep.parse i)

theorem store_load {h t : Heap} {p : Address} {x : D i} (ok : rep.store h p x = some t) :
    rep.load t p i (rep.emit x).length = some x := by
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro seen _)))))) :=
    write_safe ok
  rw [load, seen]
  exact rep.roundTrip x

theorem store_iff {h t : Heap} {p : Address} {x : D i} :
    rep.store h p x = some t <->
      exists old out, lookup h p.id = some old /\ Patch old p.offset (rep.emit x) out /\
        t = h.set (p.id - 1) (some out) := write_exact

theorem injective {x y : D i} (eq : rep.emit x = rep.emit y) : x = y := by
  have same := congrArg (rep.parse i) eq
  rw [rep.roundTrip, rep.roundTrip] at same
  exact Option.some.inj same

end Layout

/-- Fixed width, least significant byte first. -/
def little : Nat -> Nat -> List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat n :: little k (n / 256)

def number : List UInt8 -> Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * number rest

theorem little_length (k n : Nat) : (little k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [little, ih]

theorem little_roundTrip {n k : Nat} (fits : n < 256 ^ k) : number (little k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at fits
    have zero : n = 0 := by omega
    exact zero.symm
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    rw [little, number, ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr fits),
      UInt8.toNat_ofNat']
    exact Nat.mod_add_div n 256

/-- The pointer field carries a representable identity. It is never a
native host address or an implicit permission to access the allocation. -/
inductive Input : Ty -> Type where
  | unit : Input .unit
  | bool (x : Bool) : Input .bool
  | i32 (x : Int32) : Input .i32
  | i64 (x : Int64) : Input .i64
  | u32 (x : UInt32) : Input .u32
  | ptr (id : UInt64) : Input .ptr
  | draw (r : DrawResult) : Input .draw
  | bytes (bs : List UInt8) : Input .bytes

def word (x : Int32) := little 4 x.toUInt32.toNat
def wide (x : UInt64) := little 8 x.toNat

def emit : {i : Ty} -> Input i -> List UInt8
  | _, .unit => []
  | _, .bool b => [if b then 1 else 0]
  | _, .i32 x => word x
  | _, .u32 x => little 4 x.toNat
  | _, .i64 x => wide x.toUInt64
  | _, .ptr a => wide a
  | _, .draw .error => [0]
  | _, .draw (.ok x) => 1 :: word x
  | _, .bytes xs => xs

private def asI32 (bs : List UInt8) := (UInt32.ofNat (number bs)).toInt32

def parse : (i : Ty) -> List UInt8 -> Option (Input i)
  | .unit, bs => if bs.isEmpty then some .unit else none
  | .bool, bs => if bs = [0] then some (.bool false) else
      if bs = [1] then some (.bool true) else none
  | .i32, bs => if bs.length = 4 then some (.i32 (asI32 bs)) else none
  | .u32, bs => if bs.length = 4 then some (.u32 (UInt32.ofNat (number bs))) else none
  | .i64, bs => if bs.length = 8 then some (.i64 (UInt64.ofNat (number bs)).toInt64) else none
  | .ptr, bs => if bs.length = 8 then some (.ptr (UInt64.ofNat (number bs))) else none
  | .draw, bs =>
      match bs with
      | [0] => some (.draw .error)
      | 1 :: payload => if payload.length = 4 then some (.draw (.ok (asI32 payload))) else none
      | _ => none
  | .bytes, bs => some (.bytes bs)

theorem inputRoundTrip {i : Ty} (x : Input i) : parse i (emit x) = some x := by
  have i32 (n : UInt32) : number (little 4 n.toNat) = n.toNat :=
    little_roundTrip n.toNat_lt
  have i64 (n : UInt64) : number (little 8 n.toNat) = n.toNat :=
    little_roundTrip n.toNat_lt
  cases x with
  | unit | bytes => rfl
  | bool b => cases b <;> rfl
  | i32 | i64 | u32 | ptr =>
    simp [parse, emit, word, wide, asI32, little_length, i32, i64]
  | draw r =>
    cases r with
    | error => rfl
    | ok x =>
      change (if (word x).length = 4 then some (Input.draw (.ok (asI32 (word x))))
        else none) = _
      simp [word, asI32, little_length, i32]

def inputLayout : Layout Input := {emit := emit, parse := parse, roundTrip := inputRoundTrip}

def erase : {i : Ty} -> Input i -> Value
  | _, .unit => .unit
  | _, .bool x => .bool x
  | _, .i32 x => .i32 x
  | _, .i64 x => .i64 x
  | _, .u32 x => .u32 x
  | _, .ptr a => .ptr { id := a.toNat }
  | _, .draw r => .draw r
  | _, .bytes bs => .bytes bs

def fromValue : (i : Ty) -> Value -> Option (Input i)
  | .unit, .unit => some .unit
  | .bool, .bool x => some (.bool x)
  | .i32, .i32 x => some (.i32 x)
  | .i64, .i64 x => some (.i64 x)
  | .u32, .u32 x => some (.u32 x)
  | .ptr, .ptr a =>
      if fits : a.id < UInt64.size then some (.ptr (UInt64.ofNatLT a.id fits)) else none
  | .draw, .draw r => some (.draw r)
  | .bytes, .bytes bs => some (.bytes bs)
  | _, _ => none

theorem fromValue_exact {i : Ty} {v : Value} {x : Input i} :
    fromValue i v = some x <-> v = erase x := by
  cases x <;> cases v <;> simp [fromValue, erase]
  rename_i id a
  constructor
  . intro ok
    let .intro _ eq := ok
    cases a
    rw [<- eq]
    rfl
  . intro eq
    subst a
    exact .intro id.toNat_lt (UInt64.toNat_inj.mp rfl)

end Gnosis.Language.Memory
