import Language.Operational
import Libraries.Object

/-! Lossless encodings from the Lean API state and events into the binary tree
used by the SL logical-API definitions. These functions construct syntax.
They are not yet proofs of a semantic correspondence. -/

namespace Gnosis.Language.ApiCode

open Gnosis.Libraries.Object
open Gnosis.Language

def pair (left right : Data) : Data := .fork left right

def list {alpha : Type} (encode : alpha -> Data) : List alpha -> Data
  | [] => .leaf
  | value :: rest => .fork (encode value) (list encode rest)

def option {alpha : Type} (encode : alpha -> Data) : Option alpha -> Data
  | none => .leaf
  | some value => .fork .leaf (encode value)

def int32 (value : Int32) : Data :=
  let signed := value.toInt
  let sign : Data := if signed < 0 then .fork .leaf .leaf else .leaf
  .fork sign (natCode signed.natAbs)

def int64 (value : Int64) : Data :=
  let signed := value.toInt
  let sign : Data := if signed < 0 then .fork .leaf .leaf else .leaf
  .fork sign (natCode signed.natAbs)

def uint32 (value : UInt32) : Data :=
  natCode value.toNat

def byte (value : UInt8) : Data :=
  natCode value.toNat

def ptr (value : Ptr) : Data :=
  natCode value.id

def drawResult : DrawResult -> Data
  | .ok value => .fork .leaf (int32 value)
  | .error => .fork (.fork .leaf .leaf) .leaf

def node : Node -> Data
  | .raw => .leaf
  | .value value => .fork .leaf (int32 value)
  | .ready value next =>
      .fork (.fork .leaf .leaf) (.fork (int32 value) (ptr next))

def heap (entries : List (Prod Nat Node)) : Data :=
  list (fun entry => .fork (natCode entry.1) (node entry.2)) entries

def state (value : ApiState) : Data :=
  pair (heap value.heap)
    (pair (list natCode value.used)
      (pair (natCode value.nextId)
        (pair (option int32 value.openRng)
          (list byte value.stdout))))

theorem natCode_injective {left right : Nat}
    (equal : natCode left = natCode right) : left = right := by
  induction left generalizing right with
  | zero =>
      cases right with
      | zero => rfl
      | succ right => simp [natCode] at equal
  | succ left ih =>
      cases right with
      | zero => simp [natCode] at equal
      | succ right =>
          simp only [natCode, Data.fork.injEq, true_and] at equal
          exact congrArg Nat.succ (ih equal)

theorem pair_injective {a b c d : Data}
    (equal : pair a b = pair c d) : a = c /\ b = d := by
  simpa only [pair, Data.fork.injEq] using equal

theorem list_injective {alpha : Type} {encode : alpha -> Data}
    (injective : forall {left right}, encode left = encode right -> left = right) :
    forall {left right : List alpha}, list encode left = list encode right -> left = right := by
  intro left
  induction left with
  | nil =>
      intro right equal
      cases right with
      | nil => rfl
      | cons head tail => simp [list] at equal
  | cons head tail ih =>
      intro right equal
      cases right with
      | nil => simp [list] at equal
      | cons other rest =>
          simp only [list, Data.fork.injEq] at equal
          rw [injective equal.1, ih equal.2]

theorem option_injective {alpha : Type} {encode : alpha -> Data}
    (injective : forall {left right}, encode left = encode right -> left = right) :
    forall {left right : Option alpha}, option encode left = option encode right -> left = right := by
  intro left right equal
  cases left with
  | none =>
      cases right with
      | none => rfl
      | some right => simp [option] at equal
  | some left =>
      cases right with
      | none => simp [option] at equal
      | some right =>
          simp only [option, Data.fork.injEq, true_and] at equal
          exact congrArg Option.some (injective equal)

private theorem signed_injective {left right : Int}
    (sign : decide (left < 0) = decide (right < 0))
    (magnitude : left.natAbs = right.natAbs) : left = right := by
  by_cases leftNegative : left < 0 <;> by_cases rightNegative : right < 0
  . have leftNonnegative : 0 <= -left := by omega
    have rightNonnegative : 0 <= -right := by omega
    have leftAbs : ((-left).natAbs : Int) = -left :=
      Int.ofNat_natAbs_of_nonneg leftNonnegative
    have rightAbs : ((-right).natAbs : Int) = -right :=
      Int.ofNat_natAbs_of_nonneg rightNonnegative
    rw [Int.natAbs_neg] at leftAbs rightAbs
    have magnitudes : ((left.natAbs : Int)) = ((right.natAbs : Int)) :=
      congrArg (fun value : Nat => (value : Int)) magnitude
    omega
  . simp [leftNegative, rightNegative] at sign
  . simp [leftNegative, rightNegative] at sign
  . have leftEq : ((left.natAbs : Int)) = left :=
      Int.ofNat_natAbs_of_nonneg (by omega)
    have rightEq : ((right.natAbs : Int)) = right :=
      Int.ofNat_natAbs_of_nonneg (by omega)
    have magnitudes : ((left.natAbs : Int)) = ((right.natAbs : Int)) :=
      congrArg (fun value : Nat => (value : Int)) magnitude
    omega

theorem int32_injective {left right : Int32}
    (equal : int32 left = int32 right) : left = right := by
  apply Int32.toInt_inj.mp
  by_cases leftNegative : left.toInt < 0 <;>
    by_cases rightNegative : right.toInt < 0
  . simp only [int32, leftNegative, rightNegative, Data.fork.injEq,
      true_and] at equal
    exact signed_injective
      (by simp [leftNegative, rightNegative])
      (natCode_injective equal)
  . simp [int32, leftNegative, rightNegative] at equal
  . simp [int32, leftNegative, rightNegative] at equal
  . simp only [int32, leftNegative, rightNegative, Data.fork.injEq,
      true_and] at equal
    exact signed_injective
      (by simp [leftNegative, rightNegative])
      (natCode_injective equal)

theorem int64_injective {left right : Int64}
    (equal : int64 left = int64 right) : left = right := by
  apply Int64.toInt_inj.mp
  by_cases leftNegative : left.toInt < 0 <;>
    by_cases rightNegative : right.toInt < 0
  . simp only [int64, leftNegative, rightNegative, Data.fork.injEq,
      true_and] at equal
    exact signed_injective
      (by simp [leftNegative, rightNegative])
      (natCode_injective equal)
  . simp [int64, leftNegative, rightNegative] at equal
  . simp [int64, leftNegative, rightNegative] at equal
  . simp only [int64, leftNegative, rightNegative, Data.fork.injEq,
      true_and] at equal
    exact signed_injective
      (by simp [leftNegative, rightNegative])
      (natCode_injective equal)

theorem ptr_injective {left right : Ptr}
    (equal : ptr left = ptr right) : left = right := by
  cases left
  cases right
  simp only [ptr] at equal
  have ids := natCode_injective equal
  simp only [Ptr.mk.injEq]
  exact ids

theorem byte_injective {left right : UInt8}
    (equal : byte left = byte right) : left = right :=
  UInt8.toNat_inj.mp (natCode_injective equal)

theorem node_injective {left right : Node}
    (equal : node left = node right) : left = right := by
  cases left with
  | raw =>
      cases right with
      | raw => rfl
      | value value => simp [node] at equal
      | ready value next => simp [node] at equal
  | value leftValue =>
      cases right with
      | raw => simp [node] at equal
      | value rightValue =>
          simp only [node, Data.fork.injEq, true_and] at equal
          exact congrArg Node.value (int32_injective equal)
      | ready rightValue rightNext => simp [node] at equal
  | ready leftValue leftNext =>
      cases right with
      | raw => simp [node] at equal
      | value rightValue => simp [node] at equal
      | ready rightValue rightNext =>
          simp only [node, Data.fork.injEq, true_and] at equal
          rw [int32_injective equal.1, ptr_injective equal.2]

theorem heapEntry_injective {left right : Prod Nat Node}
    (equal : pair (natCode left.1) (node left.2) =
      pair (natCode right.1) (node right.2)) : left = right := by
  have fields := pair_injective equal
  exact Prod.ext (natCode_injective fields.1) (node_injective fields.2)

theorem heap_injective {left right : List (Prod Nat Node)}
    (equal : heap left = heap right) : left = right :=
  list_injective heapEntry_injective equal

theorem state_injective {left right : ApiState}
    (equal : state left = state right) : left = right := by
  unfold state at equal
  have outer := pair_injective equal
  have usedNext := pair_injective outer.2
  have nextRng := pair_injective usedNext.2
  have rngOut := pair_injective nextRng.2
  have heaps := heap_injective outer.1
  have used := list_injective natCode_injective usedNext.1
  have next := natCode_injective nextRng.1
  have rng := option_injective int32_injective rngOut.1
  have out := list_injective byte_injective rngOut.2
  cases left
  cases right
  simp only [ApiState.mk.injEq]
  exact And.intro heaps
    (And.intro used (And.intro next (And.intro rng out)))

def event : Event -> Data
  | .rngOpen status handle =>
      .fork .leaf (.fork (int32 status) (option int32 handle))
  | .alloc cell =>
      .fork (.fork .leaf .leaf) (option ptr cell)
  | .draw handle result =>
      .fork (.fork .leaf (.fork .leaf .leaf))
        (.fork (int32 handle) (drawResult result))
  | .storeValue cell value =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))
        (.fork (ptr cell) (int32 value))
  | .storeNext cell next =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))
        (.fork (ptr cell) (ptr next))
  | .loadValue cell value =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))
        (.fork (ptr cell) (int32 value))
  | .loadNext cell next =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))
        (.fork (ptr cell) (ptr next))
  | .release cell =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))
        (ptr cell)
  | .rngClose handle status =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))
        (.fork (int32 handle) (int32 status))
  | .stdoutWrite bytes returned =>
      .fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))
        (.fork (list byte bytes) (int64 returned))

def step (before : ApiState) (ev : Event) (after : ApiState) : Data :=
  pair (state before) (pair (event ev) (state after))

end Gnosis.Language.ApiCode
