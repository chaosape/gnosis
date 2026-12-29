import Libraries.Api.ServiceLaws
import Libraries.Api.Adequacy

namespace Gnosis.Libraries.Memory

open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3 v4 v5 v6 pack4 vector)

/-- A missing byte is an uninitialized position, not an allocated zero. -/
abbrev Bytes := List (Option UInt8)

def initialized (bs : List UInt8) : Bytes := bs.map Option.some

def byteCode : Option UInt8 -> Data
  | none => .leaf
  | some b => .fork .leaf (natCode b.toNat)

def encode (xs : Bytes) := vector byteCode xs

private theorem natCode_injective {a b : Nat} (h : natCode a = natCode b) : a = b := by
  induction a generalizing b with
  | zero => cases b <;> first | rfl | cases h
  | succ i ih =>
    cases b with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih (Data.fork.inj h).2)

theorem byteInjective {a b : Option UInt8} (eq : byteCode a = byteCode b) : a = b := by
  cases a <;> cases b <;> simp [byteCode] at eq <;> first
    | rfl
    | exact congrArg Option.some (UInt8.toNat_inj.mp (natCode_injective eq))

theorem encodeInjective {xs ys : Bytes} (eq : encode xs = encode ys) : xs = ys := by
  unfold encode at eq
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      simp only [vector, Data.fork.injEq] at eq
      rw [byteInjective eq.1, ih eq.2]

def splice (xs : Bytes) (off : Nat) (vs : Bytes) : Bytes :=
  xs.take off ++ vs ++ xs.drop (off + vs.length)

/- Positive SL definition of a bounded overwrite. Skipping consumes a
position in the same allocation. Writing consumes a position in both
the old allocation and the payload. No rule extends an allocation. -/
abbrev signatureSlots : Slots := [[U]]
def patchSlot : Slot signatureSlots [U] := .here

def patchBody : Body signatureSlots [U] :=
  let finish : Body signatureSlots [U,U] :=
    .equal v1 (pack4 v0 .leaf .leaf v0)
  let put : Body signatureSlots [U,U,U,U,U,U] :=
    .both (.equal v5 (pack4 (.fork v4 v3) .leaf (.fork v2 v1) (.fork v2 v0)))
      (.call patchSlot (pack4 v3 .leaf v1 v0))
  let skip : Body signatureSlots [U,U,U,U,U,U] :=
    .both (.equal v5 (pack4 (.fork v4 v3) (.fork .leaf v2) v1 (.fork v4 v0)))
      (.call patchSlot (pack4 v3 v2 v1 v0))
  .either (.someValue finish)
    (.either (.someValue (.someValue (.someValue (.someValue (.someValue put)))))
      (.someValue (.someValue (.someValue (.someValue (.someValue skip))))))

def equations : {G : Scope} -> Slot signatureSlots G -> Body signatureSlots G
  | _, .here => patchBody
  | _, .there i => nomatch i

def program : Api.Program signatureSlots := {body := equations}

def args (old off data out : Data) := Data.fork old (.fork off (.fork data out))

private theorem unfoldPatch (xs i vs out : Data) :
    Holds program patchSlot (args xs i vs out) <->
      (i = .leaf /\ vs = .leaf /\ out = xs) \/
      (exists a as' b bs tail, xs = .fork a as' /\ i = .leaf /\ vs = .fork b bs /\
        out = .fork b tail /\ Holds program patchSlot (args as' .leaf bs tail)) \/
      (exists a as' k tail, xs = .fork a as' /\ i = .fork .leaf k /\
        out = .fork a tail /\ Holds program patchSlot (args as' k vs tail)) := by
  change Run program (single _) patchBody <-> _
  simp [patchBody, Run.choice, Run.test, Run.existsValue, Run.pair, Run.invoke,
    Expr.get, Services.fork, Services.pair, pack4, args, v0, v1, v2, v3, v4, v5,
    single, Api.bind, and_assoc]

theorem patch_exact (xs : Bytes) (i : Nat) (vs : Bytes) (out : Data) :
    Holds program patchSlot (args (encode xs) (natCode i) (encode vs) out) <->
      i + vs.length <= xs.length /\ out = encode (splice xs i vs) := by
  unfold encode
  induction xs generalizing i vs out with
  | nil => rw [unfoldPatch]; cases i <;> cases vs <;> simp [vector, natCode, splice]
  | cons x xs ih =>
    rw [unfoldPatch]
    cases i with
    | zero =>
      cases vs with
      | nil => simp [vector, natCode, splice]
      | cons v vs =>
        specialize ih 0 vs
        simp only [natCode] at ih
        simp [ih, vector, natCode, splice, and_assoc]
        exact and_comm
    | succ i =>
      simp [vector, natCode, ih, splice, and_assoc, Nat.succ_add]
      exact and_comm

def Patch (xs : Bytes) (i : Nat) (vs : List UInt8) (ys : Bytes) :=
  Provable program patchSlot (args (encode xs) (natCode i) (encode (initialized vs)) (encode ys))

theorem patch_iff (xs : Bytes) (i : Nat) (vs : List UInt8) (ys : Bytes) :
    Patch xs i vs ys <-> i + vs.length <= xs.length /\ ys = splice xs i (initialized vs) := by
  rw [Patch, adequate, patch_exact]
  simp only [initialized, List.length_map]
  exact and_congr_right (fun _ => .intro encodeInjective (congrArg encode))

def writeBytes (old : Bytes) (off : Nat) (bs : List UInt8) : Option Bytes :=
  if off + bs.length <= old.length then some (splice old off (initialized bs)) else none

theorem write_iff {old out : Bytes} {off : Nat} {bs : List UInt8} :
    writeBytes old off bs = some out <-> Patch old off bs out := by
  rw [patch_iff]
  simp [writeBytes, eq_comm]

theorem write_bounds {old out : Bytes} {off : Nat} {bs : List UInt8}
    (h : writeBytes old off bs = some out) :
    off + bs.length <= old.length /\ out.length = old.length := by
  let .intro fits eq := (patch_iff ..).mp (write_iff.mp h)
  rw [eq]
  refine .intro fits ?_
  simp only [splice, List.length_append, List.length_take, initialized, List.length_map,
    List.length_drop]
  omega

/-- Split out exactly the overwritten bytes. Both sides have identical
prefix and suffix, including any still uninitialized positions. -/
theorem split_write {old out : Bytes} {off : Nat} {bs : List UInt8}
    (h : writeBytes old off bs = some out) :
    exists pre mid post : Bytes, pre.length = off /\ mid.length = bs.length /\
      old = pre ++ (mid ++ post) /\ out = pre ++ (initialized bs ++ post) := by
  let .intro fits eq := (patch_iff ..).mp (write_iff.mp h)
  refine .intro (old.take off) (.intro ((old.drop off).take bs.length)
    (.intro ((old.drop off).drop bs.length) ?_))
  simp only [List.length_take, List.length_drop, List.take_append_drop]
  refine .intro (by omega) (.intro (by omega) (.intro trivial ?_))
  simp [eq, splice, initialized]

def unpack : Bytes -> Option (List UInt8)
  | [] => some []
  | none :: _ => none
  | some b :: rest => (unpack rest).map (b :: .)

theorem unpack_iff (xs : Bytes) (bs : List UInt8) :
    unpack xs = some bs <-> xs = initialized bs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp [unpack, initialized]
  | cons v xs ih =>
    cases v <;> cases bs <;>
      simp [unpack, Option.map_eq_some_iff, ih, initialized, and_comm, and_assoc]

def readBytes (old : Bytes) (off n : Nat) : Option (List UInt8) :=
  if off + n <= old.length then unpack ((old.drop off).take n) else none

theorem read_write {old out : Bytes} {off : Nat} {bs : List UInt8}
    (h : writeBytes old off bs = some out) :
    readBytes out off bs.length = some bs := by
  have bound := write_bounds h
  rw [readBytes, ite_eq_left (by omega), unpack_iff]
  let .intro pre (.intro mid (.intro post
    (.intro size (.intro _ (.intro _ eq))))) := split_write h
  rw [eq, <- size, List.drop_left]
  have same : (initialized bs).length = bs.length := List.length_map _
  rw [<- same, List.take_left]

end Gnosis.Libraries.Memory
