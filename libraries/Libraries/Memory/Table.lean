import Libraries.Memory.Arithmetic

namespace Gnosis.Libraries.Memory

namespace Allocator

open Api Object
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 pack3 pack4 triple vector)

local macro "expand_table" : tactic =>
  `(tactic| simp [issueBody, editBody, fetchBody,
    hide, Run.test, Run.choice, Run.pair, Run.invoke, Run.existsValue,
    Expr.get, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, succ, single, Api.bind,
    pack3, pack4, Services.pair, Services.fork, Services.triple, args, and_assoc])

private theorem issue_rule (h xs id out : Data) :
    Holds theory issueSlot (args h xs id out) <->
      (h = .leaf /\ id = .fork .leaf .leaf /\ out = .fork (.fork .leaf xs) .leaf) \/
      exists head tail i rest, h = .fork head tail /\ id = .fork .leaf i /\
        out = .fork head rest /\ Holds theory issueSlot (args tail xs i rest) := by
  change Run theory (single _) issueBody <-> _
  expand_table

theorem issue_exact (h : Heap) (xs : Bytes) (id out : Data) :
    Holds theory issueSlot (args (heap h) (encode xs) id out) <->
      id = natCode (next h).id /\ out = heap (issue h xs).1 := by
  unfold heap issue next
  induction h generalizing id out with
  | nil => rw [issue_rule]; simp [natCode, vector, entry]
  | cons a h ih =>
    rw [issue_rule]
    simp [natCode, vector, ih, and_assoc]

def editArgs (h id old v out : Data) := args h id old (.fork v out)

private theorem edit_rule (h id old v out : Data) :
    Holds theory editSlot (editArgs h id old v out) <->
      (exists tail, h = .fork (.fork .leaf old) tail /\ id = .fork .leaf .leaf /\
        out = .fork v tail) \/
      exists a tail k rest, h = .fork a tail /\ id = .fork .leaf k /\ out = .fork a rest /\
        Holds theory editSlot (editArgs tail k old v rest) := by
  change Run theory (single _) editBody <-> _
  unfold editArgs
  expand_table
  apply or_congr_left
  constructor
  case mp =>
    intro found
    let .intro _ (.intro tl (.intro e (.intro i (.intro rfl o)))) := found
    exact .intro tl (.intro e (.intro i o))
  case mpr =>
    intro found
    let .intro tl (.intro e (.intro i o)) := found
    exact .intro old (.intro tl (.intro e (.intro i (.intro rfl o))))

/-- Recover the selected typed block even before the replacement has
been shown well formed. A write uses this to check its hidden payload. -/
theorem edit_live (h : Heap) (id : Nat) (old v out : Data)
    (ok : Holds theory editSlot (editArgs (heap h) (natCode id) old v out)) :
    exists xs, lookup h id = some xs /\ old = encode xs := by
  induction h generalizing id out with
  | nil => rw [edit_rule] at ok; simp [heap, vector] at ok
  | cons a h ih =>
    rw [edit_rule] at ok
    cases id with
    | zero => simp [natCode] at ok
    | succ i =>
      simp only [heap, vector, natCode, Data.fork.injEq, and_assoc] at ok
      cases ok with
      | inl found =>
        let .intro _ (.intro eq (.intro _ (.intro _ (.intro z _)))) := found
        cases i with
        | zero =>
          cases a with
          | none => cases eq
          | some xs => exact .intro xs (.intro rfl (Data.fork.inj eq).2.symm)
        | succ i => cases z
      | inr rest =>
        let .intro _ (.intro _ (.intro _ (.intro _ (.intro rfl (.intro rfl
          (.intro _ (.intro rfl (.intro _ sub)))))))) := rest
        have hit := ih i _ sub
        cases i with
        | zero => simp [lookup] at hit
        | succ i => exact hit

theorem edit_exact (h : Heap) (id : Nat) (old : Data) (v : Option Bytes) (out : Data) :
    Holds theory editSlot (editArgs (heap h) (natCode id) old (entry v) out) <->
      exists xs, lookup h id = some xs /\ old = encode xs /\
        out = heap (h.set (id - 1) v) := by
  induction h generalizing id out with
  | nil => rw [edit_rule]; cases id <;> simp [heap, vector, lookup]
  | cons a h ih =>
    rw [edit_rule]
    unfold heap at *
    cases id with
    | zero => simp [lookup, natCode]
    | succ i =>
      cases i with
      | zero =>
        specialize ih 0
        simp [natCode, lookup] at ih
        simp [vector, natCode, ih, and_assoc]
        cases a <;> simp [entry, lookup, eq_comm]
      | succ i =>
        specialize ih (i + 1)
        simp only [natCode] at ih
        simp [vector, natCode, ih, and_assoc, lookup] at *
        constructor
        case mp =>
          intro found
          let .intro _ (.intro eq (.intro xs (.intro live (.intro same rfl)))) := found
          exact .intro xs (.intro live (.intro same eq))
        case mpr =>
          intro found
          let .intro xs (.intro live (.intro same eq)) := found
          exact .intro _ (.intro eq (.intro xs (.intro live (.intro same rfl))))

private theorem fetch_rule (xs off n out : Data) :
    Holds theory fetchSlot (args xs off n out) <->
      (off = .leaf /\ n = .leaf /\ out = .leaf) \/
      (exists b tail k rest, xs = .fork (.fork .leaf b) tail /\ off = .leaf /\
        n = .fork .leaf k /\ out = .fork b rest /\
        Holds theory fetchSlot (args tail .leaf k rest)) \/
      exists x tail i, xs = .fork x tail /\ off = .fork .leaf i /\
        Holds theory fetchSlot (args tail i n out) := by
  change Run theory (single _) fetchBody <-> _
  expand_table

private theorem skip_read (x : Option UInt8) (xs : Bytes) (i n : Nat) :
    readBytes (x :: xs) (i + 1) n = readBytes xs i n := by
  simp [readBytes, Nat.succ_add]

private theorem take_read (x : Option UInt8) (xs : Bytes) (n : Nat) :
    readBytes (x :: xs) 0 (n + 1) =
    x.bind (fun b => (readBytes xs 0 n).map (b :: .)) := by
  cases x <;> simp [readBytes, unpack] <;> split <;> rfl

theorem fetch_exact (xs : Bytes) (off n : Nat) (out : Data) :
    Holds theory fetchSlot (args (encode xs) (natCode off) (natCode n) out) <->
      exists bs, readBytes xs off n = some bs /\ out = payload bs := by
  induction xs generalizing off n out with
  | nil =>
    rw [fetch_rule]
    cases off <;> cases n <;> simp [natCode, readBytes, unpack, encode, vector, payload]
  | cons x xs ih =>
    rw [fetch_rule]
    unfold encode at *
    cases off with
    | succ i =>
      specialize ih i n out
      simp [natCode, vector, and_assoc, skip_read, ih]
    | zero =>
      cases n with
      | zero => simp [natCode, readBytes, unpack, payload, vector]
      | succ n =>
        specialize ih 0 n
        simp only [natCode] at ih
        rw [take_read]
        cases x <;> simp [natCode, vector, byteCode, and_assoc, ih]
        cases readBytes xs 0 n <;> simp [payload, vector]

end Allocator

end Gnosis.Libraries.Memory
