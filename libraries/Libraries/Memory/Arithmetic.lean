import Libraries.Memory.Clauses

namespace Gnosis.Libraries.Memory

namespace Allocator

open Api Object
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 pack3 pack4 triple vector)

local macro "expand_helper" : tactic =>
  `(tactic| simp [plusBody, timesBody, sizeBody, issueBody, editBody, fetchBody,
    hide, Run.test, Run.choice, Run.pair, Run.invoke, Run.existsValue,
    Expr.get, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, succ, single, Api.bind,
    pack3, pack4, Services.pair, Services.fork, Services.triple, args, and_assoc])

def sizeArgs (limit xs n pad out : Data) := args limit xs n (.fork pad out)

private theorem plus_rule (a b out : Data) :
    Holds theory plusSlot (triple a b out) <->
      (a = .leaf /\ out = b) \/
      exists i j, a = .fork .leaf i /\ out = .fork .leaf j /\
        Holds theory plusSlot (triple i b j) := by
  change Run theory (single _) plusBody <-> _
  expand_helper

theorem plus_exact (a b : Nat) (out : Data) :
    Holds theory plusSlot (triple (natCode a) (natCode b) out) <->
      out = natCode (a + b) := by
  induction a generalizing out with
  | zero => rw [plus_rule]; simp [natCode]
  | succ i ih => rw [plus_rule]; simp [natCode, ih, Nat.succ_add]

private theorem times_rule (a b out : Data) :
    Holds theory timesSlot (triple a b out) <->
      (a = .leaf /\ out = .leaf) \/
      exists i j, a = .fork .leaf i /\ Holds theory timesSlot (triple i b j) /\
        Holds theory plusSlot (triple j b out) := by
  change Run theory (single _) timesBody <-> _
  expand_helper

theorem times_exact (a b : Nat) (out : Data) :
    Holds theory timesSlot (triple (natCode a) (natCode b) out) <->
      out = natCode (a * b) := by
  induction a generalizing out with
  | zero => rw [times_rule]; simp [natCode]
  | succ i ih => rw [times_rule]; simp [natCode, ih, plus_exact, Nat.succ_mul]

private theorem size_rule (limit xs n pad out : Data) :
    Holds theory sizeSlot (sizeArgs limit xs n pad out) <->
      (n = .leaf /\ out = .leaf) \/
      (exists m a tail k rest, limit = .fork .leaf m /\ xs = .fork a tail /\
        n = .fork .leaf k /\ out = .fork a rest /\
        Holds theory sizeSlot (sizeArgs m tail k pad rest)) \/
      (exists m k rest, limit = .fork .leaf m /\ xs = .leaf /\ n = .fork .leaf k /\
        out = .fork pad rest /\ Holds theory sizeSlot (sizeArgs m .leaf k pad rest)) := by
  change Run theory (single _) sizeBody <-> _
  unfold sizeArgs
  expand_helper

theorem size_exact (limit : Nat) (xs : Bytes) (n : Nat) (pad : Option UInt8) (out : Data) :
    Holds theory sizeSlot
      (sizeArgs (natCode limit) (encode xs) (natCode n) (byteCode pad) out) <->
    n <= limit /\ out = encode (xs.take n ++ List.replicate (n - xs.length) pad) := by
  induction n generalizing limit xs out with
  | zero => rw [size_rule]; simp [natCode, encode, vector]
  | succ n ih =>
    rw [size_rule]
    cases limit with
    | zero => simp [natCode]
    | succ m =>
      cases xs with
      | nil =>
        specialize ih m []
        simp [encode, vector, List.replicate_succ] at ih
        simp [natCode, encode, vector, ih, List.replicate_succ]
        exact and_comm
      | cons x xs =>
        specialize ih m xs
        unfold encode at ih
        simp [natCode, encode, vector, ih, and_assoc]
        exact and_comm

end Allocator

end Gnosis.Libraries.Memory
