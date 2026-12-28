import Libraries.Api.Services
import Libraries.Api.Inversion

namespace Gnosis.Libraries.Services
open Api Object

/-- A query observes the entire transition, not just the return value. -/
def triple (s e t : Data) := Data.fork s (.fork e t)

private theorem take_rule (xs n out : Data) :
    Holds program takeSlot (triple xs n out) <->
      (n = .leaf /\ out = .leaf) \/
      exists x rest k tail, xs = .fork x rest /\ n = .fork .leaf k /\
        out = .fork x tail /\ Holds program takeSlot (triple rest k tail) := by
  change Run program (single _) takeBody <-> _
  simp [takeBody, exists3, exists7, v7, Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke, Expr.get,
    fork, pair, cons, nil, leaf, pack3, v0, v1, v2, v3, v4, v5, v6, Api.bind, single,
    triple, Data.fork.injEq, and_assoc]

private theorem append_rule (xs ys out : Data) :
    Holds program appendSlot (triple xs ys out) <->
      (xs = .leaf /\ out = ys) \/
      exists x rest tail, xs = .fork x rest /\
        out = .fork x tail /\ Holds program appendSlot (triple rest ys tail) := by
  change Run program (single _) appendBody <-> _
  simp [appendBody, exists3, exists6, Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke, Expr.get,
    fork, pair, cons, nil, leaf, pack3, v0, v1, v2, v3, v4, v5, v6, Api.bind, single,
    triple, Data.fork.injEq, and_assoc]

def vector {X : Type} (encode : X -> Data) : List X -> Data
  | [] => .leaf
  | a :: t => .fork (encode a) (vector encode t)

theorem take_iff {X : Type} (encode : X -> Data) (xs : List X) (n : Nat) (out : Data) :
    Holds program takeSlot (triple (vector encode xs) (natCode n) out) <->
      n <= xs.length /\ out = vector encode (xs.take n) := by
  induction xs generalizing n out with
  | nil => rw [take_rule]; cases n <;> simp [vector, natCode]
  | cons x xs ih =>
    rw [take_rule]
    cases n with
    | zero => simp [natCode, vector]
    | succ k => simp [natCode, vector, ih, and_assoc]; exact and_comm

theorem append_iff {X : Type} (encode : X -> Data) (xs ys : List X) (out : Data) :
    Holds program appendSlot (triple (vector encode xs) (vector encode ys) out) <->
      out = vector encode (xs ++ ys) := by
  induction xs generalizing out with
  | nil => rw [append_rule]; simp [vector]
  | cons x xs ih =>
    rw [append_rule]
    simp [vector, ih, and_assoc]

def state (heap used next rng out : Data) : Data :=
  .fork heap (.fork used (.fork next (.fork rng out)))

end Gnosis.Libraries.Services
