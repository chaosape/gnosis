import Libraries.Api.Adequacy
import Libraries.Api.ServiceLaws

/-! Modular addition as a positive SL definition on equal-length,
least-significant-bit-first words. Subtraction runs the same relation
with the result in the first input position. -/
namespace Gnosis.Libraries.Word

open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3)

def bit : Bool -> Data
  | false => .leaf
  | true => .fork .leaf .leaf

def low (x : Nat) : Bool := decide (x % 2 = 1)

def bits : Nat -> Nat -> Data
  | 0, _ => .leaf
  | n+1, x => .fork (bit (low x)) (bits n (x / 2))

def packet (x y : Data) (c : Bool) (z : Data) : Data :=
  .fork x (.fork y (.fork (bit c) z))

def sum (a b c : Bool) : Bool := low (a.toNat + b.toNat + c.toNat)
def carry (a b c : Bool) : Bool := decide (2 <= a.toNat + b.toNat + c.toNat)

abbrev slots : Slots := [[U]]
def addSlot : Slot slots [U] := .here

/- Each of the eight rows tests three bits and fixes the output bit
and the carry for one recursive call on the three tails. -/
def row (a b c : Bool) : Body slots [U] :=
  .someValue (.someValue (.someValue
    (.both
      (.equal v3 (.fork (.fork (.lit (bit a)) v2)
        (.fork (.fork (.lit (bit b)) v1)
          (.fork (.lit (bit c)) (.fork (.lit (bit (sum a b c))) v0)))))
      (.call addSlot (.fork v2 (.fork v1 (.fork (.lit (bit (carry a b c))) v0)))))))

def equation : Body slots [U] :=
  .either (.equal v0 (.lit (packet .leaf .leaf false .leaf))) <|
  .either (.equal v0 (.lit (packet .leaf .leaf true .leaf))) <|
  .either (row false false false) <| .either (row false false true) <|
  .either (row false true false) <| .either (row false true true) <|
  .either (row true false false) <| .either (row true false true) <|
  .either (row true true false) (row true true true)

def theory : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => equation
    | _, .there j => nomatch j

private theorem bit_eq (x y : Bool) : bit x = bit y <-> x = y := by
  cases x <;> cases y <;> simp [bit]

private theorem digit (x y z : Data) (a b c d i j k : Bool) :
    Run theory (single (packet (.fork (bit a) x) (.fork (bit b) y) c (.fork (bit d) z)))
      (row i j k) <->
      a = i /\ b = j /\ c = k /\ d = sum i j k /\
        Holds theory addSlot (packet x y (carry i j k) z) := by
  simp [row, Run.existsValue, Run.pair, Run.test, Run.invoke, Expr.get,
    Expr.getLit, Api.bind, v0, v1, v2, v3, single, packet, bit_eq, and_assoc, Holds]
  <;> grind

private theorem next (x y z : Data) (a b c d : Bool) :
    Holds theory addSlot (packet (.fork (bit a) x) (.fork (bit b) y) c (.fork (bit d) z)) <->
      d = sum a b c /\ Holds theory addSlot (packet x y (carry a b c) z) := by
  change Run _ (single _) equation <-> _
  simp only [equation, Run.choice, digit]
  simp only [Run.test, Expr.get, Expr.getLit, v0, single, Api.bind]
  cases a <;> cases b <;> cases c <;> simp [packet]

private theorem low_eq (a b : Nat) : low a = low b <-> a % 2 = b % 2 := by
  simp [low]
  omega

private theorem low_nat (a : Nat) : (low a).toNat = a % 2 := by
  unfold low
  by_cases odd : a % 2 = 1 <;> simp [odd] <;> omega

private theorem head_sum (x y : Nat) (c : Bool) :
    sum (low x) (low y) c = low (x + y + c.toNat) := by
  rw [sum, low_nat, low_nat, low_eq]
  omega

private theorem tail_sum (x y : Nat) (c : Bool) :
    x / 2 + y / 2 + (carry (low x) (low y) c).toNat = (x + y + c.toNat) / 2 := by
  rw [carry, low_nat, low_nat]
  by_cases h : 2 <= x % 2 + y % 2 + c.toNat <;> simp [h] <;> cases c <;> simp_all <;> omega

private theorem pieces (n x z : Nat) :
    z % (2 * n) = x % (2 * n) <->
      z % 2 = x % 2 /\ z / 2 % n = x / 2 % n := by
  constructor
  . intro same
    rw [<- Nat.mod_mul_right_div_self z 2 n, <- Nat.mod_mul_right_div_self x 2 n,
      <- Nat.mod_mul_right_mod z 2 n, <- Nat.mod_mul_right_mod x 2 n, same]
    exact .intro rfl rfl
  . intro h
    rw [Nat.mod_mul, Nat.mod_mul (x := x), h.1, h.2]

theorem exact (n x y z : Nat) (c : Bool) :
    Provable theory addSlot (packet (bits n x) (bits n y) c (bits n z)) <->
      z % 2^n = (x + y + c.toNat) % 2^n := by
  rw [adequate]
  induction n generalizing x y z c with
  | zero =>
    change Run _ (single (packet .leaf .leaf c .leaf)) equation <-> _
    cases c <;> simp [equation, Run.choice, Run.test, v0, Expr.get, Expr.getLit, single, Api.bind] <;> omega
  | succ n ih =>
    rw [bits, bits, bits, next, ih, head_sum, low_eq, tail_sum, Nat.pow_succ, Nat.mul_comm _ 2,
      pieces]

end Gnosis.Libraries.Word
