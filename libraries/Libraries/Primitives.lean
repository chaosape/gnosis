import Libraries.Api.Adequacy
import Libraries.Api.ServiceLaws

/-! SL clauses for consuming one labeled reply and inspecting the sign
of a signed magnitude. No fallback rule skips unmatched requests. -/
namespace Gnosis.Libraries.Primitives

open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3)

abbrev slots : Slots := [[U], [U]]
def takeSlot : Slot slots [U] := .here
def signSlot : Slot slots [U] := .there .here

/- take((request, reply) :: rest, request, reply, rest) -/
def takeBody : Body slots [U] :=
  .someValue (.someValue (.someValue
    (.equal v3 (.fork (.fork (.fork v2 v1) v0) (.fork v2 (.fork v1 v0))))))

def minus : Data := .fork .leaf .leaf
def zero : Data := .leaf
def plus : Data := .fork .leaf (.fork .leaf .leaf)

def signBody : Body slots [U] :=
  .either (.equal v0 (.fork (.fork .leaf .leaf) (.lit zero)))
    (.someValue (.either
      (.equal v1 (.fork (.fork .leaf (.fork .leaf v0)) (.lit plus)))
      (.equal v1 (.fork (.fork (.fork .leaf .leaf) (.fork .leaf v0)) (.lit minus)))))

def theory : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => takeBody
    | _, .there .here => signBody
    | _, .there (.there j) => nomatch j

theorem take_exact (before req reply rest : Data) :
    Provable theory takeSlot (.fork before (.fork req (.fork reply rest))) <->
      before = .fork (.fork req reply) rest := by
  rw [adequate]
  change Run _ (single _) takeBody <-> _
  simp [takeBody, Run.test, Run.existsValue, Expr.get, v0, v1, v2, v3, Api.bind, single]
  constructor
  . intro h
    let .intro a (.intro b (.intro c (.intro e (.intro r (.intro y z))))) := h
    rw [e, r, y, z]
  . intro h
    exact .intro req (.intro reply (.intro rest (.intro h (.intro rfl (.intro rfl rfl)))))

def signed (x : Int) : Data :=
  .fork (if x < 0 then .fork .leaf .leaf else .leaf) (natCode x.natAbs)

def sign (x : Int) : Data := if x < 0 then minus else if x = 0 then zero else plus

theorem sign_exact (x : Int) (result : Data) :
    Provable theory signSlot (.fork (signed x) result) <-> result = sign x := by
  rw [adequate]
  change Run _ (single _) signBody <-> _
  have split : forall d, Run theory (single (Data.fork d result)) signBody <->
      (d = .fork .leaf .leaf /\ result = zero) \/
      (exists y, (d = .fork .leaf (.fork .leaf y) /\ result = plus) \/
        (d = .fork (.fork .leaf .leaf) (.fork .leaf y) /\ result = minus)) := by
    intro d
    simp [signBody, Run.test, Run.existsValue, Run.choice, Expr.get, Expr.getLit,
      v0, v1, Api.bind, single]
  rw [split]
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [signed, sign, natCode]
    | succ k =>
      have pos : 0 < Int.ofNat (k+1) := by change (0 : Int) < ((k+1 : Nat) : Int); omega
      have neg : Not (Int.ofNat (k+1) < 0) := by omega
      have nz : Not (Int.ofNat (k+1) = 0) := by omega
      simp only [signed, sign, ite_eq_right neg, ite_eq_right nz,
        show (Int.ofNat (k+1)).natAbs = k+1 from rfl]
      simp [natCode]
  | negSucc n =>
    have neg : Int.negSucc n < 0 := by omega
    rw [signed, sign, ite_eq_left neg, ite_eq_left neg]
    simp [natCode]

end Gnosis.Libraries.Primitives
