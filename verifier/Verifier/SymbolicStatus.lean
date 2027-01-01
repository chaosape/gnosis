import Verifier.StreamControl

/-! Abstract a finite collection of independently fallible operations
by whether any failed. Keep the individual replies in the execution.
The test is valid only when every reply is covered and the accumulated
status is within the signed range. -/
namespace Gnosis.Verifier.Stream.Symbolic

abbrev Replies := Nat -> Bool

def failed (n : Nat) (f : Replies) := (List.range n).any f

def restrict (n : Nat) (bad : Bool) (f : Replies) : Replies :=
  if failed n f = bad then f else fun _ => bad

theorem restrict_actual (n : Nat) (f : Replies) : restrict n (failed n f) f = f := ite_eq_left rfl

theorem restrict_failed (n : Nat) (pos : 0 < n) (bad : Bool) (f : Replies) :
    failed n (restrict n bad f) = bad := by
  unfold restrict
  split
  . assumption
  cases bad
  . simp [failed]
  exact List.any_eq_true.mpr (.intro 0 (.intro (List.mem_range.mpr pos) rfl))

inductive Charge where
  | zero
  | bit (i : Nat)
  | add (a b : Charge)
  | set (a : Charge) (i : Nat)
  deriving DecidableEq, Repr

namespace Charge

def indices : Charge -> List Nat
  | .zero => []
  | .bit i => [i]
  | .add a b => b.indices ++ a.indices
  | .set a i => i :: a.indices

def count (f : Replies) : Charge -> Nat
  | .zero => 0
  | .bit i => (f i).toNat
  | .add a b => a.count f + b.count f
  | .set a i => if f i then 1 else a.count f

def value (f : Replies) (a : Charge) := -Int32.ofNat (a.count f)

theorem sum (f : Replies) (a b : Charge) :
    (add a b).value f = a.value f + b.value f := by
  simp only [value,count,Int32.ofNat_add,Int32.neg_add,Int32.sub_eq_add_neg]

theorem bit_eq (f : Replies) (i : Nat) :
    (bit i).value f = if f i then -1 else 0 := by
  simp only [value,count]
  cases f i <;> rfl

theorem set_eq (f : Replies) (a : Charge) (i : Nat) :
    (set a i).value f = if f i then -1 else a.value f := by
  simp only [value,count]
  cases f i <;> rfl

theorem bound (f : Replies) (a : Charge) : a.count f <= a.indices.length := by
  induction a with
  | zero => exact Nat.le_refl _
  | bit i => simp only [indices,count,List.length_cons,List.length_nil]; cases f i <;> decide
  | add a b ih jh => simp only [indices,count,List.length_append]; omega
  | set a i ih => simp only [indices,count,List.length_cons]; split <;> omega

theorem positive (f : Replies) (a : Charge) :
    0 < a.count f <-> a.indices.any f = true := by
  induction a with
  | zero => simp [indices,count]
  | bit i => simp only [indices,count,List.any_cons,List.any_nil]; cases f i <;> decide
  | add a b ih jh =>
    simp only [indices,count,List.any_append,Bool.or_eq_true, <- ih, <- jh]
    omega
  | set a i ih =>
    simp only [indices,count,List.any_cons,Bool.or_eq_true, <- ih]
    split <;> simp_all

theorem test {n : Nat} (bad : Bool) (f : Replies) (a : Charge)
    (ok : a.indices = List.range n /\ 0 < n /\ n < 2^31) :
    decide ((a.value (restrict n bad f)) < 0) = bad := by
  let g := restrict n bad f
  have max := bound g a
  rw [ok.1,List.length_range] at max
  have hit := positive g a
  rw [ok.1, show (List.range n).any g = bad from restrict_failed n ok.2.1 bad f] at hit
  have small := ok.2.2
  have neg : (a.value g).toInt = -(a.count g : Int) := by
    rw [value, Int32.toInt_neg, Int32.toInt_ofNat_of_lt (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  change decide (a.value g < 0) = bad
  have eq : a.value g < 0 <-> bad = true := by
    rw [Int32.lt_iff_toInt_lt, neg, Int32.toInt_zero, <- hit]
    omega
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans eq)

end Charge
end Gnosis.Verifier.Stream.Symbolic
