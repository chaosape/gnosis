import Logic.Reasoning.Higher.Horn
import Logic.Reasoning.Specification.Propositional.Data

/-! The first-order data of propositional SL represented by R lambda
terms. A nullary tag and a pair are enough for arbitrary finite trees.
Tags are local to a sort. Data constructors never consume nominal names. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]

def num : Nat -> X
  | 0 => tip
  | n+1 => pair tip (num n)

def next (n : X) := pair tip n

def atLabel (n : X) := pair (num 0) n
def unitF : X := pair (num 1) tip
def times (a b : X) := pair (num 2) (pair a b)
def arrow (a b : X) := pair (num 3) (pair a b)
def amp (a b : X) := pair (num 4) (pair a b)
def sumF (a b : X) := pair (num 5) (pair a b)
def anyF : X := pair (num 6) tip
def voidF : X := pair (num 7) tip
def box (a : X) := pair (num 8) a

def formula : FormulaCode -> X
  | .atom n => atLabel (num n)
  | .one => unitF
  | .tensor a b => times (formula a) (formula b)
  | .lolli a b => arrow (formula a) (formula b)
  | .conj a b => amp (formula a) (formula b)
  | .plus a b => sumF (formula a) (formula b)
  | .top => anyF
  | .zero => voidF
  | .bang a => box (formula a)

def context : ContextCode -> X
  | [] => tip
  | a :: g => pair (formula a) (context g)

def mode : ModeCode -> X
  | .free => tip
  | .full => next tip

def count : Bits -> Nat
  | .tip => 0
  | .pair _ n => count n + 1

def readMode : Bits -> ModeCode
  | .tip => .free
  | .pair _ _ => .full

def readFormula : Bits -> FormulaCode
  | .tip => .zero
  | .pair k v =>
    match count k, v with
    | 0, n => .atom (count n)
    | 1, _ => .one
    | 2, .pair a b => .tensor (readFormula a) (readFormula b)
    | 3, .pair a b => .lolli (readFormula a) (readFormula b)
    | 4, .pair a b => .conj (readFormula a) (readFormula b)
    | 5, .pair a b => .plus (readFormula a) (readFormula b)
    | 6, _ => .top
    | 8, a => .bang (readFormula a)
    | _, _ => .zero

def readContext : Bits -> ContextCode
  | .tip => []
  | .pair a g => readFormula a :: readContext g

theorem read_mode (m : ModeCode) : readMode (mode m) = m := by cases m <;> rfl

theorem count_num (n : Nat) : count (num n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem read_formula (a : FormulaCode) : readFormula (formula a) = a := by
  induction a with
  | atom n => exact congrArg FormulaCode.atom (count_num n)
  | one | top | zero => rfl
  | bang _ h => exact congrArg FormulaCode.bang h
  | tensor a b h k =>
    exact congr (congrArg FormulaCode.tensor h) k
  | lolli a b h k =>
    exact congr (congrArg FormulaCode.lolli h) k
  | conj a b h k =>
    exact congr (congrArg FormulaCode.conj h) k
  | plus a b h k =>
    exact congr (congrArg FormulaCode.plus h) k

theorem read_context (g : ContextCode) : readContext (context g) = g := by
  induction g with
  | nil => rfl
  | cons a g ih => exact congr (congrArg List.cons (read_formula a)) ih

-- Explicit node annotations. A permutation is a child of the exchange
-- annotation only. It never contributes to branch height.
def node (tag : Nat) (m g a payload : X) :=
  pair (num tag) (pair m (pair g (pair a payload)))

end Logic.Reasoning.Specification.Propositional.Internal
