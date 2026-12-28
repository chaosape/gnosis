import Logic.Reasoning.Specification.Propositional.Internal.Laws

/-! Open context and height expressions. The only SL proof steps here
are tensor right, exchange and contraction, each charging one level.
The remaining clauses handle data, slack and expression evaluation. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]

def pushF (a d : X) := pair (pair a tip) d
def cat (g d : X) := pair tip (pair g d)
def peak (i j : X) := pair (num 1) (pair i j)
def cost (d n : X) := pair (num 2) (pair d n)

def loadG (g h : X) := pair (num 15) (pair g h)
def valueN (n i : X) := pair (num 16) (pair n i)
def equiv (g d : X) := pair (num 17) (pair g d)
def budget (m n g a : X) := pair (num 18) (pair m (pair n (pair g a)))

def loadNilClause : Program :=
  .head (loadG tip tip)

def loadConsClause : Program :=
  let g : Pattern 3 := .var 2
  let h : Pattern 3 := .var 1
  let a : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (loadG g h) (
      .head (loadG (pushF a g) (pair a h))))))

def loadAppClause : Program :=
  let g : Pattern 5 := .var 4
  let h : Pattern 5 := .var 3
  let d : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let l : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (loadG g h) (
      .need (loadG d k) (
      .need (append h k l) (
      .head (loadG (cat g d) l)))))))))

def valZeroClause : Program :=
  .head (valueN tip tip)

def valNextClause : Program :=
  let n : Pattern 2 := .var 1
  let i : Pattern 2 := .var 0
  .bind (.bind (.need (valueN n i) (
      .head (valueN (next n) (next i)))))

def valPeakClause : Program :=
  let n : Pattern 5 := .var 4
  let i : Pattern 5 := .var 3
  let l : Pattern 5 := .var 2
  let j : Pattern 5 := .var 1
  let k : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (valueN n i) (
      .need (valueN l j) (
      .need (maximum i j k) (
      .head (valueN (peak n l) k)))))))))

def valExitClause : Program :=
  let n : Pattern 2 := .var 1
  let i : Pattern 2 := .var 0
  .bind (.bind (.need (valueN (next n) i) (
      .head (valueN (cost tip n) i))))

def valMoreClause : Program :=
  let d : Pattern 4 := .var 3
  let n : Pattern 4 := .var 2
  let i : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (valueN (cost d (next (next n))) i) (
      .head (valueN (cost (pushF a d) n) i))))))

def reorderClause : Program :=
  let g : Pattern 5 := .var 4
  let h : Pattern 5 := .var 3
  let d : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let w : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (loadG g h) (
      .need (loadG d k) (
      .need (perm h k w) (
      .head (equiv g d)))))))))

def reflClause : Program :=
  let g : Pattern 1 := .var 0
  .bind (.head (equiv g g))

def symmClause : Program :=
  let g : Pattern 2 := .var 1
  let d : Pattern 2 := .var 0
  .bind (.bind (.need (equiv g d) (
      .head (equiv d g))))

def transClause : Program :=
  let g : Pattern 3 := .var 2
  let d : Pattern 3 := .var 1
  let k : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (equiv g d) (
      .need (equiv d k) (
      .head (equiv g k))))))

def liftClause : Program :=
  let g : Pattern 4 := .var 3
  let d : Pattern 4 := .var 2
  let h : Pattern 4 := .var 1
  let k : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (equiv g d) (
      .need (equiv h k) (
      .head (equiv (cat g h) (cat d k))))))))

def assocClause : Program :=
  let g : Pattern 3 := .var 2
  let d : Pattern 3 := .var 1
  let h : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (equiv (cat (cat g d) h) (cat g (cat d h))))))

def swapClause : Program :=
  let g : Pattern 2 := .var 1
  let d : Pattern 2 := .var 0
  .bind (.bind (.head (equiv (cat g d) (cat d g))))

def unitClause : Program :=
  let g : Pattern 1 := .var 0
  .bind (.head (equiv (cat tip g) g))

def consClause : Program :=
  let a : Pattern 3 := .var 2
  let d : Pattern 3 := .var 1
  let g : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (equiv (cat (pushF a d) g) (pushF a (cat d g))))))

def keepClause : Program :=
  let g : Pattern 3 := .var 2
  let d : Pattern 3 := .var 1
  let a : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (equiv g d) (
      .head (equiv (pushF a g) (pushF a d))))))

def startClause : Program :=
  let g : Pattern 6 := .var 5
  let h : Pattern 6 := .var 4
  let n : Pattern 6 := .var 3
  let i : Pattern 6 := .var 2
  let m : Pattern 6 := .var 1
  let a : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (loadG g h) (
      .need (valueN n i) (
      .need (bound m i h a) (
      .head (budget m n g a))))))))))

def extendByOneClause : Program :=
  let m : Pattern 4 := .var 3
  let n : Pattern 4 := .var 2
  let g : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (budget m n g a) (
      .head (budget m (next n) g a))))))

def exchangeStepClause : Program :=
  let m : Pattern 5 := .var 4
  let n : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let a : Pattern 5 := .var 1
  let d : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (budget m n g a) (
      .need (equiv g d) (
      .head (budget m (next n) d a))))))))

def contractStepClause : Program :=
  let m : Pattern 5 := .var 4
  let n : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let g : Pattern 5 := .var 1
  let a : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (budget m n (pushF (box b) (pushF (box b) g)) a) (
      .head (budget m (next n) (pushF (box b) g) a)))))))

def tensorStepClause : Program :=
  let m : Pattern 7 := .var 6
  let i : Pattern 7 := .var 5
  let g : Pattern 7 := .var 4
  let a : Pattern 7 := .var 3
  let j : Pattern 7 := .var 2
  let d : Pattern 7 := .var 1
  let b : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (budget m i g a) (
      .need (budget m j d b) (
      .head (budget m (next (peak i j)) (cat g d) (times a b)))))))))))

def exitCostClause : Program :=
  let m : Pattern 4 := .var 3
  let n : Pattern 4 := .var 2
  let g : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (budget m (next n) g a) (
      .head (budget m (cost tip n) g a))))))

def moreCostClause : Program :=
  let m : Pattern 6 := .var 5
  let d : Pattern 6 := .var 4
  let n : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let a : Pattern 6 := .var 1
  let b : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (budget m (cost d (next (next n))) g a) (
      .head (budget m (cost (pushF b d) n) g a))))))))

def steps : Program :=
    .alt (.alt loadNilClause (
    .alt loadConsClause (
    .alt loadAppClause (
    .alt valZeroClause (
    .alt valNextClause (
    .alt valPeakClause (
    .alt valExitClause (
    valMoreClause)))))))) (
    .alt (.alt reorderClause (
    .alt reflClause (
    .alt symmClause (
    .alt transClause (
    .alt liftClause (
    .alt assocClause (
    .alt swapClause (
    .alt unitClause (
    .alt consClause (
    keepClause)))))))))) (
    (.alt startClause (
    .alt extendByOneClause (
    .alt exchangeStepClause (
    .alt contractStepClause (
    .alt tensorStepClause (
    .alt exitCostClause (
    moreCostClause)))))))))

def extended : Program := .alt program steps

end Logic.Reasoning.Specification.Propositional.Internal
