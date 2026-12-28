import Logic.Reasoning.Specification.Propositional.Internal.Code

/-! All propositional rule checks are finite positive definitions.
The same data declarations instantiate at patterns, codes and binary
trees. Each child check matches the exact mode, list, formula and height.
The tag of an exchange retains its permutation tree separately. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]

def natural (i : X) := pair (num 0) i
def isMode (m : X) := pair (num 1) m
def isF (a : X) := pair (num 2) a
def isCtx (g : X) := pair (num 3) g
def append (g d k : X) := pair (num 4) (pair g (pair d k))
def perm (g d w : X) := pair (num 5) (pair g (pair d w))
def outer (a : X) := pair (num 6) a
def reuse (d : X) := pair (num 7) d
def maximum (i j k : X) := pair (num 8) (pair i (pair j k))
def leq (i j : X) := pair (num 9) (pair i j)
def valid (m g a t n : X) := pair (num 10) (pair m (pair g (pair a (pair t n))))
def bound (m n g a : X) := pair (num 11) (pair m (pair n (pair g a)))
def derivable (m g a : X) := pair (num 12) (pair m (pair g a))
def withinR (m n g d a : X) := pair (num 13) (pair m (pair n (pair g (pair d a))))
def derivableR (m g d a : X) := pair (num 14) (pair m (pair g (pair d a)))

def n0Clause : Program :=
  .head (natural tip)

def nsClause : Program :=
  let i : Pattern 1 := .var 0
  .bind (.need (natural i) (
      .head (natural (next i))))

def freeModeClause : Program :=
  .head (isMode tip)

def fullModeClause : Program :=
  .head (isMode (next tip))

def fAtomClause : Program :=
  let i : Pattern 1 := .var 0
  .bind (.need (natural i) (
      .head (isF (atLabel i))))

def fOneClause : Program :=
  .head (isF unitF)

def fTensorClause : Program :=
  let a : Pattern 2 := .var 1
  let b : Pattern 2 := .var 0
  .bind (.bind (.need (isF a) (
      .need (isF b) (
      .head (isF (times a b))))))

def fArrowClause : Program :=
  let a : Pattern 2 := .var 1
  let b : Pattern 2 := .var 0
  .bind (.bind (.need (isF a) (
      .need (isF b) (
      .head (isF (arrow a b))))))

def fAmpClause : Program :=
  let a : Pattern 2 := .var 1
  let b : Pattern 2 := .var 0
  .bind (.bind (.need (isF a) (
      .need (isF b) (
      .head (isF (amp a b))))))

def fSumClause : Program :=
  let a : Pattern 2 := .var 1
  let b : Pattern 2 := .var 0
  .bind (.bind (.need (isF a) (
      .need (isF b) (
      .head (isF (sumF a b))))))

def fTopClause : Program :=
  .head (isF anyF)

def fZeroClause : Program :=
  .head (isF voidF)

def fBangClause : Program :=
  let a : Pattern 1 := .var 0
  .bind (.need (isF a) (
      .head (isF (box a))))

def nilCtxClause : Program :=
  .head (isCtx tip)

def consCtxClause : Program :=
  let a : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.need (isF a) (
      .need (isCtx g) (
      .head (isCtx (pair a g))))))

def appNilClause : Program :=
  let g : Pattern 1 := .var 0
  .bind (.need (isCtx g) (
      .head (append tip g g)))

def appConsClause : Program :=
  let a : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let d : Pattern 4 := .var 1
  let k : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (isF a) (
      .need (append g d k) (
      .head (append (pair a g) d (pair a k))))))))

def emptyPermClause : Program :=
  .head (perm tip tip tip)

def keepPermClause : Program :=
  let a : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let d : Pattern 4 := .var 1
  let w : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (isF a) (
      .need (perm g d w) (
      .head (perm (pair a g) (pair a d) (pair (num 1) (pair a w)))))))))

def swapPermClause : Program :=
  let a : Pattern 3 := .var 2
  let b : Pattern 3 := .var 1
  let g : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (isF a) (
      .need (isF b) (
      .need (isCtx g) (
      .head (perm (pair b (pair a g)) (pair a (pair b g)) (pair (num 2) (pair a (pair b g))))))))))

def transPermClause : Program :=
  let g : Pattern 5 := .var 4
  let d : Pattern 5 := .var 3
  let w : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let v : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (perm g d w) (
      .need (perm d k v) (
      .head (perm g k (pair (num 3) (pair d (pair w v)))))))))))

def outerBangClause : Program :=
  let a : Pattern 1 := .var 0
  .bind (.need (isF a) (
      .head (outer (box a))))

def reuseNilClause : Program :=
  .head (reuse tip)

def reuseConsClause : Program :=
  let a : Pattern 2 := .var 1
  let d : Pattern 2 := .var 0
  .bind (.bind (.need (outer a) (
      .need (reuse d) (
      .head (reuse (pair a d))))))

def maxZeroClause : Program :=
  let j : Pattern 1 := .var 0
  .bind (.need (natural j) (
      .head (maximum tip j j)))

def maxRightClause : Program :=
  let i : Pattern 1 := .var 0
  .bind (.need (natural i) (
      .head (maximum i tip i)))

def maxBothClause : Program :=
  let i : Pattern 3 := .var 2
  let j : Pattern 3 := .var 1
  let k : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (maximum i j k) (
      .head (maximum (next i) (next j) (next k))))))

def leZeroClause : Program :=
  let j : Pattern 1 := .var 0
  .bind (.need (natural j) (
      .head (leq tip j)))

def leBothClause : Program :=
  let i : Pattern 2 := .var 1
  let j : Pattern 2 := .var 0
  .bind (.bind (.need (leq i j) (
      .head (leq (next i) (next j)))))

def idClause : Program :=
  let m : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.need (isMode m) (
      .need (isF a) (
      .head (valid m (pair a tip) a (node 0 m (pair a tip) a tip) (num 1))))))

def exchangeClause : Program :=
  let m : Pattern 7 := .var 6
  let g : Pattern 7 := .var 5
  let c : Pattern 7 := .var 4
  let t : Pattern 7 := .var 3
  let i : Pattern 7 := .var 2
  let d : Pattern 7 := .var 1
  let w : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g c t i) (
      .need (perm g d w) (
      .head (valid m d c (node 1 m d c (pair w t)) (next i)))))))))))

def oneRClause : Program :=
  let m : Pattern 1 := .var 0
  .bind (.need (isMode m) (
      .head (valid m tip unitF (node 2 m tip unitF tip) (num 1))))

def oneLClause : Program :=
  let m : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let c : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let i : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (valid m g c t i) (
      .head (valid m (pair unitF g) c (node 3 m (pair unitF g) c t) (next i))))))))

def tensorRClause : Program :=
  let m : Pattern 11 := .var 10
  let g : Pattern 11 := .var 9
  let a : Pattern 11 := .var 8
  let t : Pattern 11 := .var 7
  let i : Pattern 11 := .var 6
  let d : Pattern 11 := .var 5
  let b : Pattern 11 := .var 4
  let u : Pattern 11 := .var 3
  let j : Pattern 11 := .var 2
  let l : Pattern 11 := .var 1
  let k : Pattern 11 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g a t i) (
      .need (valid m d b u j) (
      .need (append g d l) (
      .need (maximum i j k) (
      .head (valid m l (times a b) (node 4 m l (times a b) (pair t u)) (next k)))))))))))))))))

def tensorLClause : Program :=
  let m : Pattern 7 := .var 6
  let a : Pattern 7 := .var 5
  let b : Pattern 7 := .var 4
  let g : Pattern 7 := .var 3
  let c : Pattern 7 := .var 2
  let t : Pattern 7 := .var 1
  let i : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair a (pair b g)) c t i) (
      .head (valid m (pair (times a b) g) c (node 5 m (pair (times a b) g) c t) (next i))))))))))

def lolliRClause : Program :=
  let m : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let b : Pattern 6 := .var 2
  let t : Pattern 6 := .var 1
  let i : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair a g) b t i) (
      .head (valid m g (arrow a b) (node 6 m g (arrow a b) t) (next i)))))))))

def lolliLClause : Program :=
  let m : Pattern 12 := .var 11
  let g : Pattern 12 := .var 10
  let a : Pattern 12 := .var 9
  let t : Pattern 12 := .var 8
  let i : Pattern 12 := .var 7
  let b : Pattern 12 := .var 6
  let d : Pattern 12 := .var 5
  let c : Pattern 12 := .var 4
  let u : Pattern 12 := .var 3
  let j : Pattern 12 := .var 2
  let l : Pattern 12 := .var 1
  let k : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g a t i) (
      .need (valid m (pair b d) c u j) (
      .need (append g d l) (
      .need (maximum i j k) (
      .head (valid m (pair (arrow a b) l) c (node 7 m (pair (arrow a b) l) c (pair t u)) (next k))))))))))))))))))

def withRClause : Program :=
  let m : Pattern 9 := .var 8
  let g : Pattern 9 := .var 7
  let a : Pattern 9 := .var 6
  let t : Pattern 9 := .var 5
  let i : Pattern 9 := .var 4
  let b : Pattern 9 := .var 3
  let u : Pattern 9 := .var 2
  let j : Pattern 9 := .var 1
  let k : Pattern 9 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g a t i) (
      .need (valid m g b u j) (
      .need (maximum i j k) (
      .head (valid m g (amp a b) (node 8 m g (amp a b) (pair t u)) (next k))))))))))))))

def withL1Clause : Program :=
  let m : Pattern 7 := .var 6
  let a : Pattern 7 := .var 5
  let g : Pattern 7 := .var 4
  let c : Pattern 7 := .var 3
  let t : Pattern 7 := .var 2
  let i : Pattern 7 := .var 1
  let b : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair a g) c t i) (
      .need (isF b) (
      .head (valid m (pair (amp a b) g) c (node 9 m (pair (amp a b) g) c t) (next i)))))))))))

def withL2Clause : Program :=
  let m : Pattern 7 := .var 6
  let b : Pattern 7 := .var 5
  let g : Pattern 7 := .var 4
  let c : Pattern 7 := .var 3
  let t : Pattern 7 := .var 2
  let i : Pattern 7 := .var 1
  let a : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair b g) c t i) (
      .need (isF a) (
      .head (valid m (pair (amp a b) g) c (node 10 m (pair (amp a b) g) c t) (next i)))))))))))

def plusR1Clause : Program :=
  let m : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let a : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let i : Pattern 6 := .var 1
  let b : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g a t i) (
      .need (isF b) (
      .head (valid m g (sumF a b) (node 11 m g (sumF a b) t) (next i))))))))))

def plusR2Clause : Program :=
  let m : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let i : Pattern 6 := .var 1
  let a : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g b t i) (
      .need (isF a) (
      .head (valid m g (sumF a b) (node 12 m g (sumF a b) t) (next i))))))))))

def plusLClause : Program :=
  let m : Pattern 10 := .var 9
  let a : Pattern 10 := .var 8
  let g : Pattern 10 := .var 7
  let c : Pattern 10 := .var 6
  let t : Pattern 10 := .var 5
  let i : Pattern 10 := .var 4
  let b : Pattern 10 := .var 3
  let u : Pattern 10 := .var 2
  let j : Pattern 10 := .var 1
  let k : Pattern 10 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair a g) c t i) (
      .need (valid m (pair b g) c u j) (
      .need (maximum i j k) (
      .head (valid m (pair (sumF a b) g) c (node 13 m (pair (sumF a b) g) c (pair t u)) (next k)))))))))))))))

def topRClause : Program :=
  let m : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.need (isMode m) (
      .need (isCtx g) (
      .head (valid m g anyF (node 14 m g anyF tip) (num 1))))))

def zeroLClause : Program :=
  let m : Pattern 3 := .var 2
  let g : Pattern 3 := .var 1
  let c : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (isMode m) (
      .need (isCtx g) (
      .need (isF c) (
      .head (valid m (pair voidF g) c (node 15 m (pair voidF g) c tip) (num 1))))))))

def promoteClause : Program :=
  let m : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let i : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (valid m g a t i) (
      .need (reuse g) (
      .head (valid m g (box a) (node 16 m g (box a) t) (next i)))))))))

def derelictClause : Program :=
  let m : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let c : Pattern 6 := .var 2
  let t : Pattern 6 := .var 1
  let i : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair a g) c t i) (
      .head (valid m (pair (box a) g) c (node 17 m (pair (box a) g) c t) (next i)))))))))

def weakenClause : Program :=
  let m : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let c : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let i : Pattern 6 := .var 1
  let a : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g c t i) (
      .need (isF a) (
      .head (valid m (pair (box a) g) c (node 18 m (pair (box a) g) c t) (next i))))))))))

def contractClause : Program :=
  let m : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let c : Pattern 6 := .var 2
  let t : Pattern 6 := .var 1
  let i : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m (pair (box a) (pair (box a) g)) c t i) (
      .head (valid m (pair (box a) g) c (node 19 m (pair (box a) g) c t) (next i)))))))))

def cutClause : Program :=
  let g : Pattern 10 := .var 9
  let a : Pattern 10 := .var 8
  let t : Pattern 10 := .var 7
  let i : Pattern 10 := .var 6
  let d : Pattern 10 := .var 5
  let c : Pattern 10 := .var 4
  let u : Pattern 10 := .var 3
  let j : Pattern 10 := .var 2
  let l : Pattern 10 := .var 1
  let k : Pattern 10 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (valid (next tip) g a t i) (
      .need (valid (next tip) (pair a d) c u j) (
      .need (append g d l) (
      .need (maximum i j k) (
      .head (valid (next tip) l c (node 20 (next tip) l c (pair t u)) (next k))))))))))))))))

def boundIClause : Program :=
  let m : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let a : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let i : Pattern 6 := .var 1
  let n : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (valid m g a t i) (
      .need (leq i n) (
      .head (bound m n g a)))))))))

def hideBoundClause : Program :=
  let m : Pattern 4 := .var 3
  let n : Pattern 4 := .var 2
  let g : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (bound m n g a) (
      .head (derivable m g a))))))

def displayClause : Program :=
  let g : Pattern 6 := .var 5
  let d : Pattern 6 := .var 4
  let k : Pattern 6 := .var 3
  let m : Pattern 6 := .var 2
  let n : Pattern 6 := .var 1
  let a : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (append g d k) (
      .need (bound m n k a) (
      .head (withinR m n g d a)))))))))

def forgetClause : Program :=
  let m : Pattern 5 := .var 4
  let n : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let d : Pattern 5 := .var 1
  let a : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (withinR m n g d a) (
      .head (derivableR m g d a)))))))

def program : Program :=
    .alt (.alt n0Clause (
    .alt nsClause (
    .alt freeModeClause (
    .alt fullModeClause (
    .alt fAtomClause (
    .alt fOneClause (
    .alt fTensorClause (
    .alt fArrowClause (
    .alt fAmpClause (
    .alt fSumClause (
    .alt fTopClause (
    .alt fZeroClause (
    .alt fBangClause (
    nilCtxClause)))))))))))))) (
    .alt (.alt consCtxClause (
    .alt appNilClause (
    .alt appConsClause (
    .alt emptyPermClause (
    .alt keepPermClause (
    .alt swapPermClause (
    .alt transPermClause (
    .alt outerBangClause (
    .alt reuseNilClause (
    reuseConsClause)))))))))) (
    .alt (.alt maxZeroClause (
    .alt maxRightClause (
    .alt maxBothClause (
    .alt leZeroClause (
    .alt leBothClause (
    .alt idClause (
    .alt exchangeClause (
    oneRClause)))))))) (
    .alt (.alt oneLClause (
    .alt tensorRClause (
    .alt tensorLClause (
    .alt lolliRClause (
    .alt lolliLClause (
    .alt withRClause (
    withL1Clause))))))) (
    .alt (.alt withL2Clause (
    .alt plusR1Clause (
    .alt plusR2Clause (
    .alt plusLClause (
    .alt topRClause (
    .alt zeroLClause (
    .alt promoteClause (
    derelictClause)))))))) (
    (.alt weakenClause (
    .alt contractClause (
    .alt cutClause (
    .alt boundIClause (
    .alt hideBoundClause (
    .alt displayClause (
    forgetClause))))))))))))

end Logic.Reasoning.Specification.Propositional.Internal
