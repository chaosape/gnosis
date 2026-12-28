import Logic.Reasoning.Specification.Indexed.Reuse

/-! Raw witness checks for the indexed propositional cut-free
fragment. A permutation proof is described in both directions because
an exchange node records both lists and the complete middle witness. -/

namespace Logic.Reasoning.Specification.Indexed.Basics

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]

def oneCode : X := fork (leaf 0) (leaf 11)
def exchange (g d w : X) := pair (leaf 0) (pair g (pair d w))
def checks (g a t : X) := pair (leaf 1) (pair g (pair a t))
def derivable (g a : X) := pair (leaf 2) (pair g a)

def topCode : X := fork (leaf 0) (leaf 12)
def zeroCode : X := fork (leaf 0) (leaf 13)
def binary (tag : Nat) (a b : X) := fork (leaf tag) (fork a b)
def combine (g d k : X) := pair (leaf 3) (pair g (pair d k))
def shareable (g : X) := pair (leaf 4) g

def nilClause : Program :=
  .head (exchange (leaf 0) (leaf 0) (leaf 0))

def keepClause : Program :=
  let g : Pattern 4 := .var 3
  let d : Pattern 4 := .var 2
  let w : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (exchange g d w) (
      .head (exchange (fork a g) (fork a d) (fork (leaf 1) (fork a (fork g (fork d w))))))))))

def swapClause : Program :=
  let b : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let g : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (exchange (fork b (fork a g)) (fork a (fork b g)) (fork (leaf 2) (fork a (fork b g)))))))

def transClause : Program :=
  let g : Pattern 5 := .var 4
  let d : Pattern 5 := .var 3
  let u : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let v : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (exchange g d u) (
      .need (exchange d k v) (
      .head (exchange g k (fork (leaf 3) (fork d (fork u v)))))))))))

def identityClause : Program :=
  let a : Pattern 1 := .var 0
  .bind (.head (checks (fork a (leaf 0)) a (fork (leaf 1) a)))

def unitRClause : Program :=
  .head (checks (leaf 0) oneCode (leaf 0))

def unitLClause : Program :=
  let g : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let t : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (checks g a t) (
      .head (checks (fork oneCode g) a (fork (leaf 3) (fork g (fork a t))))))))

def reorderClause : Program :=
  let g : Pattern 5 := .var 4
  let d : Pattern 5 := .var 3
  let w : Pattern 5 := .var 2
  let a : Pattern 5 := .var 1
  let t : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (exchange g d w) (
      .need (checks g a t) (
      .head (checks d a (fork (leaf 2) (fork g (fork d (fork a (fork w t)))))))))))))

def tensorRClause : Program :=
  let g : Pattern 7 := .var 6
  let a : Pattern 7 := .var 5
  let t : Pattern 7 := .var 4
  let d : Pattern 7 := .var 3
  let b : Pattern 7 := .var 2
  let u : Pattern 7 := .var 1
  let k : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (checks g a t) (
      .need (checks d b u) (
      .need (combine g d k) (
      .head (checks k (binary 2 a b) (fork (leaf 4) (fork g (fork d (fork a (fork b (fork t u)))))))))))))))))

def tensorLClause : Program :=
  let a : Pattern 5 := .var 4
  let b : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let c : Pattern 5 := .var 1
  let t : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (checks (fork a (fork b g)) c t) (
      .head (checks (fork (binary 2 a b) g) c (fork (leaf 5) (fork g (fork a (fork b (fork c t))))))))))))

def lolliRClause : Program :=
  let a : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let b : Pattern 4 := .var 1
  let t : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (checks (fork a g) b t) (
      .head (checks g (binary 3 a b) (fork (leaf 6) (fork g (fork a (fork b t))))))))))

def lolliLClause : Program :=
  let g : Pattern 8 := .var 7
  let a : Pattern 8 := .var 6
  let t : Pattern 8 := .var 5
  let b : Pattern 8 := .var 4
  let d : Pattern 8 := .var 3
  let c : Pattern 8 := .var 2
  let u : Pattern 8 := .var 1
  let k : Pattern 8 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (checks g a t) (
      .need (checks (fork b d) c u) (
      .need (combine g d k) (
      .head (checks (fork (binary 3 a b) k) c (fork (leaf 7) (fork g (fork d (fork a (fork b (fork c (fork t u)))))))))))))))))))

def withRClause : Program :=
  let g : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let t : Pattern 5 := .var 2
  let b : Pattern 5 := .var 1
  let u : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (checks g a t) (
      .need (checks g b u) (
      .head (checks g (binary 4 a b) (fork (leaf 8) (fork g (fork a (fork b (fork t u)))))))))))))

def withL1Clause : Program :=
  let a : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let c : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let b : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (checks (fork a g) c t) (
      .head (checks (fork (binary 4 a b) g) c (fork (leaf 9) (fork g (fork a (fork b (fork c t))))))))))))

def withL2Clause : Program :=
  let b : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let c : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let a : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (checks (fork b g) c t) (
      .head (checks (fork (binary 4 a b) g) c (fork (leaf 10) (fork g (fork a (fork b (fork c t))))))))))))

def plusR1Clause : Program :=
  let g : Pattern 4 := .var 3
  let a : Pattern 4 := .var 2
  let t : Pattern 4 := .var 1
  let b : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (checks g a t) (
      .head (checks g (binary 5 a b) (fork (leaf 11) (fork g (fork a (fork b t))))))))))

def plusR2Clause : Program :=
  let g : Pattern 4 := .var 3
  let b : Pattern 4 := .var 2
  let t : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (checks g b t) (
      .head (checks g (binary 5 a b) (fork (leaf 12) (fork g (fork a (fork b t))))))))))

def plusLClause : Program :=
  let a : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let c : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let b : Pattern 6 := .var 1
  let u : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (checks (fork a g) c t) (
      .need (checks (fork b g) c u) (
      .head (checks (fork (binary 5 a b) g) c (fork (leaf 13) (fork g (fork a (fork b (fork c (fork t u)))))))))))))))

def topRClause : Program :=
  let g : Pattern 1 := .var 0
  .bind (.head (checks g topCode (fork (leaf 14) g)))

def zeroLClause : Program :=
  let g : Pattern 2 := .var 1
  let c : Pattern 2 := .var 0
  .bind (.bind (.head (checks (fork zeroCode g) c (fork (leaf 15) (fork g c)))))

def promoteClause : Program :=
  let g : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let t : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (shareable g) (
      .need (checks g a t) (
      .head (checks g (boxed a) (fork (leaf 16) (fork g (fork a t)))))))))

def derelictClause : Program :=
  let a : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let c : Pattern 4 := .var 1
  let t : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (checks (fork a g) c t) (
      .head (checks (fork (boxed a) g) c (fork (leaf 17) (fork g (fork a (fork c t))))))))))

def weakenClause : Program :=
  let g : Pattern 4 := .var 3
  let c : Pattern 4 := .var 2
  let t : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (checks g c t) (
      .head (checks (fork (boxed a) g) c (fork (leaf 18) (fork g (fork a (fork c t))))))))))

def contractClause : Program :=
  let a : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let c : Pattern 4 := .var 1
  let t : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (checks (fork (boxed a) (fork (boxed a) g)) c t) (
      .head (checks (fork (boxed a) g) c (fork (leaf 19) (fork g (fork a (fork c t))))))))))

def hideClause : Program :=
  let g : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let t : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (checks g a t) (
      .head (derivable g a)))))

def joinNilClause : Program :=
  let g : Pattern 1 := .var 0
  .bind (.head (combine (leaf 0) g g))

def joinConsClause : Program :=
  let g : Pattern 4 := .var 3
  let d : Pattern 4 := .var 2
  let k : Pattern 4 := .var 1
  let a : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (combine g d k) (
      .head (combine (fork a g) d (fork a k)))))))

def shareNilClause : Program :=
  .head (shareable (leaf 0))

def shareBoxClause : Program :=
  let g : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.need (shareable g) (
      .head (shareable (fork (boxed a) g)))))

def shareEqClause : Program :=
  let g : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.need (shareable g) (
      .head (shareable (fork (pureTest 1 a) g)))))

def shareFreshClause : Program :=
  let g : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.need (shareable g) (
      .head (shareable (fork (pureTest 2 a) g)))))

def program : Program :=
    .alt (.alt nilClause (
    .alt keepClause (
    .alt swapClause (
    .alt transClause (
    .alt identityClause (
    .alt unitRClause (
    .alt unitLClause (
    reorderClause)))))))) (
    .alt (.alt tensorRClause (
    .alt tensorLClause (
    .alt lolliRClause (
    .alt lolliLClause (
    .alt withRClause (
    .alt withL1Clause (
    withL2Clause))))))) (
    .alt (.alt plusR1Clause (
    .alt plusR2Clause (
    .alt plusLClause (
    .alt topRClause (
    .alt zeroLClause (
    promoteClause)))))) (
    .alt (.alt derelictClause (
    .alt weakenClause (
    .alt contractClause (
    hideClause)))) (
    (.alt joinNilClause (
    .alt joinConsClause (
    .alt shareNilClause (
    .alt shareBoxClause (
    .alt shareEqClause (
    shareFreshClause))))))))))

structure Laws (P : X -> Prop) : Prop where
  nil :
    P (exchange (leaf 0) (leaf 0) (leaf 0))
  keep (g d w a : X) :
    P (exchange g d w) ->
    P (exchange (fork a g) (fork a d) (fork (leaf 1) (fork a (fork g (fork d w)))))
  swap (b a g : X) :
    P (exchange (fork b (fork a g)) (fork a (fork b g)) (fork (leaf 2) (fork a (fork b g))))
  trans (g d u k v : X) :
    P (exchange g d u) ->
    P (exchange d k v) ->
    P (exchange g k (fork (leaf 3) (fork d (fork u v))))
  identity (a : X) :
    P (checks (fork a (leaf 0)) a (fork (leaf 1) a))
  unitR :
    P (checks (leaf 0) oneCode (leaf 0))
  unitL (g a t : X) :
    P (checks g a t) ->
    P (checks (fork oneCode g) a (fork (leaf 3) (fork g (fork a t))))
  reorder (g d w a t : X) :
    P (exchange g d w) ->
    P (checks g a t) ->
    P (checks d a (fork (leaf 2) (fork g (fork d (fork a (fork w t))))))
  tensorR (g a t d b u k : X) :
    P (checks g a t) ->
    P (checks d b u) ->
    P (combine g d k) ->
    P (checks k (binary 2 a b) (fork (leaf 4) (fork g (fork d (fork a (fork b (fork t u)))))))
  tensorL (a b g c t : X) :
    P (checks (fork a (fork b g)) c t) ->
    P (checks (fork (binary 2 a b) g) c (fork (leaf 5) (fork g (fork a (fork b (fork c t))))))
  lolliR (a g b t : X) :
    P (checks (fork a g) b t) ->
    P (checks g (binary 3 a b) (fork (leaf 6) (fork g (fork a (fork b t)))))
  lolliL (g a t b d c u k : X) :
    P (checks g a t) ->
    P (checks (fork b d) c u) ->
    P (combine g d k) ->
    P (checks (fork (binary 3 a b) k) c (fork (leaf 7) (fork g (fork d (fork a (fork b (fork c (fork t u))))))))
  withR (g a t b u : X) :
    P (checks g a t) ->
    P (checks g b u) ->
    P (checks g (binary 4 a b) (fork (leaf 8) (fork g (fork a (fork b (fork t u))))))
  withL1 (a g c t b : X) :
    P (checks (fork a g) c t) ->
    P (checks (fork (binary 4 a b) g) c (fork (leaf 9) (fork g (fork a (fork b (fork c t))))))
  withL2 (b g c t a : X) :
    P (checks (fork b g) c t) ->
    P (checks (fork (binary 4 a b) g) c (fork (leaf 10) (fork g (fork a (fork b (fork c t))))))
  plusR1 (g a t b : X) :
    P (checks g a t) ->
    P (checks g (binary 5 a b) (fork (leaf 11) (fork g (fork a (fork b t)))))
  plusR2 (g b t a : X) :
    P (checks g b t) ->
    P (checks g (binary 5 a b) (fork (leaf 12) (fork g (fork a (fork b t)))))
  plusL (a g c t b u : X) :
    P (checks (fork a g) c t) ->
    P (checks (fork b g) c u) ->
    P (checks (fork (binary 5 a b) g) c (fork (leaf 13) (fork g (fork a (fork b (fork c (fork t u)))))))
  topR (g : X) :
    P (checks g topCode (fork (leaf 14) g))
  zeroL (g c : X) :
    P (checks (fork zeroCode g) c (fork (leaf 15) (fork g c)))
  promote (g a t : X) :
    P (shareable g) ->
    P (checks g a t) ->
    P (checks g (boxed a) (fork (leaf 16) (fork g (fork a t))))
  derelict (a g c t : X) :
    P (checks (fork a g) c t) ->
    P (checks (fork (boxed a) g) c (fork (leaf 17) (fork g (fork a (fork c t)))))
  weaken (g c t a : X) :
    P (checks g c t) ->
    P (checks (fork (boxed a) g) c (fork (leaf 18) (fork g (fork a (fork c t)))))
  contract (a g c t : X) :
    P (checks (fork (boxed a) (fork (boxed a) g)) c t) ->
    P (checks (fork (boxed a) g) c (fork (leaf 19) (fork g (fork a (fork c t)))))
  hide (g a t : X) :
    P (checks g a t) ->
    P (derivable g a)
  joinNil (g : X) :
    P (combine (leaf 0) g g)
  joinCons (g d k a : X) :
    P (combine g d k) ->
    P (combine (fork a g) d (fork a k))
  shareNil :
    P (shareable (leaf 0))
  shareBox (g a : X) :
    P (shareable g) ->
    P (shareable (fork (boxed a) g))
  shareEq (g a : X) :
    P (shareable g) ->
    P (shareable (fork (pureTest 1 a) g))
  shareFresh (g a : X) :
    P (shareable g) ->
    P (shareable (fork (pureTest 2 a) g))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  next =>
    intro h
    exact {
      nil := h.1.1
      keep := h.1.2.1
      swap := h.1.2.2.1
      trans := h.1.2.2.2.1
      identity := h.1.2.2.2.2.1
      unitR := h.1.2.2.2.2.2.1
      unitL := h.1.2.2.2.2.2.2.1
      reorder := h.1.2.2.2.2.2.2.2
      tensorR := h.2.1.1
      tensorL := h.2.1.2.1
      lolliR := h.2.1.2.2.1
      lolliL := h.2.1.2.2.2.1
      withR := h.2.1.2.2.2.2.1
      withL1 := h.2.1.2.2.2.2.2.1
      withL2 := h.2.1.2.2.2.2.2.2
      plusR1 := h.2.2.1.1
      plusR2 := h.2.2.1.2.1
      plusL := h.2.2.1.2.2.1
      topR := h.2.2.1.2.2.2.1
      zeroL := h.2.2.1.2.2.2.2.1
      promote := h.2.2.1.2.2.2.2.2
      derelict := h.2.2.2.1.1
      weaken := h.2.2.2.1.2.1
      contract := h.2.2.2.1.2.2.1
      hide := h.2.2.2.1.2.2.2
      joinNil := h.2.2.2.2.1
      joinCons := h.2.2.2.2.2.1
      shareNil := h.2.2.2.2.2.2.1
      shareBox := h.2.2.2.2.2.2.2.1
      shareEq := h.2.2.2.2.2.2.2.2.1
      shareFresh := h.2.2.2.2.2.2.2.2.2 }
  next =>
    intro h
    exact And.intro (And.intro h.nil (
    And.intro h.keep (
    And.intro h.swap (
    And.intro h.trans (
    And.intro h.identity (
    And.intro h.unitR (
    And.intro h.unitL (
    h.reorder)))))))) (
    And.intro (And.intro h.tensorR (
    And.intro h.tensorL (
    And.intro h.lolliR (
    And.intro h.lolliL (
    And.intro h.withR (
    And.intro h.withL1 (
    h.withL2))))))) (
    And.intro (And.intro h.plusR1 (
    And.intro h.plusR2 (
    And.intro h.plusL (
    And.intro h.topR (
    And.intro h.zeroL (
    h.promote)))))) (
    And.intro (And.intro h.derelict (
    And.intro h.weaken (
    And.intro h.contract (
    h.hide)))) (
    (And.intro h.joinNil (
    And.intro h.joinCons (
    And.intro h.shareNil (
    And.intro h.shareBox (
    And.intro h.shareEq (
    h.shareFresh))))))))))

def Holds (x : Bits) : Prop := Higher.Derives .free [] (ask program x)

theorem rules : Laws Holds := (laws_iff _).mp (groundRules program .free (V := []) [])

inductive Exchange : Bits -> Bits -> Bits -> Prop where
  | nil :
    Exchange (leaf 0) (leaf 0) (leaf 0)
  | keep (g d w a : Bits) :
    Exchange g d w ->
    Exchange (fork a g) (fork a d) (fork (leaf 1) (fork a (fork g (fork d w))))
  | swap (b a g : Bits) :
    Exchange (fork b (fork a g)) (fork a (fork b g)) (fork (leaf 2) (fork a (fork b g)))
  | trans (g d u k v : Bits) :
    Exchange g d u ->
    Exchange d k v ->
    Exchange g k (fork (leaf 3) (fork d (fork u v)))

inductive Join : Bits -> Bits -> Bits -> Prop where
  | nil (d : Bits) : Join (leaf 0) d d
  | cons (g d k a : Bits) : Join g d k -> Join (fork a g) d (fork a k)

inductive Check : Bits -> Bits -> Bits -> Prop where
  | identity (a : Bits) :
    Check (fork a (leaf 0)) a (fork (leaf 1) a)
  | unitR :
    Check (leaf 0) oneCode (leaf 0)
  | unitL (g a t : Bits) :
    Check g a t ->
    Check (fork oneCode g) a (fork (leaf 3) (fork g (fork a t)))
  | reorder (g d w a t : Bits) :
    Exchange g d w ->
    Check g a t ->
    Check d a (fork (leaf 2) (fork g (fork d (fork a (fork w t)))))
  | tensorR (g a t d b u k : Bits) :
    Check g a t ->
    Check d b u ->
    Join g d k ->
    Check k (binary 2 a b) (fork (leaf 4) (fork g (fork d (fork a (fork b (fork t u))))))
  | tensorL (a b g c t : Bits) :
    Check (fork a (fork b g)) c t ->
    Check (fork (binary 2 a b) g) c (fork (leaf 5) (fork g (fork a (fork b (fork c t)))))
  | lolliR (a g b t : Bits) :
    Check (fork a g) b t ->
    Check g (binary 3 a b) (fork (leaf 6) (fork g (fork a (fork b t))))
  | lolliL (g a t b d c u k : Bits) :
    Check g a t ->
    Check (fork b d) c u ->
    Join g d k ->
    Check (fork (binary 3 a b) k) c (fork (leaf 7) (fork g (fork d (fork a (fork b (fork c (fork t u)))))))
  | withR (g a t b u : Bits) :
    Check g a t ->
    Check g b u ->
    Check g (binary 4 a b) (fork (leaf 8) (fork g (fork a (fork b (fork t u)))))
  | withL1 (a g c t b : Bits) :
    Check (fork a g) c t ->
    Check (fork (binary 4 a b) g) c (fork (leaf 9) (fork g (fork a (fork b (fork c t)))))
  | withL2 (b g c t a : Bits) :
    Check (fork b g) c t ->
    Check (fork (binary 4 a b) g) c (fork (leaf 10) (fork g (fork a (fork b (fork c t)))))
  | plusR1 (g a t b : Bits) :
    Check g a t ->
    Check g (binary 5 a b) (fork (leaf 11) (fork g (fork a (fork b t))))
  | plusR2 (g b t a : Bits) :
    Check g b t ->
    Check g (binary 5 a b) (fork (leaf 12) (fork g (fork a (fork b t))))
  | plusL (a g c t b u : Bits) :
    Check (fork a g) c t ->
    Check (fork b g) c u ->
    Check (fork (binary 5 a b) g) c (fork (leaf 13) (fork g (fork a (fork b (fork c (fork t u))))))
  | topR (g : Bits) :
    Check g topCode (fork (leaf 14) g)
  | zeroL (g c : Bits) :
    Check (fork zeroCode g) c (fork (leaf 15) (fork g c))
  | promote (g a t : Bits) :
    Reuse g ->
    Check g a t ->
    Check g (boxed a) (fork (leaf 16) (fork g (fork a t)))
  | derelict (a g c t : Bits) :
    Check (fork a g) c t ->
    Check (fork (boxed a) g) c (fork (leaf 17) (fork g (fork a (fork c t))))
  | weaken (g c t a : Bits) :
    Check g c t ->
    Check (fork (boxed a) g) c (fork (leaf 18) (fork g (fork a (fork c t))))
  | contract (a g c t : Bits) :
    Check (fork (boxed a) (fork (boxed a) g)) c t ->
    Check (fork (boxed a) g) c (fork (leaf 19) (fork g (fork a (fork c t))))

def meaning : Bits -> Prop
  | .pair (.pair .tip .tip) (.pair g (.pair d w)) => Exchange g d w
  | .pair (.pair .tip (.pair _ .tip)) (.pair g (.pair a t)) => Check g a t
  | .pair (.pair .tip (.pair _ (.pair _ .tip))) (.pair g a) => exists t, Check g a t
  | .pair (.pair .tip (.pair _ (.pair _ (.pair _ .tip)))) (.pair g (.pair d k)) => Join g d k
  | .pair (.pair .tip (.pair _ (.pair _ (.pair _ (.pair _ _))))) g => Reuse g
  | _ => False

theorem closed : Closed program meaning :=
  (laws_iff _).mpr {
    nil := Exchange.nil
    keep g d w a p0 := Exchange.keep g d w a p0
    swap b a g := Exchange.swap b a g
    trans g d u k v p0 p1 := Exchange.trans g d u k v p0 p1
    identity a := Check.identity a
    unitR := Check.unitR
    unitL g a t p0 := Check.unitL g a t p0
    reorder g d w a t p0 p1 := Check.reorder g d w a t p0 p1
    tensorR g a t d b u k p0 p1 p2 := Check.tensorR g a t d b u k p0 p1 p2
    tensorL a b g c t p0 := Check.tensorL a b g c t p0
    lolliR a g b t p0 := Check.lolliR a g b t p0
    lolliL g a t b d c u k p0 p1 p2 := Check.lolliL g a t b d c u k p0 p1 p2
    withR g a t b u p0 p1 := Check.withR g a t b u p0 p1
    withL1 a g c t b p0 := Check.withL1 a g c t b p0
    withL2 b g c t a p0 := Check.withL2 b g c t a p0
    plusR1 g a t b p0 := Check.plusR1 g a t b p0
    plusR2 g b t a p0 := Check.plusR2 g b t a p0
    plusL a g c t b u p0 p1 := Check.plusL a g c t b u p0 p1
    topR g := Check.topR g
    zeroL g c := Check.zeroL g c
    promote g a t p0 p1 := Check.promote g a t p0 p1
    derelict a g c t p0 := Check.derelict a g c t p0
    weaken g c t a p0 := Check.weaken g c t a p0
    contract a g c t p0 := Check.contract a g c t p0
    hide _ _ t p := Exists.intro t p
    joinNil g := Join.nil g
    joinCons g d k a p := Join.cons g d k a p
    shareNil := Reuse.nil
    shareBox g a p := Reuse.bang a g p
    shareEq g a p := Reuse.equal a g p
    shareFresh g a p := Reuse.fresh a g p }

theorem joinProof {g d k : Bits} (p : Join g d k) : Holds (combine g d k) := by
  induction p with
  | nil g => exact rules.joinNil g
  | cons _ _ _ _ _ ih => exact rules.joinCons _ _ _ _ ih

theorem shareProof {g : Bits} (p : Reuse g) : Holds (shareable g) := by
  induction p with
  | nil => exact rules.shareNil
  | bang a g _ ih => exact rules.shareBox g a ih
  | equal a g _ ih => exact rules.shareEq g a ih
  | fresh a g _ ih => exact rules.shareFresh g a ih

theorem exchange_iff {g d w : Bits} : Holds (exchange g d w) <-> Exchange g d w := by
  refine Iff.intro (fun h => sound closed h) ?_
  intro h
  induction h with
  | nil => exact rules.nil
  | keep _ _ _ _ _ ih => exact rules.keep _ _ _ _ ih
  | swap _ _ _ => exact rules.swap _ _ _
  | trans _ _ _ _ _ _ _ ih jh => exact rules.trans _ _ _ _ _ ih jh

theorem checks_iff {g a t : Bits} : Holds (checks g a t) <-> Check g a t := by
  refine Iff.intro (fun h => sound closed h) ?_
  intro h
  induction h with
  | identity _ => exact rules.identity _
  | unitR => exact rules.unitR
  | unitL _ _ _ _ ih => exact rules.unitL _ _ _ ih
  | reorder _ _ _ _ _ p _ ih => exact rules.reorder _ _ _ _ _ (exchange_iff.mpr p) ih
  | tensorR g a t d b u k _ _ p2 h0 h1 =>
    exact rules.tensorR g a t d b u k h0 h1 (joinProof p2)
  | tensorL a b g c t _ h0 =>
    exact rules.tensorL a b g c t h0
  | lolliR a g b t _ h0 =>
    exact rules.lolliR a g b t h0
  | lolliL g a t b d c u k _ _ p2 h0 h1 =>
    exact rules.lolliL g a t b d c u k h0 h1 (joinProof p2)
  | withR g a t b u _ _ h0 h1 =>
    exact rules.withR g a t b u h0 h1
  | withL1 a g c t b _ h0 =>
    exact rules.withL1 a g c t b h0
  | withL2 b g c t a _ h0 =>
    exact rules.withL2 b g c t a h0
  | plusR1 g a t b _ h0 =>
    exact rules.plusR1 g a t b h0
  | plusR2 g b t a _ h0 =>
    exact rules.plusR2 g b t a h0
  | plusL a g c t b u _ _ h0 h1 =>
    exact rules.plusL a g c t b u h0 h1
  | topR g =>
    exact rules.topR g
  | zeroL g c =>
    exact rules.zeroL g c
  | promote g a t p0 _ h1 =>
    exact rules.promote g a t (shareProof p0) h1
  | derelict a g c t _ h0 =>
    exact rules.derelict a g c t h0
  | weaken g c t a _ h0 =>
    exact rules.weaken g c t a h0
  | contract a g c t _ h0 =>
    exact rules.contract a g c t h0

theorem derivable_iff {g a : Bits} :
    Holds (derivable g a) <-> exists t, Check g a t := by
  refine Iff.intro (fun h => sound closed h) ?_
  intro h
  cases h; rename_i t p
  exact rules.hide _ _ _ (checks_iff.mpr p)

end Logic.Reasoning.Specification.Indexed.Basics
