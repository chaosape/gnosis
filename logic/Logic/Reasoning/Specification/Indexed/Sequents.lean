import Logic.Reasoning.Specification.Indexed.Rewriting

/-! Raw indexed replay in higher-order R, with one recursive relation
for all 37 rules, including proof-relevant pure evidence. A key carries both scopes and the ordered history. -/
namespace Logic.Reasoning.Specification.Indexed.Sequents

open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (num count)
open Basics (oneCode topCode zeroCode binary)
open Traversal (act listAction terms slots singleton)
variable {X : Type} [Algebra X]
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

def key (m n h p u : X) := pair m (pair n (pair h (pair p u)))
def merge (g d k : X) := mark 0 (Basics.combine g d k)
def permute (g d w : X) := mark 0 (Basics.exchange g d w)
def reusable (g : X) := mark 0 (Basics.shareable g)
def formed (n p u a : X) := mark 1 (Formulas.form n p u a)
def formedList (n p u g : X) := mark 1 (Formulas.context n p u g)
def typed (u s x : X) := mark 1 (Formulas.termTest u s x)
def compute (e x : X) := mark 2 (mark 1 (pair e x))
def allowed (n s : X) := mark 3 (Mixed.allowed n s)
def validHistory (n h p u : X) := mark 3 (Mixed.history n h p u)
def bindNames (s g d : X) := mark 4 (pair s (pair g d))
def node (z g a w : X) := mark 5 (pair z (pair g (pair a w)))
def derivable (z g a : X) := mark 6 (pair z (pair g a))

def asFact (f a : X) := mark 7 (pair f a)

def termsOf (n h k : X) := mark 8 (mark 1 (mark 1 (Freshness.erase n h k)))
def entails (n g h l f e : X) := mark 8 (mark 1 (Evidence.proof n g h l f e))
def conflict (n g h l e : X) := mark 8 (mark 1 (Evidence.inconsistent n g h l e))
def instances (n g h p l a c e : X) := mark 8 (Rewriting.instanceOf n g h p l a c e)
def pack (l d : X) := mark 9 (pair l d)

namespace Local
def identity : Program :=
  let z : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.head (node z (fork a (leaf 0)) a (fork (leaf 1) a))))

def unitR : Program :=
  let z : Pattern 1 := .var 0
  .bind (.head (node z (leaf 0) oneCode (leaf 0)))

def unitL : Program :=
  let z : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let a : Pattern 4 := .var 1
  let t : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (node z g a t)
    (.head (node z (fork oneCode g) a (fork (leaf 3) (fork g (fork a t)))))))))

def reorder : Program :=
  let z : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let d : Pattern 6 := .var 3
  let w : Pattern 6 := .var 2
  let a : Pattern 6 := .var 1
  let t : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (permute g d w)
    (.need (node z g a t)
    (.head (node z d a (fork (leaf 2) (fork g (fork d (fork a (fork w t))))))))))))))

def tensorR : Program :=
  let z : Pattern 8 := .var 7
  let g : Pattern 8 := .var 6
  let a : Pattern 8 := .var 5
  let t : Pattern 8 := .var 4
  let d : Pattern 8 := .var 3
  let b : Pattern 8 := .var 2
  let u : Pattern 8 := .var 1
  let k : Pattern 8 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (node z g a t)
    (.need (node z d b u)
    (.need (merge g d k)
    (.head (node z k (binary 2 a b) (fork (leaf 4) (fork g (fork d (fork a (fork b (fork t u))))))))))))))))))

def tensorL : Program :=
  let z : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let c : Pattern 6 := .var 1
  let t : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (node z (fork a (fork b g)) c t)
    (.head (node z (fork (binary 2 a b) g) c (fork (leaf 5) (fork g (fork a (fork b (fork c t)))))))))))))

def lolliR : Program :=
  let z : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let b : Pattern 5 := .var 1
  let t : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (node z (fork a g) b t)
    (.head (node z g (binary 3 a b) (fork (leaf 6) (fork g (fork a (fork b t)))))))))))

def lolliL : Program :=
  let z : Pattern 9 := .var 8
  let g : Pattern 9 := .var 7
  let a : Pattern 9 := .var 6
  let t : Pattern 9 := .var 5
  let b : Pattern 9 := .var 4
  let d : Pattern 9 := .var 3
  let c : Pattern 9 := .var 2
  let u : Pattern 9 := .var 1
  let k : Pattern 9 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (node z g a t)
    (.need (node z (fork b d) c u)
    (.need (merge g d k)
    (.head (node z (fork (binary 3 a b) k) c (fork (leaf 7) (fork g (fork d (fork a (fork b (fork c (fork t u))))))))))))))))))))

def withR : Program :=
  let z : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let a : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let b : Pattern 6 := .var 1
  let u : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (node z g a t)
    (.need (node z g b u)
    (.head (node z g (binary 4 a b) (fork (leaf 8) (fork g (fork a (fork b (fork t u))))))))))))))

def withL1 : Program :=
  let z : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let c : Pattern 6 := .var 2
  let t : Pattern 6 := .var 1
  let b : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (node z (fork a g) c t)
    (.head (node z (fork (binary 4 a b) g) c (fork (leaf 9) (fork g (fork a (fork b (fork c t)))))))))))))

def withL2 : Program :=
  let z : Pattern 6 := .var 5
  let b : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let c : Pattern 6 := .var 2
  let t : Pattern 6 := .var 1
  let a : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (node z (fork b g) c t)
    (.head (node z (fork (binary 4 a b) g) c (fork (leaf 10) (fork g (fork a (fork b (fork c t)))))))))))))

def plusR1 : Program :=
  let z : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let b : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (node z g a t)
    (.head (node z g (binary 5 a b) (fork (leaf 11) (fork g (fork a (fork b t)))))))))))

def plusR2 : Program :=
  let z : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let a : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (node z g b t)
    (.head (node z g (binary 5 a b) (fork (leaf 12) (fork g (fork a (fork b t)))))))))))

def plusL : Program :=
  let z : Pattern 7 := .var 6
  let a : Pattern 7 := .var 5
  let g : Pattern 7 := .var 4
  let c : Pattern 7 := .var 3
  let t : Pattern 7 := .var 2
  let b : Pattern 7 := .var 1
  let u : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (node z (fork a g) c t)
    (.need (node z (fork b g) c u)
    (.head (node z (fork (binary 5 a b) g) c (fork (leaf 13) (fork g (fork a (fork b (fork c (fork t u))))))))))))))))

def topR : Program :=
  let z : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.head (node z g topCode (fork (leaf 14) g))))

def zeroL : Program :=
  let z : Pattern 3 := .var 2
  let g : Pattern 3 := .var 1
  let c : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (node z (fork zeroCode g) c (fork (leaf 15) (fork g c))))))

def promote : Program :=
  let z : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let a : Pattern 4 := .var 1
  let t : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (reusable g)
    (.need (node z g a t)
    (.head (node z g (boxed a) (fork (leaf 16) (fork g (fork a t))))))))))

def derelict : Program :=
  let z : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let c : Pattern 5 := .var 1
  let t : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (node z (fork a g) c t)
    (.head (node z (fork (boxed a) g) c (fork (leaf 17) (fork g (fork a (fork c t)))))))))))

def weaken : Program :=
  let z : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let c : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let a : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (node z g c t)
    (.head (node z (fork (boxed a) g) c (fork (leaf 18) (fork g (fork a (fork c t)))))))))))

def contract : Program :=
  let z : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let c : Pattern 5 := .var 1
  let t : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (node z (fork (boxed a) (fork (boxed a) g)) c t)
    (.head (node z (fork (boxed a) g) c (fork (leaf 19) (fork g (fork a (fork c t)))))))))))

def allR : Program :=
  let m : Pattern 10 := .var 9
  let n : Pattern 10 := .var 8
  let h : Pattern 10 := .var 7
  let p : Pattern 10 := .var 6
  let u : Pattern 10 := .var 5
  let s : Pattern 10 := .var 4
  let g : Pattern 10 := .var 3
  let a : Pattern 10 := .var 2
  let d : Pattern 10 := .var 1
  let t : Pattern 10 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (compute (listAction (terms Action.shift) g) d)
    (.need (node (key m n (Mixed.decl 1 u s h) p (fork s u)) d a t)
    (.head (node (key m n h p u) g (binary 7 s a) (fork (leaf 20) (fork s (fork g (fork a t)))))))))))))))))

def allL : Program :=
  let m : Pattern 12 := .var 11
  let n : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let p : Pattern 12 := .var 8
  let u : Pattern 12 := .var 7
  let s : Pattern 12 := .var 6
  let g : Pattern 12 := .var 5
  let a : Pattern 12 := .var 4
  let c : Pattern 12 := .var 3
  let x : Pattern 12 := .var 2
  let b : Pattern 12 := .var 1
  let t : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (typed u s x)
    (.need (compute (act (terms (Action.single x)) a) b)
    (.need (node (key m n h p u) (fork b g) c t)
    (.head (node (key m n h p u) (fork (binary 7 s a) g) c (fork (leaf 21) (fork s (fork g (fork a (fork c (fork x t))))))))))))))))))))))

def exR : Program :=
  let m : Pattern 11 := .var 10
  let n : Pattern 11 := .var 9
  let h : Pattern 11 := .var 8
  let p : Pattern 11 := .var 7
  let u : Pattern 11 := .var 6
  let s : Pattern 11 := .var 5
  let g : Pattern 11 := .var 4
  let a : Pattern 11 := .var 3
  let x : Pattern 11 := .var 2
  let b : Pattern 11 := .var 1
  let t : Pattern 11 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (typed u s x)
    (.need (compute (act (terms (Action.single x)) a) b)
    (.need (node (key m n h p u) g b t)
    (.head (node (key m n h p u) g (binary 8 s a) (fork (leaf 22) (fork s (fork g (fork a (fork x t))))))))))))))))))))

def exL : Program :=
  let m : Pattern 12 := .var 11
  let n : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let p : Pattern 12 := .var 8
  let u : Pattern 12 := .var 7
  let s : Pattern 12 := .var 6
  let g : Pattern 12 := .var 5
  let a : Pattern 12 := .var 4
  let c : Pattern 12 := .var 3
  let d : Pattern 12 := .var 2
  let b : Pattern 12 := .var 1
  let t : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (compute (listAction (terms Action.shift) g) d)
    (.need (compute (act (terms Action.shift) c) b)
    (.need (node (key m n (Mixed.decl 1 u s h) p (fork s u)) (fork a d) b t)
    (.head (node (key m n h p u) (fork (binary 8 s a) g) c (fork (leaf 23) (fork s (fork g (fork a (fork c t)))))))))))))))))))))

def allPredR : Program :=
  let m : Pattern 10 := .var 9
  let n : Pattern 10 := .var 8
  let h : Pattern 10 := .var 7
  let p : Pattern 10 := .var 6
  let u : Pattern 10 := .var 5
  let s : Pattern 10 := .var 4
  let g : Pattern 10 := .var 3
  let a : Pattern 10 := .var 2
  let d : Pattern 10 := .var 1
  let t : Pattern 10 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (compute (listAction (slots Action.shift) g) d)
    (.need (node (key m n (Mixed.decl 3 p s h) (fork s p) u) d a t)
    (.head (node (key m n h p u) g (binary 10 s a) (fork (leaf 24) (fork s (fork g (fork a t)))))))))))))))))

def allPredL : Program :=
  let m : Pattern 13 := .var 12
  let n : Pattern 13 := .var 11
  let h : Pattern 13 := .var 10
  let p : Pattern 13 := .var 9
  let u : Pattern 13 := .var 8
  let s : Pattern 13 := .var 7
  let g : Pattern 13 := .var 6
  let a : Pattern 13 := .var 5
  let c : Pattern 13 := .var 4
  let x : Pattern 13 := .var 3
  let b : Pattern 13 := .var 2
  let t : Pattern 13 := .var 1
  let v : Pattern 13 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (merge s u v)
    (.need (formed n p v x)
    (.need (compute (act (singleton x) a) b)
    (.need (node (key m n h p u) (fork b g) c t)
    (.head (node (key m n h p u) (fork (binary 10 s a) g) c (fork (leaf 25) (fork s (fork g (fork a (fork c (fork x t))))))))))))))))))))))))

def exPredR : Program :=
  let m : Pattern 12 := .var 11
  let n : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let p : Pattern 12 := .var 8
  let u : Pattern 12 := .var 7
  let s : Pattern 12 := .var 6
  let g : Pattern 12 := .var 5
  let a : Pattern 12 := .var 4
  let x : Pattern 12 := .var 3
  let b : Pattern 12 := .var 2
  let t : Pattern 12 := .var 1
  let v : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (merge s u v)
    (.need (formed n p v x)
    (.need (compute (act (singleton x) a) b)
    (.need (node (key m n h p u) g b t)
    (.head (node (key m n h p u) g (binary 11 s a) (fork (leaf 26) (fork s (fork g (fork a (fork x t))))))))))))))))))))))

def exPredL : Program :=
  let m : Pattern 12 := .var 11
  let n : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let p : Pattern 12 := .var 8
  let u : Pattern 12 := .var 7
  let s : Pattern 12 := .var 6
  let g : Pattern 12 := .var 5
  let a : Pattern 12 := .var 4
  let c : Pattern 12 := .var 3
  let d : Pattern 12 := .var 2
  let b : Pattern 12 := .var 1
  let t : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (compute (listAction (slots Action.shift) g) d)
    (.need (compute (act (slots Action.shift) c) b)
    (.need (node (key m n (Mixed.decl 3 p s h) (fork s p) u) (fork a d) b t)
    (.head (node (key m n h p u) (fork (binary 11 s a) g) c (fork (leaf 27) (fork s (fork g (fork a (fork c t)))))))))))))))))))))

def blockR : Program :=
  let m : Pattern 14 := .var 13
  let n : Pattern 14 := .var 12
  let h : Pattern 14 := .var 11
  let p : Pattern 14 := .var 10
  let u : Pattern 14 := .var 9
  let s : Pattern 14 := .var 8
  let xs : Pattern 14 := .var 7
  let g : Pattern 14 := .var 6
  let a : Pattern 14 := .var 5
  let t : Pattern 14 := .var 4
  let ys : Pattern 14 := .var 3
  let k : Pattern 14 := .var 2
  let d : Pattern 14 := .var 1
  let l : Pattern 14 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (allowed n s)
    (.need (formedList n p (fork s u) xs)
    (.need (bindNames s xs ys)
    (.need (merge ys g k)
    (.need (compute (listAction (terms Action.shift) g) d)
    (.need (merge xs d l)
    (.need (node (key m n (Mixed.decl 2 u s h) p (fork s u)) l a t)
    (.head (node (key m n h p u) k (binary 9 s a) (fork (leaf 28) (fork s (fork xs (fork g (fork a t)))))))))))))))))))))))))))

def blockL : Program :=
  let m : Pattern 15 := .var 14
  let n : Pattern 15 := .var 13
  let h : Pattern 15 := .var 12
  let p : Pattern 15 := .var 11
  let u : Pattern 15 := .var 10
  let s : Pattern 15 := .var 9
  let xs : Pattern 15 := .var 8
  let g : Pattern 15 := .var 7
  let c : Pattern 15 := .var 6
  let t : Pattern 15 := .var 5
  let ys : Pattern 15 := .var 4
  let k : Pattern 15 := .var 3
  let d : Pattern 15 := .var 2
  let l : Pattern 15 := .var 1
  let b : Pattern 15 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (allowed n s)
    (.need (formedList n p (fork s u) xs)
    (.need (bindNames s xs ys)
    (.need (merge ys g k)
    (.need (compute (listAction (terms Action.shift) g) d)
    (.need (merge xs d l)
    (.need (compute (act (terms Action.shift) c) b)
    (.need (node (key m n (Mixed.decl 2 u s h) p (fork s u)) l b t)
    (.head (node (key m n h p u) k c (fork (leaf 29) (fork s (fork xs (fork g (fork c t)))))))))))))))))))))))))))))

def cut : Program :=
  let n : Pattern 11 := .var 10
  let h : Pattern 11 := .var 9
  let p : Pattern 11 := .var 8
  let u : Pattern 11 := .var 7
  let g : Pattern 11 := .var 6
  let d : Pattern 11 := .var 5
  let a : Pattern 11 := .var 4
  let c : Pattern 11 := .var 3
  let t : Pattern 11 := .var 2
  let v : Pattern 11 := .var 1
  let k : Pattern 11 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (formed n p u a)
    (.need (merge g d k)
    (.need (node (key (leaf 1) n h p u) g a t)
    (.need (node (key (leaf 1) n h p u) (fork a d) c v)
    (.head (node (key (leaf 1) n h p u) k c (fork (leaf 30) (fork g (fork d (fork a (fork c (fork t v))))))))))))))))))))))

def nilNames : Program :=
  let s : Pattern 1 := .var 0
  .bind (.head (bindNames s (leaf 0) (leaf 0)))

def consNames : Program :=
  let s : Pattern 4 := .var 3
  let a : Pattern 4 := .var 2
  let g : Pattern 4 := .var 1
  let d : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (bindNames s g d)
    (.head (bindNames s (fork a g) (fork (binary 9 s a) d)))))))

def hide : Program :=
  let m : Pattern 8 := .var 7
  let n : Pattern 8 := .var 6
  let h : Pattern 8 := .var 5
  let p : Pattern 8 := .var 4
  let u : Pattern 8 := .var 3
  let g : Pattern 8 := .var 2
  let a : Pattern 8 := .var 1
  let t : Pattern 8 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (validHistory n h p u)
    (.need (formedList n p u g)
    (.need (formed n p u a)
    (.need (node (key m n h p u) g a t)
    (.head (derivable (key m n h p u) g a)))))))))))))

def asEq : Program :=
  let x : Pattern 1 := .var 0
  .bind (.head (asFact (fork (leaf 0) x) (pureTest 1 x)))

def asFresh : Program :=
  let x : Pattern 1 := .var 0
  .bind (.head (asFact (fork (leaf 1) x) (pureTest 2 x)))

def factL : Program :=
  let z : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let c : Pattern 6 := .var 3
  let f : Pattern 6 := .var 2
  let a : Pattern 6 := .var 1
  let t : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (asFact f a)
    (.need (node z g c t)
    (.head (node z (fork a g) c (fork (leaf 32) (fork g (fork c (fork f t)))))))))))))

def contractFact : Program :=
  let z : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let c : Pattern 6 := .var 3
  let f : Pattern 6 := .var 2
  let a : Pattern 6 := .var 1
  let t : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (asFact f a)
    (.need (node z (fork a (fork a g)) c t)
    (.head (node z (fork a g) c (fork (leaf 33) (fork g (fork c (fork f t)))))))))))))

def emptyFacts : Program :=
  .head (pack (leaf 0) (leaf 0))

def moreFacts : Program :=
  let f : Pattern 4 := .var 3
  let a : Pattern 4 := .var 2
  let l : Pattern 4 := .var 1
  let d : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (asFact f a)
    (.need (pack l d)
    (.head (pack (fork f l) (fork a d))))))))

def factR : Program :=
  let m : Pattern 11 := .var 10
  let n : Pattern 11 := .var 9
  let h : Pattern 11 := .var 8
  let p : Pattern 11 := .var 7
  let u : Pattern 11 := .var 6
  let g : Pattern 11 := .var 5
  let f : Pattern 11 := .var 4
  let a : Pattern 11 := .var 3
  let e : Pattern 11 := .var 2
  let t : Pattern 11 := .var 1
  let k : Pattern 11 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (termsOf n h k)
    (.need (asFact f a)
    (.need (entails n u k (leaf 0) f e)
    (.need (node (key m n h p u) g oneCode t)
    (.head (node (key m n h p u) g a (fork (leaf 31) (fork g (fork f (fork e t))))))))))))))))))))

def facts : Program :=
  let m : Pattern 11 := .var 10
  let n : Pattern 11 := .var 9
  let h : Pattern 11 := .var 8
  let p : Pattern 11 := .var 7
  let u : Pattern 11 := .var 6
  let l : Pattern 11 := .var 5
  let f : Pattern 11 := .var 4
  let a : Pattern 11 := .var 3
  let e : Pattern 11 := .var 2
  let d : Pattern 11 := .var 1
  let k : Pattern 11 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (termsOf n h k)
    (.need (asFact f a)
    (.need (pack l d)
    (.need (entails n u k l f e)
    (.head (node (key m n h p u) d a (fork (leaf 34) (fork l (fork f e)))))))))))))))))))

def absurdFacts : Program :=
  let m : Pattern 12 := .var 11
  let n : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let p : Pattern 12 := .var 8
  let u : Pattern 12 := .var 7
  let l : Pattern 12 := .var 6
  let g : Pattern 12 := .var 5
  let c : Pattern 12 := .var 4
  let e : Pattern 12 := .var 3
  let d : Pattern 12 := .var 2
  let b : Pattern 12 := .var 1
  let k : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (termsOf n h k)
    (.need (pack l d)
    (.need (merge d g b)
    (.need (conflict n u k l e)
    (.head (node (key m n h p u) b c (fork (leaf 35) (fork l (fork g (fork c e)))))))))))))))))))))

def rewrite : Program :=
  let m : Pattern 14 := .var 13
  let n : Pattern 14 := .var 12
  let h : Pattern 14 := .var 11
  let p : Pattern 14 := .var 10
  let u : Pattern 14 := .var 9
  let l : Pattern 14 := .var 8
  let g : Pattern 14 := .var 7
  let a : Pattern 14 := .var 6
  let c : Pattern 14 := .var 5
  let e : Pattern 14 := .var 4
  let t : Pattern 14 := .var 3
  let d : Pattern 14 := .var 2
  let b : Pattern 14 := .var 1
  let k : Pattern 14 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (termsOf n h k)
    (.need (pack l d)
    (.need (merge d g b)
    (.need (instances n u k p l a c e)
    (.need (node (key m n h p u) g a t)
    (.head (node (key m n h p u) b c (fork (leaf 36) (fork l (fork g (fork a (fork c (fork e t))))))))))))))))))))))))))

def program : Program :=
  (.alt (.alt (.alt (.alt (.alt identity
    unitR)
    (.alt unitL
    (.alt reorder
    tensorR)))
    (.alt (.alt tensorL
    (.alt lolliR
    lolliL))
    (.alt withR
    (.alt withL1
    withL2))))
    (.alt (.alt (.alt plusR1
    plusR2)
    (.alt plusL
    (.alt topR
    zeroL)))
    (.alt (.alt promote
    (.alt derelict
    weaken))
    (.alt contract
    (.alt allR
    allL)))))
    (.alt (.alt (.alt (.alt exR
    exL)
    (.alt allPredR
    (.alt allPredL
    exPredR)))
    (.alt (.alt exPredL
    (.alt blockR
    blockL))
    (.alt cut
    (.alt nilNames
    consNames))))
    (.alt (.alt (.alt hide
    asEq)
    (.alt asFresh
    (.alt factL
    contractFact)))
    (.alt (.alt emptyFacts
    (.alt moreFacts
    factR))
    (.alt facts
    (.alt absurdFacts
    rewrite))))))

structure Laws (P : X -> Prop) : Prop where
  identity : forall z a, P (node z (fork a (leaf 0)) a (fork (leaf 1) a))
  unitR : forall z, P (node z (leaf 0) oneCode (leaf 0))
  unitL : forall z g a t, P (node z g a t) -> P (node z (fork oneCode g) a (fork (leaf 3) (fork g (fork a t))))
  reorder : forall z g d w a t, P (permute g d w) -> P (node z g a t) -> P (node z d a (fork (leaf 2) (fork g (fork d (fork a (fork w t))))))
  tensorR : forall z g a t d b u k, P (node z g a t) -> P (node z d b u) -> P (merge g d k) -> P (node z k (binary 2 a b) (fork (leaf 4) (fork g (fork d (fork a (fork b (fork t u)))))))
  tensorL : forall z a b g c t, P (node z (fork a (fork b g)) c t) -> P (node z (fork (binary 2 a b) g) c (fork (leaf 5) (fork g (fork a (fork b (fork c t))))))
  lolliR : forall z a g b t, P (node z (fork a g) b t) -> P (node z g (binary 3 a b) (fork (leaf 6) (fork g (fork a (fork b t)))))
  lolliL : forall z g a t b d c u k, P (node z g a t) -> P (node z (fork b d) c u) -> P (merge g d k) -> P (node z (fork (binary 3 a b) k) c (fork (leaf 7) (fork g (fork d (fork a (fork b (fork c (fork t u))))))))
  withR : forall z g a t b u, P (node z g a t) -> P (node z g b u) -> P (node z g (binary 4 a b) (fork (leaf 8) (fork g (fork a (fork b (fork t u))))))
  withL1 : forall z a g c t b, P (node z (fork a g) c t) -> P (node z (fork (binary 4 a b) g) c (fork (leaf 9) (fork g (fork a (fork b (fork c t))))))
  withL2 : forall z b g c t a, P (node z (fork b g) c t) -> P (node z (fork (binary 4 a b) g) c (fork (leaf 10) (fork g (fork a (fork b (fork c t))))))
  plusR1 : forall z g a t b, P (node z g a t) -> P (node z g (binary 5 a b) (fork (leaf 11) (fork g (fork a (fork b t)))))
  plusR2 : forall z g b t a, P (node z g b t) -> P (node z g (binary 5 a b) (fork (leaf 12) (fork g (fork a (fork b t)))))
  plusL : forall z a g c t b u, P (node z (fork a g) c t) -> P (node z (fork b g) c u) -> P (node z (fork (binary 5 a b) g) c (fork (leaf 13) (fork g (fork a (fork b (fork c (fork t u)))))))
  topR : forall z g, P (node z g topCode (fork (leaf 14) g))
  zeroL : forall z g c, P (node z (fork zeroCode g) c (fork (leaf 15) (fork g c)))
  promote : forall z g a t, P (reusable g) -> P (node z g a t) -> P (node z g (boxed a) (fork (leaf 16) (fork g (fork a t))))
  derelict : forall z a g c t, P (node z (fork a g) c t) -> P (node z (fork (boxed a) g) c (fork (leaf 17) (fork g (fork a (fork c t)))))
  weaken : forall z g c t a, P (node z g c t) -> P (node z (fork (boxed a) g) c (fork (leaf 18) (fork g (fork a (fork c t)))))
  contract : forall z a g c t, P (node z (fork (boxed a) (fork (boxed a) g)) c t) -> P (node z (fork (boxed a) g) c (fork (leaf 19) (fork g (fork a (fork c t)))))
  allR : forall m n h p u s g a d t, P (compute (listAction (terms Action.shift) g) d) -> P (node (key m n (Mixed.decl 1 u s h) p (fork s u)) d a t) -> P (node (key m n h p u) g (binary 7 s a) (fork (leaf 20) (fork s (fork g (fork a t)))))
  allL : forall m n h p u s g a c x b t, P (typed u s x) -> P (compute (act (terms (Action.single x)) a) b) -> P (node (key m n h p u) (fork b g) c t) -> P (node (key m n h p u) (fork (binary 7 s a) g) c (fork (leaf 21) (fork s (fork g (fork a (fork c (fork x t)))))))
  exR : forall m n h p u s g a x b t, P (typed u s x) -> P (compute (act (terms (Action.single x)) a) b) -> P (node (key m n h p u) g b t) -> P (node (key m n h p u) g (binary 8 s a) (fork (leaf 22) (fork s (fork g (fork a (fork x t))))))
  exL : forall m n h p u s g a c d b t, P (compute (listAction (terms Action.shift) g) d) -> P (compute (act (terms Action.shift) c) b) -> P (node (key m n (Mixed.decl 1 u s h) p (fork s u)) (fork a d) b t) -> P (node (key m n h p u) (fork (binary 8 s a) g) c (fork (leaf 23) (fork s (fork g (fork a (fork c t))))))
  allPredR : forall m n h p u s g a d t, P (compute (listAction (slots Action.shift) g) d) -> P (node (key m n (Mixed.decl 3 p s h) (fork s p) u) d a t) -> P (node (key m n h p u) g (binary 10 s a) (fork (leaf 24) (fork s (fork g (fork a t)))))
  allPredL : forall m n h p u s g a c x b t v, P (merge s u v) -> P (formed n p v x) -> P (compute (act (singleton x) a) b) -> P (node (key m n h p u) (fork b g) c t) -> P (node (key m n h p u) (fork (binary 10 s a) g) c (fork (leaf 25) (fork s (fork g (fork a (fork c (fork x t)))))))
  exPredR : forall m n h p u s g a x b t v, P (merge s u v) -> P (formed n p v x) -> P (compute (act (singleton x) a) b) -> P (node (key m n h p u) g b t) -> P (node (key m n h p u) g (binary 11 s a) (fork (leaf 26) (fork s (fork g (fork a (fork x t))))))
  exPredL : forall m n h p u s g a c d b t, P (compute (listAction (slots Action.shift) g) d) -> P (compute (act (slots Action.shift) c) b) -> P (node (key m n (Mixed.decl 3 p s h) (fork s p) u) (fork a d) b t) -> P (node (key m n h p u) (fork (binary 11 s a) g) c (fork (leaf 27) (fork s (fork g (fork a (fork c t))))))
  blockR : forall m n h p u s xs g a t ys k d l, P (allowed n s) -> P (formedList n p (fork s u) xs) -> P (bindNames s xs ys) -> P (merge ys g k) -> P (compute (listAction (terms Action.shift) g) d) -> P (merge xs d l) -> P (node (key m n (Mixed.decl 2 u s h) p (fork s u)) l a t) -> P (node (key m n h p u) k (binary 9 s a) (fork (leaf 28) (fork s (fork xs (fork g (fork a t))))))
  blockL : forall m n h p u s xs g c t ys k d l b, P (allowed n s) -> P (formedList n p (fork s u) xs) -> P (bindNames s xs ys) -> P (merge ys g k) -> P (compute (listAction (terms Action.shift) g) d) -> P (merge xs d l) -> P (compute (act (terms Action.shift) c) b) -> P (node (key m n (Mixed.decl 2 u s h) p (fork s u)) l b t) -> P (node (key m n h p u) k c (fork (leaf 29) (fork s (fork xs (fork g (fork c t))))))
  cut : forall n h p u g d a c t v k, P (formed n p u a) -> P (merge g d k) -> P (node (key (leaf 1) n h p u) g a t) -> P (node (key (leaf 1) n h p u) (fork a d) c v) -> P (node (key (leaf 1) n h p u) k c (fork (leaf 30) (fork g (fork d (fork a (fork c (fork t v)))))))
  nilNames : forall s, P (bindNames s (leaf 0) (leaf 0))
  consNames : forall s a g d, P (bindNames s g d) -> P (bindNames s (fork a g) (fork (binary 9 s a) d))
  hide : forall m n h p u g a t, P (validHistory n h p u) -> P (formedList n p u g) -> P (formed n p u a) -> P (node (key m n h p u) g a t) -> P (derivable (key m n h p u) g a)
  asEq : forall x, P (asFact (fork (leaf 0) x) (pureTest 1 x))
  asFresh : forall x, P (asFact (fork (leaf 1) x) (pureTest 2 x))
  factL : forall z g c f a t, P (asFact f a) -> P (node z g c t) -> P (node z (fork a g) c (fork (leaf 32) (fork g (fork c (fork f t)))))
  contractFact : forall z g c f a t, P (asFact f a) -> P (node z (fork a (fork a g)) c t) -> P (node z (fork a g) c (fork (leaf 33) (fork g (fork c (fork f t)))))
  emptyFacts : P (pack (leaf 0) (leaf 0))
  moreFacts : forall f a l d, P (asFact f a) -> P (pack l d) -> P (pack (fork f l) (fork a d))
  factR : forall m n h p u g f a e t k, P (termsOf n h k) -> P (asFact f a) -> P (entails n u k (leaf 0) f e) -> P (node (key m n h p u) g oneCode t) -> P (node (key m n h p u) g a (fork (leaf 31) (fork g (fork f (fork e t)))))
  facts : forall m n h p u l f a e d k, P (termsOf n h k) -> P (asFact f a) -> P (pack l d) -> P (entails n u k l f e) -> P (node (key m n h p u) d a (fork (leaf 34) (fork l (fork f e))))
  absurdFacts : forall m n h p u l g c e d b k, P (termsOf n h k) -> P (pack l d) -> P (merge d g b) -> P (conflict n u k l e) -> P (node (key m n h p u) b c (fork (leaf 35) (fork l (fork g (fork c e)))))
  rewrite : forall m n h p u l g a c e t d b k, P (termsOf n h k) -> P (pack l d) -> P (merge d g b) -> P (instances n u k p l a c e) -> P (node (key m n h p u) g a t) -> P (node (key m n h p u) b c (fork (leaf 36) (fork l (fork g (fork a (fork c (fork e t)))))))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  . intro h
    exact {
      identity := h.1.1.1.1.1
      unitR := h.1.1.1.1.2
      unitL := h.1.1.1.2.1
      reorder := h.1.1.1.2.2.1
      tensorR := h.1.1.1.2.2.2
      tensorL := h.1.1.2.1.1
      lolliR := h.1.1.2.1.2.1
      lolliL := h.1.1.2.1.2.2
      withR := h.1.1.2.2.1
      withL1 := h.1.1.2.2.2.1
      withL2 := h.1.1.2.2.2.2
      plusR1 := h.1.2.1.1.1
      plusR2 := h.1.2.1.1.2
      plusL := h.1.2.1.2.1
      topR := h.1.2.1.2.2.1
      zeroL := h.1.2.1.2.2.2
      promote := h.1.2.2.1.1
      derelict := h.1.2.2.1.2.1
      weaken := h.1.2.2.1.2.2
      contract := h.1.2.2.2.1
      allR := h.1.2.2.2.2.1
      allL := h.1.2.2.2.2.2
      exR := h.2.1.1.1.1
      exL := h.2.1.1.1.2
      allPredR := h.2.1.1.2.1
      allPredL := h.2.1.1.2.2.1
      exPredR := h.2.1.1.2.2.2
      exPredL := h.2.1.2.1.1
      blockR := h.2.1.2.1.2.1
      blockL := h.2.1.2.1.2.2
      cut := h.2.1.2.2.1
      nilNames := h.2.1.2.2.2.1
      consNames := h.2.1.2.2.2.2
      hide := h.2.2.1.1.1
      asEq := h.2.2.1.1.2
      asFresh := h.2.2.1.2.1
      factL := h.2.2.1.2.2.1
      contractFact := h.2.2.1.2.2.2
      emptyFacts := h.2.2.2.1.1
      moreFacts := h.2.2.2.1.2.1
      factR := h.2.2.2.1.2.2
      facts := h.2.2.2.2.1
      absurdFacts := h.2.2.2.2.2.1
      rewrite := h.2.2.2.2.2.2 }
  . intro h
    exact (And.intro (And.intro (And.intro (And.intro (And.intro h.identity
    h.unitR)
    (And.intro h.unitL
    (And.intro h.reorder
    h.tensorR)))
    (And.intro (And.intro h.tensorL
    (And.intro h.lolliR
    h.lolliL))
    (And.intro h.withR
    (And.intro h.withL1
    h.withL2))))
    (And.intro (And.intro (And.intro h.plusR1
    h.plusR2)
    (And.intro h.plusL
    (And.intro h.topR
    h.zeroL)))
    (And.intro (And.intro h.promote
    (And.intro h.derelict
    h.weaken))
    (And.intro h.contract
    (And.intro h.allR
    h.allL)))))
    (And.intro (And.intro (And.intro (And.intro h.exR
    h.exL)
    (And.intro h.allPredR
    (And.intro h.allPredL
    h.exPredR)))
    (And.intro (And.intro h.exPredL
    (And.intro h.blockR
    h.blockL))
    (And.intro h.cut
    (And.intro h.nilNames
    h.consNames))))
    (And.intro (And.intro (And.intro h.hide
    h.asEq)
    (And.intro h.asFresh
    (And.intro h.factL
    h.contractFact)))
    (And.intro (And.intro h.emptyFacts
    (And.intro h.moreFacts
    h.factR))
    (And.intro h.facts
    (And.intro h.absurdFacts
    h.rewrite))))))

end Local

def program : Program :=
  .alt (namespaceAt 0 Basics.program) (.alt (namespaceAt 1 Formulas.program)
    (.alt (namespaceAt 2 Traversal.program) (.alt (namespaceAt 3 Mixed.program)
      (.alt (namespaceAt 8 Rewriting.program) Local.program))))

variable (s : Terms.SignatureData)

inductive Input : Bits -> Prop where
  | syntaxFact {x} : Formulas.facts s x -> Input (mark 1 x)
  | arity {x} : Mixed.facts s.arity x -> Input (mark 3 x)

  | equality {x} : Rewriting.Input s x -> Input (mark 8 x)

abbrev Query := Holds program (Input s)

inductive Wrap (t : Bits) : Bits -> Bits -> Prop where
  | nil : Wrap t (leaf 0) (leaf 0)
  | cons {x g d} : Wrap t g d -> Wrap t (fork x g) (fork (binary 9 t x) d)

inductive AsFact : Bits -> Bits -> Prop where
  | equal (x : Bits) : AsFact (fork (leaf 0) x) (pureTest 1 x)
  | fresh (x : Bits) : AsFact (fork (leaf 1) x) (pureTest 2 x)

inductive Packed : Bits -> Bits -> Prop where
  | nil : Packed (leaf 0) (leaf 0)
  | cons {f a l d} : AsFact f a -> Packed l d -> Packed (fork f l) (fork a d)

inductive Check (sig : Terms.SignatureData) : Bits -> Bits -> Bits -> Bits -> Prop where
  | identity {z} (a : Bits) :
    Check sig z (fork a (leaf 0)) a (fork (leaf 1) a)
  | unitR {z} :
    Check sig z (leaf 0) oneCode (leaf 0)
  | unitL {z} (g a t : Bits) :
    Check sig z g a t ->
    Check sig z (fork oneCode g) a (fork (leaf 3) (fork g (fork a t)))
  | reorder {z} (g d w a t : Bits) :
    Basics.Exchange g d w ->
    Check sig z g a t ->
    Check sig z d a (fork (leaf 2) (fork g (fork d (fork a (fork w t)))))
  | tensorR {z} (g a t d b u k : Bits) :
    Check sig z g a t ->
    Check sig z d b u ->
    Basics.Join g d k ->
    Check sig z k (binary 2 a b) (fork (leaf 4) (fork g (fork d (fork a (fork b (fork t u))))))
  | tensorL {z} (a b g c t : Bits) :
    Check sig z (fork a (fork b g)) c t ->
    Check sig z (fork (binary 2 a b) g) c (fork (leaf 5) (fork g (fork a (fork b (fork c t)))))
  | lolliR {z} (a g b t : Bits) :
    Check sig z (fork a g) b t ->
    Check sig z g (binary 3 a b) (fork (leaf 6) (fork g (fork a (fork b t))))
  | lolliL {z} (g a t b d c u k : Bits) :
    Check sig z g a t ->
    Check sig z (fork b d) c u ->
    Basics.Join g d k ->
    Check sig z (fork (binary 3 a b) k) c (fork (leaf 7) (fork g (fork d (fork a (fork b (fork c (fork t u)))))))
  | withR {z} (g a t b u : Bits) :
    Check sig z g a t ->
    Check sig z g b u ->
    Check sig z g (binary 4 a b) (fork (leaf 8) (fork g (fork a (fork b (fork t u)))))
  | withL1 {z} (a g c t b : Bits) :
    Check sig z (fork a g) c t ->
    Check sig z (fork (binary 4 a b) g) c (fork (leaf 9) (fork g (fork a (fork b (fork c t)))))
  | withL2 {z} (b g c t a : Bits) :
    Check sig z (fork b g) c t ->
    Check sig z (fork (binary 4 a b) g) c (fork (leaf 10) (fork g (fork a (fork b (fork c t)))))
  | plusR1 {z} (g a t b : Bits) :
    Check sig z g a t ->
    Check sig z g (binary 5 a b) (fork (leaf 11) (fork g (fork a (fork b t))))
  | plusR2 {z} (g b t a : Bits) :
    Check sig z g b t ->
    Check sig z g (binary 5 a b) (fork (leaf 12) (fork g (fork a (fork b t))))
  | plusL {z} (a g c t b u : Bits) :
    Check sig z (fork a g) c t ->
    Check sig z (fork b g) c u ->
    Check sig z (fork (binary 5 a b) g) c (fork (leaf 13) (fork g (fork a (fork b (fork c (fork t u))))))
  | topR {z} (g : Bits) :
    Check sig z g topCode (fork (leaf 14) g)
  | zeroL {z} (g c : Bits) :
    Check sig z (fork zeroCode g) c (fork (leaf 15) (fork g c))
  | promote {z} (g a t : Bits) :
    Reuse g ->
    Check sig z g a t ->
    Check sig z g (boxed a) (fork (leaf 16) (fork g (fork a t)))
  | derelict {z} (a g c t : Bits) :
    Check sig z (fork a g) c t ->
    Check sig z (fork (boxed a) g) c (fork (leaf 17) (fork g (fork a (fork c t))))
  | weaken {z} (g c t a : Bits) :
    Check sig z g c t ->
    Check sig z (fork (boxed a) g) c (fork (leaf 18) (fork g (fork a (fork c t))))
  | contract {z} (a g c t : Bits) :
    Check sig z (fork (boxed a) (fork (boxed a) g)) c t ->
    Check sig z (fork (boxed a) g) c (fork (leaf 19) (fork g (fork a (fork c t))))
  | allR (m n h p u s g a d t : Bits) :
    Traversal.Eval (listAction (terms Action.shift) g) d ->
    Check sig (key m n (Mixed.decl 1 u s h) p (fork s u)) d a t ->
    Check sig (key m n h p u) g (binary 7 s a) (fork (leaf 20) (fork s (fork g (fork a t))))
  | allL (m n h p u s g a c x b t : Bits) :
    Formulas.Query sig (Formulas.termTest u s x) ->
    Traversal.Eval (act (terms (Action.single x)) a) b ->
    Check sig (key m n h p u) (fork b g) c t ->
    Check sig (key m n h p u) (fork (binary 7 s a) g) c (fork (leaf 21) (fork s (fork g (fork a (fork c (fork x t))))))
  | exR (m n h p u s g a x b t : Bits) :
    Formulas.Query sig (Formulas.termTest u s x) ->
    Traversal.Eval (act (terms (Action.single x)) a) b ->
    Check sig (key m n h p u) g b t ->
    Check sig (key m n h p u) g (binary 8 s a) (fork (leaf 22) (fork s (fork g (fork a (fork x t)))))
  | exL (m n h p u s g a c d b t : Bits) :
    Traversal.Eval (listAction (terms Action.shift) g) d ->
    Traversal.Eval (act (terms Action.shift) c) b ->
    Check sig (key m n (Mixed.decl 1 u s h) p (fork s u)) (fork a d) b t ->
    Check sig (key m n h p u) (fork (binary 8 s a) g) c (fork (leaf 23) (fork s (fork g (fork a (fork c t)))))
  | allPredR (m n h p u s g a d t : Bits) :
    Traversal.Eval (listAction (slots Action.shift) g) d ->
    Check sig (key m n (Mixed.decl 3 p s h) (fork s p) u) d a t ->
    Check sig (key m n h p u) g (binary 10 s a) (fork (leaf 24) (fork s (fork g (fork a t))))
  | allPredL (m n h p u s g a c x b t v : Bits) :
    Basics.Join s u v ->
    Formulas.Query sig (Formulas.form n p v x) ->
    Traversal.Eval (act (singleton x) a) b ->
    Check sig (key m n h p u) (fork b g) c t ->
    Check sig (key m n h p u) (fork (binary 10 s a) g) c (fork (leaf 25) (fork s (fork g (fork a (fork c (fork x t))))))
  | exPredR (m n h p u s g a x b t v : Bits) :
    Basics.Join s u v ->
    Formulas.Query sig (Formulas.form n p v x) ->
    Traversal.Eval (act (singleton x) a) b ->
    Check sig (key m n h p u) g b t ->
    Check sig (key m n h p u) g (binary 11 s a) (fork (leaf 26) (fork s (fork g (fork a (fork x t)))))
  | exPredL (m n h p u s g a c d b t : Bits) :
    Traversal.Eval (listAction (slots Action.shift) g) d ->
    Traversal.Eval (act (slots Action.shift) c) b ->
    Check sig (key m n (Mixed.decl 3 p s h) (fork s p) u) (fork a d) b t ->
    Check sig (key m n h p u) (fork (binary 11 s a) g) c (fork (leaf 27) (fork s (fork g (fork a (fork c t)))))
  | blockR (m n h p u s xs g a t ys k d l : Bits) :
    Mixed.Proved sig.arity (Mixed.allowed n s) ->
    Formulas.Query sig (Formulas.context n p (fork s u) xs) ->
    Wrap s xs ys ->
    Basics.Join ys g k ->
    Traversal.Eval (listAction (terms Action.shift) g) d ->
    Basics.Join xs d l ->
    Check sig (key m n (Mixed.decl 2 u s h) p (fork s u)) l a t ->
    Check sig (key m n h p u) k (binary 9 s a) (fork (leaf 28) (fork s (fork xs (fork g (fork a t)))))
  | blockL (m n h p u s xs g c t ys k d l b : Bits) :
    Mixed.Proved sig.arity (Mixed.allowed n s) ->
    Formulas.Query sig (Formulas.context n p (fork s u) xs) ->
    Wrap s xs ys ->
    Basics.Join ys g k ->
    Traversal.Eval (listAction (terms Action.shift) g) d ->
    Basics.Join xs d l ->
    Traversal.Eval (act (terms Action.shift) c) b ->
    Check sig (key m n (Mixed.decl 2 u s h) p (fork s u)) l b t ->
    Check sig (key m n h p u) k c (fork (leaf 29) (fork s (fork xs (fork g (fork c t)))))
  | cut (n h p u g d a c t v k : Bits) :
    Formulas.Query sig (Formulas.form n p u a) ->
    Basics.Join g d k ->
    Check sig (key (leaf 1) n h p u) g a t ->
    Check sig (key (leaf 1) n h p u) (fork a d) c v ->
    Check sig (key (leaf 1) n h p u) k c (fork (leaf 30) (fork g (fork d (fork a (fork c (fork t v))))))
  | factL {z} (g c f a t : Bits) : AsFact f a -> Check sig z g c t ->
    Check sig z (fork a g) c (fork (leaf 32) (fork g (fork c (fork f t))))
  | contractFact {z} (g c f a t : Bits) : AsFact f a -> Check sig z (fork a (fork a g)) c t ->
    Check sig z (fork a g) c (fork (leaf 33) (fork g (fork c (fork f t))))

  | factR (m n h p u g f a e t k : Bits) :
    Freshness.Erasure n h k ->
    AsFact f a ->
    Evidence.Proof sig n u k (leaf 0) f e ->
    Check sig (key m n h p u) g oneCode t ->
    Check sig (key m n h p u) g a (fork (leaf 31) (fork g (fork f (fork e t))))
  | facts (m n h p u l f a e d k : Bits) :
    Freshness.Erasure n h k ->
    AsFact f a ->
    Packed l d ->
    Evidence.Proof sig n u k l f e ->
    Check sig (key m n h p u) d a (fork (leaf 34) (fork l (fork f e)))
  | absurdFacts (m n h p u l g c e d b k : Bits) :
    Freshness.Erasure n h k ->
    Packed l d ->
    Basics.Join d g b ->
    Evidence.Conflict sig n u k l e ->
    Check sig (key m n h p u) b c (fork (leaf 35) (fork l (fork g (fork c e))))
  | rewrite (m n h p u l g a c e t d b k : Bits) :
    Freshness.Erasure n h k ->
    Packed l d ->
    Basics.Join d g b ->
    Rewriting.Instance sig n u k p l a c e ->
    Check sig (key m n h p u) g a t ->
    Check sig (key m n h p u) b c (fork (leaf 36) (fork l (fork g (fork a (fork c (fork e t))))))

inductive Hidden (sig : Terms.SignatureData) : Bits -> Bits -> Bits -> Prop where
  | intro {m n h p u g a t} :
    Mixed.Proved sig.arity (Mixed.history n h p u) ->
    Formulas.Query sig (Formulas.context n p u g) ->
    Formulas.Query sig (Formulas.form n p u a) ->
    Check sig (key m n h p u) g a t ->
    Hidden sig (key m n h p u) g a

def meaning : Bits -> Prop
  | .pair i x => match count i, x with
    | 0, z => Basics.meaning z
    | 1, z => Formulas.Query s z
    | 2, z => Reach Traversal.program z
    | 3, z => Mixed.Proved s.arity z
    | 4, .pair t (.pair g d) => Wrap t g d
    | 5, .pair z (.pair g (.pair a t)) => Check s z g a t
    | 6, .pair z (.pair g a) => Hidden s z g a
    | 7, .pair f a => AsFact f a
    | 8, x => Rewriting.meaning s x
    | 9, .pair l d => Packed l d
    | _, _ => False
  | _ => False

theorem closed : Closed program (meaning s) := by
  refine .intro ((scoped_iff _ _ _).mpr Basics.closed) (.intro
    ((scoped_iff _ _ _).mpr (Theory.rules _ _)) (.intro
    ((scoped_iff _ _ _).mpr (groundRules Traversal.program .free (V := []) [])) (.intro
    ((scoped_iff _ _ _).mpr (Theory.rules _ _)) (.intro
    ((scoped_iff _ _ _).mpr (Rewriting.closed s)) ((Local.laws_iff _).mpr ?_)))))
  exact {
    identity _ a :=
      Check.identity a
    unitR _ :=
      Check.unitR
    unitL _ g a t q0 :=
      Check.unitL g a t q0
    reorder _ g d w a t q0 q1 :=
      Check.reorder g d w a t q0 q1
    tensorR _ g a t d b u k q0 q1 q2 :=
      Check.tensorR g a t d b u k q0 q1 q2
    tensorL _ a b g c t q0 :=
      Check.tensorL a b g c t q0
    lolliR _ a g b t q0 :=
      Check.lolliR a g b t q0
    lolliL _ g a t b d c u k q0 q1 q2 :=
      Check.lolliL g a t b d c u k q0 q1 q2
    withR _ g a t b u q0 q1 :=
      Check.withR g a t b u q0 q1
    withL1 _ a g c t b q0 :=
      Check.withL1 a g c t b q0
    withL2 _ b g c t a q0 :=
      Check.withL2 b g c t a q0
    plusR1 _ g a t b q0 :=
      Check.plusR1 g a t b q0
    plusR2 _ g b t a q0 :=
      Check.plusR2 g b t a q0
    plusL _ a g c t b u q0 q1 :=
      Check.plusL a g c t b u q0 q1
    topR _ g :=
      Check.topR g
    zeroL _ g c :=
      Check.zeroL g c
    promote _ g a t q0 q1 :=
      Check.promote g a t q0 q1
    derelict _ a g c t q0 :=
      Check.derelict a g c t q0
    weaken _ g c t a q0 :=
      Check.weaken g c t a q0
    contract _ a g c t q0 :=
      Check.contract a g c t q0
    allR m n h p u s g a d t q0 q1 :=
      Check.allR m n h p u s g a d t (Traversal.eval_iff.mp q0) q1
    allL m n h p u s g a c x b t q0 q1 q2 :=
      Check.allL m n h p u s g a c x b t q0 (Traversal.eval_iff.mp q1) q2
    exR m n h p u s g a x b t q0 q1 q2 :=
      Check.exR m n h p u s g a x b t q0 (Traversal.eval_iff.mp q1) q2
    exL m n h p u s g a c d b t q0 q1 q2 :=
      Check.exL m n h p u s g a c d b t (Traversal.eval_iff.mp q0) (Traversal.eval_iff.mp q1) q2
    allPredR m n h p u s g a d t q0 q1 :=
      Check.allPredR m n h p u s g a d t (Traversal.eval_iff.mp q0) q1
    allPredL m n h p u s g a c x b t v q0 q1 q2 q3 :=
      Check.allPredL m n h p u s g a c x b t v q0 q1 (Traversal.eval_iff.mp q2) q3
    exPredR m n h p u s g a x b t v q0 q1 q2 q3 :=
      Check.exPredR m n h p u s g a x b t v q0 q1 (Traversal.eval_iff.mp q2) q3
    exPredL m n h p u s g a c d b t q0 q1 q2 :=
      Check.exPredL m n h p u s g a c d b t (Traversal.eval_iff.mp q0) (Traversal.eval_iff.mp q1) q2
    blockR m n h p u s xs g a t ys k d l q0 q1 q2 q3 q4 q5 q6 :=
      Check.blockR m n h p u s xs g a t ys k d l q0 q1 q2 q3 (Traversal.eval_iff.mp q4) q5 q6
    blockL m n h p u s xs g c t ys k d l b q0 q1 q2 q3 q4 q5 q6 q7 :=
      Check.blockL m n h p u s xs g c t ys k d l b q0 q1 q2 q3 (Traversal.eval_iff.mp q4) q5 (Traversal.eval_iff.mp q6) q7
    cut n h p u g d a c t v k q0 q1 q2 q3 :=
      Check.cut n h p u g d a c t v k q0 q1 q2 q3
    nilNames _ :=
      Wrap.nil
    consNames _ _ _ _ q0 :=
      Wrap.cons q0
    hide _ _ _ _ _ _ _ _ q0 q1 q2 q3 :=
      Hidden.intro q0 q1 q2 q3
    asEq := AsFact.equal
    asFresh := AsFact.fresh
    factL _ g c f a t := Check.factL g c f a t
    contractFact _ g c f a t := Check.contractFact g c f a t
    emptyFacts := Packed.nil
    moreFacts _ _ _ _ := Packed.cons
    factR m n h p u g f a e t k r0 r1 r2 r3 :=
      Check.factR m n h p u g f a e t k (Freshness.erase_iff.mp r0) r1 r2 r3
    facts m n h p u l f a e d k r0 r1 r2 r3 :=
      Check.facts m n h p u l f a e d k (Freshness.erase_iff.mp r0) r1 r2 r3
    absurdFacts m n h p u l g c e d b k r0 r1 r2 r3 :=
      Check.absurdFacts m n h p u l g c e d b k (Freshness.erase_iff.mp r0) r1 r2 r3
    rewrite m n h p u l g a c e t d b k r0 r1 r2 r3 r4 :=
      Check.rewrite m n h p u l g a c e t d b k (Freshness.erase_iff.mp r0) r1 r2 r3 r4 }

theorem inputs {x : Bits} (h : Input s x) : meaning s x := by
  cases h with
  | syntaxFact h => exact useEquation h
  | arity h => exact useEquation h
  | equality h => exact Rewriting.inputs s h

theorem rules : Local.Laws (Query s) :=
  (Local.laws_iff _).mp (Theory.rules program (Input s)).2.2.2.2.2

variable {s} {x z g a t : Bits}

theorem basic (h : Basics.Holds x) : Query s (mark 0 x) :=
  (exact_iff _ _ _).mp h _ ((scoped_iff _ _ _).mp (Theory.rules program (Input s)).1)

theorem formation (h : Formulas.Query s x) : Query s (mark 1 x) :=
  Theory.lift 1 ((scoped_iff _ _ _).mp (Theory.rules program (Input s)).2.1)
    (fun _ p => .syntaxFact p) h

theorem computation (h : Traversal.Eval x t) : Query s (compute x t) :=
  (exact_iff _ _ _).mp (Traversal.eval_iff.mpr h) _
    ((scoped_iff _ _ _).mp (Theory.rules program (Input s)).2.2.1)

theorem mixed (h : Mixed.Proved s.arity x) : Query s (mark 3 x) :=
  Theory.lift 3 ((scoped_iff _ _ _).mp (Theory.rules program (Input s)).2.2.2.1)
    (fun _ p => .arity p) h

theorem wrapProof (h : Wrap x g t) : Query s (bindNames x g t) := by
  induction h with
  | nil => exact (rules s).nilNames _
  | cons _ ih => exact (rules s).consNames _ _ _ _ ih

theorem asFactProof {f a : Bits} (ok : AsFact f a) : Query s (asFact f a) := by
  cases ok with
  | equal x => exact (rules s).asEq x
  | fresh x => exact (rules s).asFresh x

theorem packedProof {l d : Bits} (p : Packed l d) : Query s (pack l d) := by
  induction p with
  | nil => exact (rules s).emptyFacts
  | cons m _ ih => exact (rules s).moreFacts _ _ _ _ (asFactProof m) ih

theorem equality (h : Rewriting.Query s x) : Query s (mark 8 x) :=
  Theory.lift 8 ((scoped_iff _ _ _).mp (Theory.rules program (Input s)).2.2.2.2.1)
    (fun _ h => .equality h) h

theorem pureProof (h : Evidence.Query s x) : Query s (mark 8 (mark 1 x)) :=
  equality (Rewriting.evidence h)

theorem eraseProof {n h k : Bits} (d : Freshness.Erasure n h k) : Query s (termsOf n h k) :=
  pureProof (Evidence.transport (Freshness.erase_iff.mpr d))

theorem check_iff : Query s (node z g a t) <-> Check s z g a t := by
  refine Iff.intro (fun h => holds_iff.mp h _ (closed s) (fun _ => inputs s)) ?_
  intro h
  have rl := rules s
  induction h with
  | identity a =>
    exact rl.identity _ a
  | unitR =>
    exact rl.unitR _
  | unitL g a t _ ih0 =>
    exact rl.unitL _ g a t ih0
  | reorder g d w a t r0 _ ih1 =>
    exact rl.reorder _ g d w a t (basic (Basics.exchange_iff.mpr r0)) ih1
  | tensorR g a t d b u k _ _ r2 ih0 ih1 =>
    exact rl.tensorR _ g a t d b u k ih0 ih1 (basic (Basics.joinProof r2))
  | tensorL a b g c t _ ih0 =>
    exact rl.tensorL _ a b g c t ih0
  | lolliR a g b t _ ih0 =>
    exact rl.lolliR _ a g b t ih0
  | lolliL g a t b d c u k _ _ r2 ih0 ih1 =>
    exact rl.lolliL _ g a t b d c u k ih0 ih1 (basic (Basics.joinProof r2))
  | withR g a t b u _ _ ih0 ih1 =>
    exact rl.withR _ g a t b u ih0 ih1
  | withL1 a g c t b _ ih0 =>
    exact rl.withL1 _ a g c t b ih0
  | withL2 b g c t a _ ih0 =>
    exact rl.withL2 _ b g c t a ih0
  | plusR1 g a t b _ ih0 =>
    exact rl.plusR1 _ g a t b ih0
  | plusR2 g b t a _ ih0 =>
    exact rl.plusR2 _ g b t a ih0
  | plusL a g c t b u _ _ ih0 ih1 =>
    exact rl.plusL _ a g c t b u ih0 ih1
  | topR g =>
    exact rl.topR _ g
  | zeroL g c =>
    exact rl.zeroL _ g c
  | promote g a t r0 _ ih1 =>
    exact rl.promote _ g a t (basic (Basics.shareProof r0)) ih1
  | derelict a g c t _ ih0 =>
    exact rl.derelict _ a g c t ih0
  | weaken g c t a _ ih0 =>
    exact rl.weaken _ g c t a ih0
  | contract a g c t _ ih0 =>
    exact rl.contract _ a g c t ih0
  | allR m n h p u s g a d t r0 _ ih1 =>
    exact rl.allR m n h p u s g a d t (computation r0) ih1
  | allL m n h p u s g a c x b t r0 r1 _ ih2 =>
    exact rl.allL m n h p u s g a c x b t (formation r0) (computation r1) ih2
  | exR m n h p u s g a x b t r0 r1 _ ih2 =>
    exact rl.exR m n h p u s g a x b t (formation r0) (computation r1) ih2
  | exL m n h p u s g a c d b t r0 r1 _ ih2 =>
    exact rl.exL m n h p u s g a c d b t (computation r0) (computation r1) ih2
  | allPredR m n h p u s g a d t r0 _ ih1 =>
    exact rl.allPredR m n h p u s g a d t (computation r0) ih1
  | allPredL m n h p u s g a c x b t v r0 r1 r2 _ ih3 =>
    exact rl.allPredL m n h p u s g a c x b t v (basic (Basics.joinProof r0)) (formation r1) (computation r2) ih3
  | exPredR m n h p u s g a x b t v r0 r1 r2 _ ih3 =>
    exact rl.exPredR m n h p u s g a x b t v (basic (Basics.joinProof r0)) (formation r1) (computation r2) ih3
  | exPredL m n h p u s g a c d b t r0 r1 _ ih2 =>
    exact rl.exPredL m n h p u s g a c d b t (computation r0) (computation r1) ih2
  | blockR m n h p u s xs g a t ys k d l r0 r1 r2 r3 r4 r5 _ ih6 =>
    exact rl.blockR m n h p u s xs g a t ys k d l (mixed r0) (formation r1) (wrapProof r2) (basic (Basics.joinProof r3)) (computation r4) (basic (Basics.joinProof r5)) ih6
  | blockL m n h p u s xs g c t ys k d l b r0 r1 r2 r3 r4 r5 r6 _ ih7 =>
    exact rl.blockL m n h p u s xs g c t ys k d l b (mixed r0) (formation r1) (wrapProof r2) (basic (Basics.joinProof r3)) (computation r4) (basic (Basics.joinProof r5)) (computation r6) ih7
  | cut n h p u g d a c t v k r0 r1 _ _ ih2 ih3 =>
    exact rl.cut n h p u g d a c t v k (formation r0) (basic (Basics.joinProof r1)) ih2 ih3
  | factL g c f a t p _ ih => exact rl.factL _ g c f a t (asFactProof p) ih
  | contractFact g c f a t p _ ih => exact rl.contractFact _ g c f a t (asFactProof p) ih
  | factR m n h p u g f a e t k r0 r1 r2 _ ih =>
    exact rl.factR m n h p u g f a e t k
      (eraseProof r0) (asFactProof r1) (pureProof (Evidence.proof_iff.mpr r2)) ih
  | facts m n h p u l f a e d k r0 r1 r2 r3 =>
    exact rl.facts m n h p u l f a e d k
      (eraseProof r0) (asFactProof r1) (packedProof r2) (pureProof (Evidence.proof_iff.mpr r3))
  | absurdFacts m n h p u l g c e d b k r0 r1 r2 r3 =>
    exact rl.absurdFacts m n h p u l g c e d b k
      (eraseProof r0) (packedProof r1) (basic (Basics.joinProof r2)) (pureProof (Evidence.conflict_iff.mpr r3))
  | rewrite m n h p u l g a c e t d b k r0 r1 r2 r3 _ ih =>
    exact rl.rewrite m n h p u l g a c e t d b k
      (eraseProof r0) (packedProof r1) (basic (Basics.joinProof r2)) (equality (Rewriting.instance_iff.mpr r3)) ih

theorem derivable_iff {m n h p u : Bits}
    (ok : Mixed.Proved s.arity (Mixed.history n h p u))
    (ctx : Formulas.Query s (Formulas.context n p u g))
    (goal : Formulas.Query s (Formulas.form n p u a)) :
    Query s (derivable (key m n h p u) g a) <-> exists t, Check s (key m n h p u) g a t := by
  constructor
  . intro d
    have r : Hidden s (key m n h p u) g a :=
      holds_iff.mp d _ (closed s) (fun _ => inputs s)
    cases r with | intro _ _ _ w => exact .intro _ w
  . intro r
    let .intro _ w := r
    exact (rules s).hide _ _ _ _ _ _ _ _ (mixed ok) (formation ctx) (formation goal)
      (check_iff.mpr w)

end Logic.Reasoning.Specification.Indexed.Sequents
