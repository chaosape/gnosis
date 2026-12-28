import Logic.Reasoning.Specification.Indexed.Action

/-! Substitution acts throughout the binding language. Term and predicate
binders lift different environments. Replacing a predicate under a term
binder first protects all its formals, then moves the captures. -/
namespace Logic.Reasoning.Specification.Indexed.Traversal

open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Action (many run lookup unitEnv under shift wrap)
open Terms (varCode)
open Lookup (up)

variable {X : Type} [Algebra X]
set_option maxHeartbeats 2000000

-- Three actions traverse the same formula grammar.
def terms (e : X) := mark 0 e
def slots (e : X) := mark 1 e
def replace (r : X) := mark 2 r
def original : X := mark 0 tip
def supplyOne (v r : X) := mark 1 (pair v r)
def raiseLabels (r : X) := mark 2 r
def moveCaptures (e r : X) := mark 3 (pair e r)

def legacy (e t : X) := mark 0 (pair e t)
def listAction (e ts : X) := mark 1 (pair e ts)
def act (e t : X) := mark 2 (pair e t)
def enterTerm (e : X) := mark 3 e
def enterPred (e : X) := mark 4 e
def formal (k i : X) := mark 5 (pair k i)
def select (r k i : X) := mark 6 (pair r (pair k i))
def unary (n : Nat) (x : X) := fork (leaf n) x
def binary (n : Nat) (x y : X) := unary n (fork x y)
def call (k i xs : X) := binary 1 k (fork i xs)
def names (p k bs i xs : X) := binary 14 p (fork k (fork bs (fork i xs)))
def fact (n : Nat) (a x y : X) := binary n a (fork x y)
def assumption (s t x y : X) := fact 2 s t (fork x y)
def singleton (v : X) := replace (supplyOne v original)

namespace Local

def atomClause : Program :=
  let e : Pattern 4 := .var 3
  let p : Pattern 4 := .var 2
  let ts : Pattern 4 := .var 1
  let us : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (mark 0 (pair (many e ts) (us))) (
    .head (mark 1 (pair (legacy e (binary 0 p ts)) (binary 0 p us))))))))

def equalClause : Program :=
  let e : Pattern 6 := .var 5
  let s : Pattern 6 := .var 4
  let x : Pattern 6 := .var 3
  let y : Pattern 6 := .var 2
  let u : Pattern 6 := .var 1
  let v : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (mark 0 (pair (run e x) (u))) (
    .need (mark 0 (pair (run e y) (v))) (
    .head (mark 1 (pair (legacy e (fact 1 s x y)) (fact 1 s u v)))))))))))

def freshClause : Program :=
  let e : Pattern 7 := .var 6
  let s : Pattern 7 := .var 5
  let t : Pattern 7 := .var 4
  let x : Pattern 7 := .var 3
  let y : Pattern 7 := .var 2
  let u : Pattern 7 := .var 1
  let v : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (mark 0 (pair (run e x) (u))) (
    .need (mark 0 (pair (run e y) (v))) (
    .head (mark 1 (pair (legacy e (assumption s t x y)) (assumption s t u v))))))))))))

def oldtensorClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy e a) (x))) (
    .need (mark 1 (pair (legacy e b) (y))) (
    .head (mark 1 (pair (legacy e (binary 3 a b)) (binary 3 x y))))))))))

def oldlolliClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy e a) (x))) (
    .need (mark 1 (pair (legacy e b) (y))) (
    .head (mark 1 (pair (legacy e (binary 4 a b)) (binary 4 x y))))))))))

def oldconjClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy e a) (x))) (
    .need (mark 1 (pair (legacy e b) (y))) (
    .head (mark 1 (pair (legacy e (binary 5 a b)) (binary 5 x y))))))))))

def oldplusClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy e a) (x))) (
    .need (mark 1 (pair (legacy e b) (y))) (
    .head (mark 1 (pair (legacy e (binary 6 a b)) (binary 6 x y))))))))))

def oldBangClause : Program :=
  let e : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let x : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (mark 1 (pair (legacy e a) (x))) (
    .head (mark 1 (pair (legacy e (unary 7 a)) (unary 7 x)))))))

def oldAllClause : Program :=
  let e : Pattern 4 := .var 3
  let s : Pattern 4 := .var 2
  let a : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy (under e) a) (x))) (
    .head (mark 1 (pair (legacy e (binary 8 s a)) (binary 8 s x))))))))

def oldExClause : Program :=
  let e : Pattern 4 := .var 3
  let s : Pattern 4 := .var 2
  let a : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy (under e) a) (x))) (
    .head (mark 1 (pair (legacy e (binary 9 s a)) (binary 9 s x))))))))

def oldNablaClause : Program :=
  let e : Pattern 4 := .var 3
  let s : Pattern 4 := .var 2
  let a : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (mark 1 (pair (legacy (under e) a) (x))) (
    .head (mark 1 (pair (legacy e (binary 10 s a)) (binary 10 s x))))))))

def oldOneClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (legacy e (leaf 11)) (leaf 11))))

def oldTopClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (legacy e (leaf 12)) (leaf 12))))

def oldZeroClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (legacy e (leaf 13)) (leaf 13))))

def muClause : Program :=
  let e : Pattern 7 := .var 6
  let p : Pattern 7 := .var 5
  let k : Pattern 7 := .var 4
  let bs : Pattern 7 := .var 3
  let i : Pattern 7 := .var 2
  let ts : Pattern 7 := .var 1
  let us : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (mark 0 (pair (many e ts) (us))) (
    .head (mark 1 (pair (legacy e (names p k bs i ts)) (names p k bs i us)))))))))))

def nilClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (listAction e (leaf 0)) (leaf 0))))

def consClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let d : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (act e a) (x))) (
    .need (mark 1 (pair (listAction e g) (d))) (
    .head (mark 1 (pair (listAction e (fork a g)) (fork x d))))))))))

def fixedTermClause : Program :=
  let e : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let b : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (mark 1 (pair (legacy e a) (b))) (
    .head (mark 1 (pair (act (terms e) (unary 0 a)) (unary 0 b)))))))

def fixedSlotClause : Program :=
  let e : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.head (mark 1 (pair (act (slots e) (unary 0 a)) (unary 0 a)))))

def fixedRepClause : Program :=
  let r : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.head (mark 1 (pair (act (replace r) (unary 0 a)) (unary 0 a)))))

def predTermClause : Program :=
  let e : Pattern 5 := .var 4
  let k : Pattern 5 := .var 3
  let i : Pattern 5 := .var 2
  let ts : Pattern 5 := .var 1
  let us : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 0 (pair (many e ts) (us))) (
    .head (mark 1 (pair (act (terms e) (call k i ts)) (call k i us)))))))))

def predSlotClause : Program :=
  let e : Pattern 5 := .var 4
  let k : Pattern 5 := .var 3
  let i : Pattern 5 := .var 2
  let ts : Pattern 5 := .var 1
  let j : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 0 (pair (lookup e i) (varCode j))) (
    .head (mark 1 (pair (act (slots e) (call k i ts)) (call k j ts)))))))))

def predRepClause : Program :=
  let r : Pattern 6 := .var 5
  let k : Pattern 6 := .var 4
  let i : Pattern 6 := .var 3
  let ts : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let y : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (select r k i) (x))) (
    .need (mark 1 (pair (act (terms (Action.append ts unitEnv)) x) (y))) (
    .head (mark 1 (pair (act (replace r) (call k i ts)) (y)))))))))))

def tensorClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (act e a) (x))) (
    .need (mark 1 (pair (act e b) (y))) (
    .head (mark 1 (pair (act e (binary 2 a b)) (binary 2 x y))))))))))

def lolliClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (act e a) (x))) (
    .need (mark 1 (pair (act e b) (y))) (
    .head (mark 1 (pair (act e (binary 3 a b)) (binary 3 x y))))))))))

def conjClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (act e a) (x))) (
    .need (mark 1 (pair (act e b) (y))) (
    .head (mark 1 (pair (act e (binary 4 a b)) (binary 4 x y))))))))))

def plusClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (act e a) (x))) (
    .need (mark 1 (pair (act e b) (y))) (
    .head (mark 1 (pair (act e (binary 5 a b)) (binary 5 x y))))))))))

def bangClause : Program :=
  let e : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let x : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (mark 1 (pair (act e a) (x))) (
    .head (mark 1 (pair (act e (unary 6 a)) (unary 6 x)))))))

def allClause : Program :=
  let e : Pattern 5 := .var 4
  let s : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (enterTerm e) (f))) (
    .need (mark 1 (pair (act f a) (x))) (
    .head (mark 1 (pair (act e (binary 7 s a)) (binary 7 s x))))))))))

def exClause : Program :=
  let e : Pattern 5 := .var 4
  let s : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (enterTerm e) (f))) (
    .need (mark 1 (pair (act f a) (x))) (
    .head (mark 1 (pair (act e (binary 8 s a)) (binary 8 s x))))))))))

def nablaClause : Program :=
  let e : Pattern 5 := .var 4
  let s : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (enterTerm e) (f))) (
    .need (mark 1 (pair (act f a) (x))) (
    .head (mark 1 (pair (act e (binary 9 s a)) (binary 9 s x))))))))))

def allPredClause : Program :=
  let e : Pattern 5 := .var 4
  let s : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (enterPred e) (f))) (
    .need (mark 1 (pair (act f a) (x))) (
    .head (mark 1 (pair (act e (binary 10 s a)) (binary 10 s x))))))))))

def exPredClause : Program :=
  let e : Pattern 5 := .var 4
  let s : Pattern 5 := .var 3
  let a : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (enterPred e) (f))) (
    .need (mark 1 (pair (act f a) (x))) (
    .head (mark 1 (pair (act e (binary 11 s a)) (binary 11 s x))))))))))

def enterTTermClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (enterTerm (terms e)) (terms (under e)))))

def enterTSlotClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (enterTerm (slots e)) (slots e))))

def enterTRepClause : Program :=
  let r : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (enterTerm (replace r)) (replace (moveCaptures shift r)))))

def enterPTermClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (enterPred (terms e)) (terms e))))

def enterPSlotClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (enterPred (slots e)) (slots (under e)))))

def enterPRepClause : Program :=
  let r : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (enterPred (replace r)) (replace (raiseLabels r)))))

def emptyFormalClause : Program :=
  let i : Pattern 1 := .var 0
  .bind (.head (mark 1 (pair (formal (leaf 0) i) (leaf 0))))

def moreFormalClause : Program :=
  let s : Pattern 4 := .var 3
  let ks : Pattern 4 := .var 2
  let i : Pattern 4 := .var 1
  let xs : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (mark 1 (pair (formal ks (up i)) (xs))) (
    .head (mark 1 (pair (formal (fork s ks) i) (fork (varCode i) xs))))))))

def keepClause : Program :=
  let k : Pattern 3 := .var 2
  let i : Pattern 3 := .var 1
  let xs : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (mark 1 (pair (formal k (leaf 0)) (xs))) (
    .head (mark 1 (pair (select original k i) (call k i xs)))))))

def headClause : Program :=
  let k : Pattern 3 := .var 2
  let x : Pattern 3 := .var 1
  let r : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (mark 1 (pair (select (supplyOne x r) k (leaf 0)) (x))))))

def tailClause : Program :=
  let k : Pattern 5 := .var 4
  let x : Pattern 5 := .var 3
  let r : Pattern 5 := .var 2
  let i : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (select r k i) (y))) (
    .head (mark 1 (pair (select (supplyOne x r) k (up i)) (y)))))))))

def newestClause : Program :=
  let k : Pattern 3 := .var 2
  let r : Pattern 3 := .var 1
  let xs : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (mark 1 (pair (formal k (leaf 0)) (xs))) (
    .head (mark 1 (pair (select (raiseLabels r) k (leaf 0)) (call k (leaf 0) xs)))))))

def olderClause : Program :=
  let k : Pattern 5 := .var 4
  let r : Pattern 5 := .var 3
  let i : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (select r k i) (x))) (
    .need (mark 1 (pair (act (slots shift) x) (y))) (
    .head (mark 1 (pair (select (raiseLabels r) k (up i)) (y))))))))))

def capturedClause : Program :=
  let e : Pattern 7 := .var 6
  let r : Pattern 7 := .var 5
  let k : Pattern 7 := .var 4
  let i : Pattern 7 := .var 3
  let x : Pattern 7 := .var 2
  let f : Pattern 7 := .var 1
  let y : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (mark 1 (pair (select r k i) (x))) (
    .need (mark 0 (pair (wrap k e) (f))) (
    .need (mark 1 (pair (act (terms f) x) (y))) (
    .head (mark 1 (pair (select (moveCaptures e r) k i) (y)))))))))))))

def program : Program :=
  (.alt (.alt (.alt (.alt (.alt atomClause
    equalClause)
    (.alt freshClause
    (.alt oldtensorClause
    oldlolliClause)))
    (.alt (.alt oldconjClause
    (.alt oldplusClause
    oldBangClause))
    (.alt oldAllClause
    (.alt oldExClause
    oldNablaClause))))
    (.alt (.alt (.alt oldOneClause
    (.alt oldTopClause
    oldZeroClause))
    (.alt muClause
    (.alt nilClause
    consClause)))
    (.alt (.alt fixedTermClause
    (.alt fixedSlotClause
    fixedRepClause))
    (.alt predTermClause
    (.alt predSlotClause
    predRepClause)))))
    (.alt (.alt (.alt (.alt tensorClause
    (.alt lolliClause
    conjClause))
    (.alt plusClause
    (.alt bangClause
    allClause)))
    (.alt (.alt exClause
    (.alt nablaClause
    allPredClause))
    (.alt exPredClause
    (.alt enterTTermClause
    enterTSlotClause))))
    (.alt (.alt (.alt enterTRepClause
    (.alt enterPTermClause
    enterPSlotClause))
    (.alt enterPRepClause
    (.alt emptyFormalClause
    moreFormalClause)))
    (.alt (.alt keepClause
    (.alt headClause
    tailClause))
    (.alt newestClause
    (.alt olderClause
    capturedClause))))))

structure Laws (P : X -> Prop) : Prop where
  atom (e p ts us : X) :
    P (mark 0 (pair (many e ts) (us))) ->
    P (mark 1 (pair (legacy e (binary 0 p ts)) (binary 0 p us)))
  equal (e s x y u v : X) :
    P (mark 0 (pair (run e x) (u))) ->
    P (mark 0 (pair (run e y) (v))) ->
    P (mark 1 (pair (legacy e (fact 1 s x y)) (fact 1 s u v)))
  fresh (e s t x y u v : X) :
    P (mark 0 (pair (run e x) (u))) ->
    P (mark 0 (pair (run e y) (v))) ->
    P (mark 1 (pair (legacy e (assumption s t x y)) (assumption s t u v)))
  oldtensor (e a b x y : X) :
    P (mark 1 (pair (legacy e a) (x))) ->
    P (mark 1 (pair (legacy e b) (y))) ->
    P (mark 1 (pair (legacy e (binary 3 a b)) (binary 3 x y)))
  oldlolli (e a b x y : X) :
    P (mark 1 (pair (legacy e a) (x))) ->
    P (mark 1 (pair (legacy e b) (y))) ->
    P (mark 1 (pair (legacy e (binary 4 a b)) (binary 4 x y)))
  oldconj (e a b x y : X) :
    P (mark 1 (pair (legacy e a) (x))) ->
    P (mark 1 (pair (legacy e b) (y))) ->
    P (mark 1 (pair (legacy e (binary 5 a b)) (binary 5 x y)))
  oldplus (e a b x y : X) :
    P (mark 1 (pair (legacy e a) (x))) ->
    P (mark 1 (pair (legacy e b) (y))) ->
    P (mark 1 (pair (legacy e (binary 6 a b)) (binary 6 x y)))
  oldBang (e a x : X) :
    P (mark 1 (pair (legacy e a) (x))) ->
    P (mark 1 (pair (legacy e (unary 7 a)) (unary 7 x)))
  oldAll (e s a x : X) :
    P (mark 1 (pair (legacy (under e) a) (x))) ->
    P (mark 1 (pair (legacy e (binary 8 s a)) (binary 8 s x)))
  oldEx (e s a x : X) :
    P (mark 1 (pair (legacy (under e) a) (x))) ->
    P (mark 1 (pair (legacy e (binary 9 s a)) (binary 9 s x)))
  oldNabla (e s a x : X) :
    P (mark 1 (pair (legacy (under e) a) (x))) ->
    P (mark 1 (pair (legacy e (binary 10 s a)) (binary 10 s x)))
  oldOne (e : X) :
    P (mark 1 (pair (legacy e (leaf 11)) (leaf 11)))
  oldTop (e : X) :
    P (mark 1 (pair (legacy e (leaf 12)) (leaf 12)))
  oldZero (e : X) :
    P (mark 1 (pair (legacy e (leaf 13)) (leaf 13)))
  mu (e p k bs i ts us : X) :
    P (mark 0 (pair (many e ts) (us))) ->
    P (mark 1 (pair (legacy e (names p k bs i ts)) (names p k bs i us)))
  nil (e : X) :
    P (mark 1 (pair (listAction e (leaf 0)) (leaf 0)))
  cons (e a g x d : X) :
    P (mark 1 (pair (act e a) (x))) ->
    P (mark 1 (pair (listAction e g) (d))) ->
    P (mark 1 (pair (listAction e (fork a g)) (fork x d)))
  fixedTerm (e a b : X) :
    P (mark 1 (pair (legacy e a) (b))) ->
    P (mark 1 (pair (act (terms e) (unary 0 a)) (unary 0 b)))
  fixedSlot (e a : X) :
    P (mark 1 (pair (act (slots e) (unary 0 a)) (unary 0 a)))
  fixedRep (r a : X) :
    P (mark 1 (pair (act (replace r) (unary 0 a)) (unary 0 a)))
  predTerm (e k i ts us : X) :
    P (mark 0 (pair (many e ts) (us))) ->
    P (mark 1 (pair (act (terms e) (call k i ts)) (call k i us)))
  predSlot (e k i ts j : X) :
    P (mark 0 (pair (lookup e i) (varCode j))) ->
    P (mark 1 (pair (act (slots e) (call k i ts)) (call k j ts)))
  predRep (r k i ts x y : X) :
    P (mark 1 (pair (select r k i) (x))) ->
    P (mark 1 (pair (act (terms (Action.append ts unitEnv)) x) (y))) ->
    P (mark 1 (pair (act (replace r) (call k i ts)) (y)))
  tensor (e a b x y : X) :
    P (mark 1 (pair (act e a) (x))) ->
    P (mark 1 (pair (act e b) (y))) ->
    P (mark 1 (pair (act e (binary 2 a b)) (binary 2 x y)))
  lolli (e a b x y : X) :
    P (mark 1 (pair (act e a) (x))) ->
    P (mark 1 (pair (act e b) (y))) ->
    P (mark 1 (pair (act e (binary 3 a b)) (binary 3 x y)))
  conj (e a b x y : X) :
    P (mark 1 (pair (act e a) (x))) ->
    P (mark 1 (pair (act e b) (y))) ->
    P (mark 1 (pair (act e (binary 4 a b)) (binary 4 x y)))
  plus (e a b x y : X) :
    P (mark 1 (pair (act e a) (x))) ->
    P (mark 1 (pair (act e b) (y))) ->
    P (mark 1 (pair (act e (binary 5 a b)) (binary 5 x y)))
  bang (e a x : X) :
    P (mark 1 (pair (act e a) (x))) ->
    P (mark 1 (pair (act e (unary 6 a)) (unary 6 x)))
  all (e s a f x : X) :
    P (mark 1 (pair (enterTerm e) (f))) ->
    P (mark 1 (pair (act f a) (x))) ->
    P (mark 1 (pair (act e (binary 7 s a)) (binary 7 s x)))
  ex (e s a f x : X) :
    P (mark 1 (pair (enterTerm e) (f))) ->
    P (mark 1 (pair (act f a) (x))) ->
    P (mark 1 (pair (act e (binary 8 s a)) (binary 8 s x)))
  nabla (e s a f x : X) :
    P (mark 1 (pair (enterTerm e) (f))) ->
    P (mark 1 (pair (act f a) (x))) ->
    P (mark 1 (pair (act e (binary 9 s a)) (binary 9 s x)))
  allPred (e s a f x : X) :
    P (mark 1 (pair (enterPred e) (f))) ->
    P (mark 1 (pair (act f a) (x))) ->
    P (mark 1 (pair (act e (binary 10 s a)) (binary 10 s x)))
  exPred (e s a f x : X) :
    P (mark 1 (pair (enterPred e) (f))) ->
    P (mark 1 (pair (act f a) (x))) ->
    P (mark 1 (pair (act e (binary 11 s a)) (binary 11 s x)))
  enterTTerm (e : X) :
    P (mark 1 (pair (enterTerm (terms e)) (terms (under e))))
  enterTSlot (e : X) :
    P (mark 1 (pair (enterTerm (slots e)) (slots e)))
  enterTRep (r : X) :
    P (mark 1 (pair (enterTerm (replace r)) (replace (moveCaptures shift r))))
  enterPTerm (e : X) :
    P (mark 1 (pair (enterPred (terms e)) (terms e)))
  enterPSlot (e : X) :
    P (mark 1 (pair (enterPred (slots e)) (slots (under e))))
  enterPRep (r : X) :
    P (mark 1 (pair (enterPred (replace r)) (replace (raiseLabels r))))
  emptyFormal (i : X) :
    P (mark 1 (pair (formal (leaf 0) i) (leaf 0)))
  moreFormal (s ks i xs : X) :
    P (mark 1 (pair (formal ks (up i)) (xs))) ->
    P (mark 1 (pair (formal (fork s ks) i) (fork (varCode i) xs)))
  keep (k i xs : X) :
    P (mark 1 (pair (formal k (leaf 0)) (xs))) ->
    P (mark 1 (pair (select original k i) (call k i xs)))
  head (k x r : X) :
    P (mark 1 (pair (select (supplyOne x r) k (leaf 0)) (x)))
  tail (k x r i y : X) :
    P (mark 1 (pair (select r k i) (y))) ->
    P (mark 1 (pair (select (supplyOne x r) k (up i)) (y)))
  newest (k r xs : X) :
    P (mark 1 (pair (formal k (leaf 0)) (xs))) ->
    P (mark 1 (pair (select (raiseLabels r) k (leaf 0)) (call k (leaf 0) xs)))
  older (k r i x y : X) :
    P (mark 1 (pair (select r k i) (x))) ->
    P (mark 1 (pair (act (slots shift) x) (y))) ->
    P (mark 1 (pair (select (raiseLabels r) k (up i)) (y)))
  captured (e r k i x f y : X) :
    P (mark 1 (pair (select r k i) (x))) ->
    P (mark 0 (pair (wrap k e) (f))) ->
    P (mark 1 (pair (act (terms f) x) (y))) ->
    P (mark 1 (pair (select (moveCaptures e r) k i) (y)))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  next =>
    intro h
    exact {
      atom := h.1.1.1.1.1
      equal := h.1.1.1.1.2
      fresh := h.1.1.1.2.1
      oldtensor := h.1.1.1.2.2.1
      oldlolli := h.1.1.1.2.2.2
      oldconj := h.1.1.2.1.1
      oldplus := h.1.1.2.1.2.1
      oldBang := h.1.1.2.1.2.2
      oldAll := h.1.1.2.2.1
      oldEx := h.1.1.2.2.2.1
      oldNabla := h.1.1.2.2.2.2
      oldOne := h.1.2.1.1.1
      oldTop := h.1.2.1.1.2.1
      oldZero := h.1.2.1.1.2.2
      mu := h.1.2.1.2.1
      nil := h.1.2.1.2.2.1
      cons := h.1.2.1.2.2.2
      fixedTerm := h.1.2.2.1.1
      fixedSlot := h.1.2.2.1.2.1
      fixedRep := h.1.2.2.1.2.2
      predTerm := h.1.2.2.2.1
      predSlot := h.1.2.2.2.2.1
      predRep := h.1.2.2.2.2.2
      tensor := h.2.1.1.1.1
      lolli := h.2.1.1.1.2.1
      conj := h.2.1.1.1.2.2
      plus := h.2.1.1.2.1
      bang := h.2.1.1.2.2.1
      all := h.2.1.1.2.2.2
      ex := h.2.1.2.1.1
      nabla := h.2.1.2.1.2.1
      allPred := h.2.1.2.1.2.2
      exPred := h.2.1.2.2.1
      enterTTerm := h.2.1.2.2.2.1
      enterTSlot := h.2.1.2.2.2.2
      enterTRep := h.2.2.1.1.1
      enterPTerm := h.2.2.1.1.2.1
      enterPSlot := h.2.2.1.1.2.2
      enterPRep := h.2.2.1.2.1
      emptyFormal := h.2.2.1.2.2.1
      moreFormal := h.2.2.1.2.2.2
      keep := h.2.2.2.1.1
      head := h.2.2.2.1.2.1
      tail := h.2.2.2.1.2.2
      newest := h.2.2.2.2.1
      older := h.2.2.2.2.2.1
      captured := h.2.2.2.2.2.2 }
  next =>
    intro h
    exact (And.intro (And.intro (And.intro (And.intro (And.intro h.atom
      h.equal)
      (And.intro h.fresh
      (And.intro h.oldtensor
      h.oldlolli)))
      (And.intro (And.intro h.oldconj
      (And.intro h.oldplus
      h.oldBang))
      (And.intro h.oldAll
      (And.intro h.oldEx
      h.oldNabla))))
      (And.intro (And.intro (And.intro h.oldOne
      (And.intro h.oldTop
      h.oldZero))
      (And.intro h.mu
      (And.intro h.nil
      h.cons)))
      (And.intro (And.intro h.fixedTerm
      (And.intro h.fixedSlot
      h.fixedRep))
      (And.intro h.predTerm
      (And.intro h.predSlot
      h.predRep)))))
      (And.intro (And.intro (And.intro (And.intro h.tensor
      (And.intro h.lolli
      h.conj))
      (And.intro h.plus
      (And.intro h.bang
      h.all)))
      (And.intro (And.intro h.ex
      (And.intro h.nabla
      h.allPred))
      (And.intro h.exPred
      (And.intro h.enterTTerm
      h.enterTSlot))))
      (And.intro (And.intro (And.intro h.enterTRep
      (And.intro h.enterPTerm
      h.enterPSlot))
      (And.intro h.enterPRep
      (And.intro h.emptyFormal
      h.moreFormal)))
      (And.intro (And.intro h.keep
      (And.intro h.head
      h.tail))
      (And.intro h.newest
      (And.intro h.older
      h.captured))))))

end Local

def program := together Action.program Local.program

inductive Eval : Bits -> Bits -> Prop where
  | atom {e p ts us : Bits} :
    Action.Eval (many e ts) (us) ->
    Eval (legacy e (binary 0 p ts)) (binary 0 p us)
  | equal {e s x y u v : Bits} :
    Action.Eval (run e x) (u) ->
    Action.Eval (run e y) (v) ->
    Eval (legacy e (fact 1 s x y)) (fact 1 s u v)
  | fresh {e s t x y u v : Bits} :
    Action.Eval (run e x) (u) ->
    Action.Eval (run e y) (v) ->
    Eval (legacy e (assumption s t x y)) (assumption s t u v)
  | oldtensor {e a b x y : Bits} :
    Eval (legacy e a) (x) ->
    Eval (legacy e b) (y) ->
    Eval (legacy e (binary 3 a b)) (binary 3 x y)
  | oldlolli {e a b x y : Bits} :
    Eval (legacy e a) (x) ->
    Eval (legacy e b) (y) ->
    Eval (legacy e (binary 4 a b)) (binary 4 x y)
  | oldconj {e a b x y : Bits} :
    Eval (legacy e a) (x) ->
    Eval (legacy e b) (y) ->
    Eval (legacy e (binary 5 a b)) (binary 5 x y)
  | oldplus {e a b x y : Bits} :
    Eval (legacy e a) (x) ->
    Eval (legacy e b) (y) ->
    Eval (legacy e (binary 6 a b)) (binary 6 x y)
  | oldBang {e a x : Bits} :
    Eval (legacy e a) (x) ->
    Eval (legacy e (unary 7 a)) (unary 7 x)
  | oldAll {e s a x : Bits} :
    Eval (legacy (under e) a) (x) ->
    Eval (legacy e (binary 8 s a)) (binary 8 s x)
  | oldEx {e s a x : Bits} :
    Eval (legacy (under e) a) (x) ->
    Eval (legacy e (binary 9 s a)) (binary 9 s x)
  | oldNabla {e s a x : Bits} :
    Eval (legacy (under e) a) (x) ->
    Eval (legacy e (binary 10 s a)) (binary 10 s x)
  | oldOne {e : Bits} :
    Eval (legacy e (leaf 11)) (leaf 11)
  | oldTop {e : Bits} :
    Eval (legacy e (leaf 12)) (leaf 12)
  | oldZero {e : Bits} :
    Eval (legacy e (leaf 13)) (leaf 13)
  | mu {e p k bs i ts us : Bits} :
    Action.Eval (many e ts) (us) ->
    Eval (legacy e (names p k bs i ts)) (names p k bs i us)
  | nil {e : Bits} :
    Eval (listAction e (leaf 0)) (leaf 0)
  | cons {e a g x d : Bits} :
    Eval (act e a) (x) ->
    Eval (listAction e g) (d) ->
    Eval (listAction e (fork a g)) (fork x d)
  | fixedTerm {e a b : Bits} :
    Eval (legacy e a) (b) ->
    Eval (act (terms e) (unary 0 a)) (unary 0 b)
  | fixedSlot {e a : Bits} :
    Eval (act (slots e) (unary 0 a)) (unary 0 a)
  | fixedRep {r a : Bits} :
    Eval (act (replace r) (unary 0 a)) (unary 0 a)
  | predTerm {e k i ts us : Bits} :
    Action.Eval (many e ts) (us) ->
    Eval (act (terms e) (call k i ts)) (call k i us)
  | predSlot {e k i ts j : Bits} :
    Action.Eval (lookup e i) (varCode j) ->
    Eval (act (slots e) (call k i ts)) (call k j ts)
  | predRep {r k i ts x y : Bits} :
    Eval (select r k i) (x) ->
    Eval (act (terms (Action.append ts unitEnv)) x) (y) ->
    Eval (act (replace r) (call k i ts)) (y)
  | tensor {e a b x y : Bits} :
    Eval (act e a) (x) ->
    Eval (act e b) (y) ->
    Eval (act e (binary 2 a b)) (binary 2 x y)
  | lolli {e a b x y : Bits} :
    Eval (act e a) (x) ->
    Eval (act e b) (y) ->
    Eval (act e (binary 3 a b)) (binary 3 x y)
  | conj {e a b x y : Bits} :
    Eval (act e a) (x) ->
    Eval (act e b) (y) ->
    Eval (act e (binary 4 a b)) (binary 4 x y)
  | plus {e a b x y : Bits} :
    Eval (act e a) (x) ->
    Eval (act e b) (y) ->
    Eval (act e (binary 5 a b)) (binary 5 x y)
  | bang {e a x : Bits} :
    Eval (act e a) (x) ->
    Eval (act e (unary 6 a)) (unary 6 x)
  | all {e s a f x : Bits} :
    Eval (enterTerm e) (f) ->
    Eval (act f a) (x) ->
    Eval (act e (binary 7 s a)) (binary 7 s x)
  | ex {e s a f x : Bits} :
    Eval (enterTerm e) (f) ->
    Eval (act f a) (x) ->
    Eval (act e (binary 8 s a)) (binary 8 s x)
  | nabla {e s a f x : Bits} :
    Eval (enterTerm e) (f) ->
    Eval (act f a) (x) ->
    Eval (act e (binary 9 s a)) (binary 9 s x)
  | allPred {e s a f x : Bits} :
    Eval (enterPred e) (f) ->
    Eval (act f a) (x) ->
    Eval (act e (binary 10 s a)) (binary 10 s x)
  | exPred {e s a f x : Bits} :
    Eval (enterPred e) (f) ->
    Eval (act f a) (x) ->
    Eval (act e (binary 11 s a)) (binary 11 s x)
  | enterTTerm {e : Bits} :
    Eval (enterTerm (terms e)) (terms (under e))
  | enterTSlot {e : Bits} :
    Eval (enterTerm (slots e)) (slots e)
  | enterTRep {r : Bits} :
    Eval (enterTerm (replace r)) (replace (moveCaptures shift r))
  | enterPTerm {e : Bits} :
    Eval (enterPred (terms e)) (terms e)
  | enterPSlot {e : Bits} :
    Eval (enterPred (slots e)) (slots (under e))
  | enterPRep {r : Bits} :
    Eval (enterPred (replace r)) (replace (raiseLabels r))
  | emptyFormal {i : Bits} :
    Eval (formal (leaf 0) i) (leaf 0)
  | moreFormal {s ks i xs : Bits} :
    Eval (formal ks (up i)) (xs) ->
    Eval (formal (fork s ks) i) (fork (varCode i) xs)
  | keep {k i xs : Bits} :
    Eval (formal k (leaf 0)) (xs) ->
    Eval (select original k i) (call k i xs)
  | head {k x r : Bits} :
    Eval (select (supplyOne x r) k (leaf 0)) (x)
  | tail {k x r i y : Bits} :
    Eval (select r k i) (y) ->
    Eval (select (supplyOne x r) k (up i)) (y)
  | newest {k r xs : Bits} :
    Eval (formal k (leaf 0)) (xs) ->
    Eval (select (raiseLabels r) k (leaf 0)) (call k (leaf 0) xs)
  | older {k r i x y : Bits} :
    Eval (select r k i) (x) ->
    Eval (act (slots shift) x) (y) ->
    Eval (select (raiseLabels r) k (up i)) (y)
  | captured {e r k i x f y : Bits} :
    Eval (select r k i) (x) ->
    Action.Eval (wrap k e) (f) ->
    Eval (act (terms f) x) (y) ->
    Eval (select (moveCaptures e r) k i) (y)

def meaning : Bits -> Prop
  | .tip => False
  | .pair z t => Eval z t

theorem localClosed : Closed Local.program (Theory.both Action.meaning meaning) := by
  apply (Local.laws_iff _).mpr
  exact {
    atom := fun _ _ _ _ p0 => Eval.atom p0
    equal := fun _ _ _ _ _ _ p0 p1 => Eval.equal p0 p1
    fresh := fun _ _ _ _ _ _ _ p0 p1 => Eval.fresh p0 p1
    oldtensor := fun _ _ _ _ _ p0 p1 => Eval.oldtensor p0 p1
    oldlolli := fun _ _ _ _ _ p0 p1 => Eval.oldlolli p0 p1
    oldconj := fun _ _ _ _ _ p0 p1 => Eval.oldconj p0 p1
    oldplus := fun _ _ _ _ _ p0 p1 => Eval.oldplus p0 p1
    oldBang := fun _ _ _ p0 => Eval.oldBang p0
    oldAll := fun _ _ _ _ p0 => Eval.oldAll p0
    oldEx := fun _ _ _ _ p0 => Eval.oldEx p0
    oldNabla := fun _ _ _ _ p0 => Eval.oldNabla p0
    oldOne := fun _ => Eval.oldOne
    oldTop := fun _ => Eval.oldTop
    oldZero := fun _ => Eval.oldZero
    mu := fun _ _ _ _ _ _ _ p0 => Eval.mu p0
    nil := fun _ => Eval.nil
    cons := fun _ _ _ _ _ p0 p1 => Eval.cons p0 p1
    fixedTerm := fun _ _ _ p0 => Eval.fixedTerm p0
    fixedSlot := fun _ _ => Eval.fixedSlot
    fixedRep := fun _ _ => Eval.fixedRep
    predTerm := fun _ _ _ _ _ p0 => Eval.predTerm p0
    predSlot := fun _ _ _ _ _ p0 => Eval.predSlot p0
    predRep := fun _ _ _ _ _ _ p0 p1 => Eval.predRep p0 p1
    tensor := fun _ _ _ _ _ p0 p1 => Eval.tensor p0 p1
    lolli := fun _ _ _ _ _ p0 p1 => Eval.lolli p0 p1
    conj := fun _ _ _ _ _ p0 p1 => Eval.conj p0 p1
    plus := fun _ _ _ _ _ p0 p1 => Eval.plus p0 p1
    bang := fun _ _ _ p0 => Eval.bang p0
    all := fun _ _ _ _ _ p0 p1 => Eval.all p0 p1
    ex := fun _ _ _ _ _ p0 p1 => Eval.ex p0 p1
    nabla := fun _ _ _ _ _ p0 p1 => Eval.nabla p0 p1
    allPred := fun _ _ _ _ _ p0 p1 => Eval.allPred p0 p1
    exPred := fun _ _ _ _ _ p0 p1 => Eval.exPred p0 p1
    enterTTerm := fun _ => Eval.enterTTerm
    enterTSlot := fun _ => Eval.enterTSlot
    enterTRep := fun _ => Eval.enterTRep
    enterPTerm := fun _ => Eval.enterPTerm
    enterPSlot := fun _ => Eval.enterPSlot
    enterPRep := fun _ => Eval.enterPRep
    emptyFormal := fun _ => Eval.emptyFormal
    moreFormal := fun _ _ _ _ p0 => Eval.moreFormal p0
    keep := fun _ _ _ p0 => Eval.keep p0
    head := fun _ _ _ => Eval.head
    tail := fun _ _ _ _ _ p0 => Eval.tail p0
    newest := fun _ _ _ p0 => Eval.newest p0
    older := fun _ _ _ _ _ p0 p1 => Eval.older p0 p1
    captured := fun _ _ _ _ _ _ _ p0 p1 p2 => Eval.captured p0 p1 p2 }

theorem includeBase {z t} (p : Action.Eval z t) : Reach program (mark 0 (pair z t)) :=
  Theory.lower (b := Local.program) (d := Action.program) ((Action.eval_iff (m := .free)).mpr p)

theorem eval_iff {z t : Bits} :
    Reach program (mark 1 (pair z t)) <-> Eval z t := by
  constructor
  next => exact fun h => Theory.upper (q := meaning) (x := pair z t) Action.closed localClosed h
  next =>
    intro h
    have l := (Local.laws_iff _).mp (upperRules Action.program Local.program)
    induction h with
    | atom p0 => exact l.atom _ _ _ _ (includeBase p0)
    | equal p0 p1 => exact l.equal _ _ _ _ _ _ (includeBase p0) (includeBase p1)
    | fresh p0 p1 => exact l.fresh _ _ _ _ _ _ _ (includeBase p0) (includeBase p1)
    | oldtensor _ _ ih0 ih1 => exact l.oldtensor _ _ _ _ _ ih0 ih1
    | oldlolli _ _ ih0 ih1 => exact l.oldlolli _ _ _ _ _ ih0 ih1
    | oldconj _ _ ih0 ih1 => exact l.oldconj _ _ _ _ _ ih0 ih1
    | oldplus _ _ ih0 ih1 => exact l.oldplus _ _ _ _ _ ih0 ih1
    | oldBang _ ih0 => exact l.oldBang _ _ _ ih0
    | oldAll _ ih0 => exact l.oldAll _ _ _ _ ih0
    | oldEx _ ih0 => exact l.oldEx _ _ _ _ ih0
    | oldNabla _ ih0 => exact l.oldNabla _ _ _ _ ih0
    | oldOne => exact l.oldOne _
    | oldTop => exact l.oldTop _
    | oldZero => exact l.oldZero _
    | mu p0 => exact l.mu _ _ _ _ _ _ _ (includeBase p0)
    | nil => exact l.nil _
    | cons _ _ ih0 ih1 => exact l.cons _ _ _ _ _ ih0 ih1
    | fixedTerm _ ih0 => exact l.fixedTerm _ _ _ ih0
    | fixedSlot => exact l.fixedSlot _ _
    | fixedRep => exact l.fixedRep _ _
    | predTerm p0 => exact l.predTerm _ _ _ _ _ (includeBase p0)
    | predSlot p0 => exact l.predSlot _ _ _ _ _ (includeBase p0)
    | predRep _ _ ih0 ih1 => exact l.predRep _ _ _ _ _ _ ih0 ih1
    | tensor _ _ ih0 ih1 => exact l.tensor _ _ _ _ _ ih0 ih1
    | lolli _ _ ih0 ih1 => exact l.lolli _ _ _ _ _ ih0 ih1
    | conj _ _ ih0 ih1 => exact l.conj _ _ _ _ _ ih0 ih1
    | plus _ _ ih0 ih1 => exact l.plus _ _ _ _ _ ih0 ih1
    | bang _ ih0 => exact l.bang _ _ _ ih0
    | all _ _ ih0 ih1 => exact l.all _ _ _ _ _ ih0 ih1
    | ex _ _ ih0 ih1 => exact l.ex _ _ _ _ _ ih0 ih1
    | nabla _ _ ih0 ih1 => exact l.nabla _ _ _ _ _ ih0 ih1
    | allPred _ _ ih0 ih1 => exact l.allPred _ _ _ _ _ ih0 ih1
    | exPred _ _ ih0 ih1 => exact l.exPred _ _ _ _ _ ih0 ih1
    | enterTTerm => exact l.enterTTerm _
    | enterTSlot => exact l.enterTSlot _
    | enterTRep => exact l.enterTRep _
    | enterPTerm => exact l.enterPTerm _
    | enterPSlot => exact l.enterPSlot _
    | enterPRep => exact l.enterPRep _
    | emptyFormal => exact l.emptyFormal _
    | moreFormal _ ih0 => exact l.moreFormal _ _ _ _ ih0
    | keep _ ih0 => exact l.keep _ _ _ ih0
    | head => exact l.head _ _ _
    | tail _ ih0 => exact l.tail _ _ _ _ _ ih0
    | newest _ ih0 => exact l.newest _ _ _ ih0
    | older _ _ ih0 ih1 => exact l.older _ _ _ _ _ ih0 ih1
    | captured _ p1 _ ih0 ih2 => exact l.captured _ _ _ _ _ _ _ ih0 (includeBase p1) ih2

theorem functional {z x y : Bits} (h : Eval z x) (q : Eval z y) : x = y := by
  induction h generalizing y <;> cases q <;> try rfl
  case atom.atom | predTerm.predTerm | mu.mu | predSlot.predSlot =>
    rename_i p _ q
    cases Action.functional p q
    rfl
  case equal.equal | fresh.fresh =>
    rename_i p q _ _ r s
    cases Action.functional p r
    cases Action.functional q s
    rfl
  case captured.captured =>
    rename_i _ a _ ih jh _ _ b p q
    cases ih p
    cases Action.functional a b
    exact jh q
  case predRep.predRep | older.older =>
    rename_i ih jh _ p q
    cases ih p
    exact jh q
  case tail.tail =>
    rename_i ih p
    exact ih p
  case oldtensor.oldtensor | oldlolli.oldlolli | oldconj.oldconj | oldplus.oldplus
    | tensor.tensor | lolli.lolli | conj.conj | plus.plus | cons.cons
    | all.all | ex.ex | nabla.nabla | allPred.allPred | exPred.exPred =>
    rename_i ih jh _ _ p q
    cases ih p
    cases jh q
    rfl
  all_goals
    rename_i ih _ p
    cases ih p
    rfl

end Logic.Reasoning.Specification.Indexed.Traversal
