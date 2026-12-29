import Logic.Reasoning.Specification.Indexed.Traversal

/-! Formation of arbitrary indexed formulas and contexts in R. The
only supplied facts are arities and constant type schemes. In particular
the table of a fixed point is checked in full, with the polarity of
every recursive occurrence tracked through implication domains. -/
namespace Logic.Reasoning.Specification.Indexed.Formulas

open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (num next)
open Traversal (unary binary fact assumption names call)
variable {X : Type} [Algebra X]
set_option maxHeartbeats 2000000

def typeTest (s : X) := mark 0 (Terms.domain s)
def vectorTest (n k : X) := mark 0 (Terms.args n k)
def termTest (g s x : X) := mark 0 (Terms.term g s x)
def position (p i k : X) := mark 0 (Terms.look p i k)
def numeral (x : X) := mark 1 (mark 0 x)
def scope (k : X) := mark 1 (mark 1 k)
def group (p : X) := mark 1 (mark 2 p)
def arguments (g k xs : X) := mark 1 (mark 3 (pair g (pair k xs)))
def old (n g x : X) := mark 1 (mark 4 (pair n (pair g x)))
def equations (n p ks xs : X) := mark 1 (mark 5 (pair n (pair p (pair ks xs))))
def part (n p b g x : X) := mark 1 (mark 6 (pair n (pair p (pair b (pair g x)))))
def form (n p g x : X) := mark 1 (mark 7 (pair n (pair p (pair g x))))
def context (n p g xs : X) := mark 1 (mark 8 (pair n (pair p (pair g xs))))

namespace Local
def numberZero : Program :=
  .head (numeral tip)

def numberSucc : Program :=
  let x : Pattern 1 := .var 0
  .bind (.need (numeral x)
    (.head (numeral (next x))))

def scopeNil : Program :=
  .head (scope (leaf 0))

def scopeCons : Program :=
  let s : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.need (typeTest s)
    (.need (scope g)
    (.head (scope (fork s g))))))

def groupNil : Program :=
  .head (group (leaf 0))

def groupCons : Program :=
  let k : Pattern 2 := .var 1
  let p : Pattern 2 := .var 0
  .bind (.bind (.need (scope k)
    (.need (group p)
    (.head (group (fork k p))))))

def argsNil : Program :=
  let g : Pattern 1 := .var 0
  .bind (.head (arguments g (leaf 0) (leaf 0)))

def argsCons : Program :=
  let g : Pattern 5 := .var 4
  let s : Pattern 5 := .var 3
  let k : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let xs : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (termTest g s x)
    (.need (arguments g k xs)
    (.head (arguments g (fork s k) (fork x xs)))))))))

def oldAtom : Program :=
  let n : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let id : Pattern 6 := .var 3
  let ar : Pattern 6 := .var 2
  let k : Pattern 6 := .var 1
  let xs : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (numeral id)
    (.need (numeral ar)
    (.need (vectorTest ar k)
    (.need (arguments g k xs)
    (.head (old n g (binary 0 (fork (pair tip id) (fork (pair tip ar) k)) xs))))))))))))

def oldEq : Program :=
  let n : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let s : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (termTest g s x)
    (.need (termTest g s y)
    (.head (old n g (fact 1 s x y)))))))))

def oldFresh : Program :=
  let n : Pattern 7 := .var 6
  let g : Pattern 7 := .var 5
  let s : Pattern 7 := .var 4
  let t : Pattern 7 := .var 3
  let x : Pattern 7 := .var 2
  let y : Pattern 7 := .var 1
  let i : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (position n i s)
    (.need (termTest g s x)
    (.need (termTest g t y)
    (.head (old n g (assumption s t x y))))))))))))

def oldOne : Program :=
  let n : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.head (old n g (leaf 11))))

def oldTop : Program :=
  let n : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.head (old n g (leaf 12))))

def oldZero : Program :=
  let n : Pattern 2 := .var 1
  let g : Pattern 2 := .var 0
  .bind (.bind (.head (old n g (leaf 13))))

def oldMu : Program :=
  let n : Pattern 7 := .var 6
  let g : Pattern 7 := .var 5
  let p : Pattern 7 := .var 4
  let k : Pattern 7 := .var 3
  let bs : Pattern 7 := .var 2
  let i : Pattern 7 := .var 1
  let xs : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (group p)
    (.need (position p i k)
    (.need (equations n p p bs)
    (.need (arguments g k xs)
    (.head (old n g (names p k bs i xs)))))))))))))

def equationsNil : Program :=
  let n : Pattern 2 := .var 1
  let p : Pattern 2 := .var 0
  .bind (.bind (.head (equations n p (leaf 0) (leaf 0))))

def equationsCons : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let k : Pattern 6 := .var 3
  let ks : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let xs : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (part n p (leaf 1) k x)
    (.need (equations n p ks xs)
    (.head (equations n p (fork k ks) (fork x xs))))))))))

def partRecur : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let k : Pattern 6 := .var 2
  let i : Pattern 6 := .var 1
  let xs : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (position p i k)
    (.need (arguments g k xs)
    (.head (part n p (leaf 1) g (binary 0 k (fork i xs)))))))))))

def partFixed : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let g : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (old n g x)
    (.head (part n p b g (unary 1 x))))))))

def formFixed : Program :=
  let n : Pattern 4 := .var 3
  let p : Pattern 4 := .var 2
  let g : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (old n g x)
    (.head (form n p g (unary 0 x)))))))

def formPred : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let k : Pattern 6 := .var 2
  let i : Pattern 6 := .var 1
  let xs : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (position p i k)
    (.need (arguments g k xs)
    (.head (form n p g (call k i xs))))))))))

def oldTensor : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let x : Pattern 4 := .var 1
  let y : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (old n g x)
    (.need (old n g y)
    (.head (old n g (binary 3 x y))))))))

def oldLolli : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let x : Pattern 4 := .var 1
  let y : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (old n g x)
    (.need (old n g y)
    (.head (old n g (binary 4 x y))))))))

def oldConj : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let x : Pattern 4 := .var 1
  let y : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (old n g x)
    (.need (old n g y)
    (.head (old n g (binary 5 x y))))))))

def oldPlus : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let x : Pattern 4 := .var 1
  let y : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (old n g x)
    (.need (old n g y)
    (.head (old n g (binary 6 x y))))))))

def oldBang : Program :=
  let n : Pattern 3 := .var 2
  let g : Pattern 3 := .var 1
  let x : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (old n g x)
    (.head (old n g (unary 7 x))))))

def oldAll : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let s : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (typeTest s)
    (.need (old n (fork s g) x)
    (.head (old n g (binary 8 s x))))))))

def oldEx : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let s : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (typeTest s)
    (.need (old n (fork s g) x)
    (.head (old n g (binary 9 s x))))))))

def oldNabla : Program :=
  let n : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let s : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let i : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (position n i s)
    (.need (old n (fork s g) x)
    (.head (old n g (binary 10 s x)))))))))

def partTensor : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let y : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (part n p b g x)
    (.need (part n p b g y)
    (.head (part n p b g (binary 2 x y))))))))))

def domain1 : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (part n p (leaf 0) g x)
    (.need (part n p (leaf 1) g y)
    (.head (part n p (leaf 1) g (binary 3 x y)))))))))

def domain0 : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (part n p (leaf 1) g x)
    (.need (part n p (leaf 0) g y)
    (.head (part n p (leaf 0) g (binary 3 x y)))))))))

def partConj : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let y : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (part n p b g x)
    (.need (part n p b g y)
    (.head (part n p b g (binary 4 x y))))))))))

def partPlus : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let y : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (part n p b g x)
    (.need (part n p b g y)
    (.head (part n p b g (binary 5 x y))))))))))

def partBang : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let g : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (part n p b g x)
    (.head (part n p b g (unary 6 x))))))))

def partAll : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let s : Pattern 6 := .var 1
  let x : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (typeTest s)
    (.need (part n p b (fork s g) x)
    (.head (part n p b g (binary 7 s x))))))))))

def partEx : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let g : Pattern 6 := .var 2
  let s : Pattern 6 := .var 1
  let x : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (typeTest s)
    (.need (part n p b (fork s g) x)
    (.head (part n p b g (binary 8 s x))))))))))

def partNabla : Program :=
  let n : Pattern 7 := .var 6
  let p : Pattern 7 := .var 5
  let b : Pattern 7 := .var 4
  let g : Pattern 7 := .var 3
  let s : Pattern 7 := .var 2
  let x : Pattern 7 := .var 1
  let i : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (position n i s)
    (.need (part n p b (fork s g) x)
    (.head (part n p b g (binary 9 s x)))))))))))

def formTensor : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (form n p g x)
    (.need (form n p g y)
    (.head (form n p g (binary 2 x y)))))))))

def formLolli : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (form n p g x)
    (.need (form n p g y)
    (.head (form n p g (binary 3 x y)))))))))

def formConj : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (form n p g x)
    (.need (form n p g y)
    (.head (form n p g (binary 4 x y)))))))))

def formPlus : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (form n p g x)
    (.need (form n p g y)
    (.head (form n p g (binary 5 x y)))))))))

def formBang : Program :=
  let n : Pattern 4 := .var 3
  let p : Pattern 4 := .var 2
  let g : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (form n p g x)
    (.head (form n p g (unary 6 x)))))))

def formAll : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let s : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (typeTest s)
    (.need (form n p (fork s g) x)
    (.head (form n p g (binary 7 s x)))))))))

def formEx : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let s : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (typeTest s)
    (.need (form n p (fork s g) x)
    (.head (form n p g (binary 8 s x)))))))))

def formNabla : Program :=
  let n : Pattern 6 := .var 5
  let p : Pattern 6 := .var 4
  let g : Pattern 6 := .var 3
  let s : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let i : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (position n i s)
    (.need (form n p (fork s g) x)
    (.head (form n p g (binary 9 s x))))))))))

def formAllPred : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (scope k)
    (.need (form n (fork k p) g x)
    (.head (form n p g (binary 10 k x)))))))))

def formExPred : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (scope k)
    (.need (form n (fork k p) g x)
    (.head (form n p g (binary 11 k x)))))))))

def contextNil : Program :=
  let n : Pattern 3 := .var 2
  let p : Pattern 3 := .var 1
  let g : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (context n p g (leaf 0)))))

def contextCons : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let g : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let xs : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (form n p g x)
    (.need (context n p g xs)
    (.head (context n p g (fork x xs)))))))))

def program : Program :=
  (.alt (.alt (.alt (.alt (.alt numberZero
    (.alt numberSucc
    scopeNil))
    (.alt scopeCons
    (.alt groupNil
    groupCons)))
    (.alt (.alt argsNil
    (.alt argsCons
    oldAtom))
    (.alt oldEq
    (.alt oldFresh
    oldOne))))
    (.alt (.alt (.alt oldTop
    (.alt oldZero
    oldMu))
    (.alt equationsNil
    (.alt equationsCons
    partRecur)))
    (.alt (.alt partFixed
    (.alt formFixed
    formPred))
    (.alt (.alt oldTensor
    oldLolli)
    (.alt oldConj
    oldPlus)))))
    (.alt (.alt (.alt (.alt oldBang
    (.alt oldAll
    oldEx))
    (.alt oldNabla
    (.alt partTensor
    domain1)))
    (.alt (.alt domain0
    (.alt partConj
    partPlus))
    (.alt partBang
    (.alt partAll
    partEx))))
    (.alt (.alt (.alt partNabla
    (.alt formTensor
    formLolli))
    (.alt formConj
    (.alt formPlus
    formBang)))
    (.alt (.alt formAll
    (.alt formEx
    formNabla))
    (.alt (.alt formAllPred
    formExPred)
    (.alt contextNil
    contextCons))))))

structure Laws (P : X -> Prop) : Prop where
  numberZero : P (numeral tip)
  numberSucc : forall x, P (numeral x) -> P (numeral (next x))
  scopeNil : P (scope (leaf 0))
  scopeCons : forall s g, P (typeTest s) -> P (scope g) -> P (scope (fork s g))
  groupNil : P (group (leaf 0))
  groupCons : forall k p, P (scope k) -> P (group p) -> P (group (fork k p))
  argsNil : forall g, P (arguments g (leaf 0) (leaf 0))
  argsCons : forall g s k x xs, P (termTest g s x) -> P (arguments g k xs) -> P (arguments g (fork s k) (fork x xs))
  oldAtom : forall n g id ar k xs, P (numeral id) -> P (numeral ar) -> P (vectorTest ar k) -> P (arguments g k xs) -> P (old n g (binary 0 (fork (pair tip id) (fork (pair tip ar) k)) xs))
  oldEq : forall n g s x y, P (termTest g s x) -> P (termTest g s y) -> P (old n g (fact 1 s x y))
  oldFresh : forall n g s t x y i, P (position n i s) -> P (termTest g s x) -> P (termTest g t y) -> P (old n g (assumption s t x y))
  oldOne : forall n g, P (old n g (leaf 11))
  oldTop : forall n g, P (old n g (leaf 12))
  oldZero : forall n g, P (old n g (leaf 13))
  oldMu : forall n g p k bs i xs, P (group p) -> P (position p i k) -> P (equations n p p bs) -> P (arguments g k xs) -> P (old n g (names p k bs i xs))
  equationsNil : forall n p, P (equations n p (leaf 0) (leaf 0))
  equationsCons : forall n p k ks x xs, P (part n p (leaf 1) k x) -> P (equations n p ks xs) -> P (equations n p (fork k ks) (fork x xs))
  partRecur : forall n p g k i xs, P (position p i k) -> P (arguments g k xs) -> P (part n p (leaf 1) g (binary 0 k (fork i xs)))
  partFixed : forall n p b g x, P (old n g x) -> P (part n p b g (unary 1 x))
  formFixed : forall n p g x, P (old n g x) -> P (form n p g (unary 0 x))
  formPred : forall n p g k i xs, P (position p i k) -> P (arguments g k xs) -> P (form n p g (call k i xs))
  oldTensor : forall n g x y, P (old n g x) -> P (old n g y) -> P (old n g (binary 3 x y))
  oldLolli : forall n g x y, P (old n g x) -> P (old n g y) -> P (old n g (binary 4 x y))
  oldConj : forall n g x y, P (old n g x) -> P (old n g y) -> P (old n g (binary 5 x y))
  oldPlus : forall n g x y, P (old n g x) -> P (old n g y) -> P (old n g (binary 6 x y))
  oldBang : forall n g x, P (old n g x) -> P (old n g (unary 7 x))
  oldAll : forall n g s x, P (typeTest s) -> P (old n (fork s g) x) -> P (old n g (binary 8 s x))
  oldEx : forall n g s x, P (typeTest s) -> P (old n (fork s g) x) -> P (old n g (binary 9 s x))
  oldNabla : forall n g s x i, P (position n i s) -> P (old n (fork s g) x) -> P (old n g (binary 10 s x))
  partTensor : forall n p b g x y, P (part n p b g x) -> P (part n p b g y) -> P (part n p b g (binary 2 x y))
  domain1 : forall n p g x y, P (part n p (leaf 0) g x) -> P (part n p (leaf 1) g y) -> P (part n p (leaf 1) g (binary 3 x y))
  domain0 : forall n p g x y, P (part n p (leaf 1) g x) -> P (part n p (leaf 0) g y) -> P (part n p (leaf 0) g (binary 3 x y))
  partConj : forall n p b g x y, P (part n p b g x) -> P (part n p b g y) -> P (part n p b g (binary 4 x y))
  partPlus : forall n p b g x y, P (part n p b g x) -> P (part n p b g y) -> P (part n p b g (binary 5 x y))
  partBang : forall n p b g x, P (part n p b g x) -> P (part n p b g (unary 6 x))
  partAll : forall n p b g s x, P (typeTest s) -> P (part n p b (fork s g) x) -> P (part n p b g (binary 7 s x))
  partEx : forall n p b g s x, P (typeTest s) -> P (part n p b (fork s g) x) -> P (part n p b g (binary 8 s x))
  partNabla : forall n p b g s x i, P (position n i s) -> P (part n p b (fork s g) x) -> P (part n p b g (binary 9 s x))
  formTensor : forall n p g x y, P (form n p g x) -> P (form n p g y) -> P (form n p g (binary 2 x y))
  formLolli : forall n p g x y, P (form n p g x) -> P (form n p g y) -> P (form n p g (binary 3 x y))
  formConj : forall n p g x y, P (form n p g x) -> P (form n p g y) -> P (form n p g (binary 4 x y))
  formPlus : forall n p g x y, P (form n p g x) -> P (form n p g y) -> P (form n p g (binary 5 x y))
  formBang : forall n p g x, P (form n p g x) -> P (form n p g (unary 6 x))
  formAll : forall n p g s x, P (typeTest s) -> P (form n p (fork s g) x) -> P (form n p g (binary 7 s x))
  formEx : forall n p g s x, P (typeTest s) -> P (form n p (fork s g) x) -> P (form n p g (binary 8 s x))
  formNabla : forall n p g s x i, P (position n i s) -> P (form n p (fork s g) x) -> P (form n p g (binary 9 s x))
  formAllPred : forall n p g k x, P (scope k) -> P (form n (fork k p) g x) -> P (form n p g (binary 10 k x))
  formExPred : forall n p g k x, P (scope k) -> P (form n (fork k p) g x) -> P (form n p g (binary 11 k x))
  contextNil : forall n p g, P (context n p g (leaf 0))
  contextCons : forall n p g x xs, P (form n p g x) -> P (context n p g xs) -> P (context n p g (fork x xs))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  . intro h
    exact {
      numberZero := h.1.1.1.1.1
      numberSucc := h.1.1.1.1.2.1
      scopeNil := h.1.1.1.1.2.2
      scopeCons := h.1.1.1.2.1
      groupNil := h.1.1.1.2.2.1
      groupCons := h.1.1.1.2.2.2
      argsNil := h.1.1.2.1.1
      argsCons := h.1.1.2.1.2.1
      oldAtom := h.1.1.2.1.2.2
      oldEq := h.1.1.2.2.1
      oldFresh := h.1.1.2.2.2.1
      oldOne := h.1.1.2.2.2.2
      oldTop := h.1.2.1.1.1
      oldZero := h.1.2.1.1.2.1
      oldMu := h.1.2.1.1.2.2
      equationsNil := h.1.2.1.2.1
      equationsCons := h.1.2.1.2.2.1
      partRecur := h.1.2.1.2.2.2
      partFixed := h.1.2.2.1.1
      formFixed := h.1.2.2.1.2.1
      formPred := h.1.2.2.1.2.2
      oldTensor := h.1.2.2.2.1.1
      oldLolli := h.1.2.2.2.1.2
      oldConj := h.1.2.2.2.2.1
      oldPlus := h.1.2.2.2.2.2
      oldBang := h.2.1.1.1.1
      oldAll := h.2.1.1.1.2.1
      oldEx := h.2.1.1.1.2.2
      oldNabla := h.2.1.1.2.1
      partTensor := h.2.1.1.2.2.1
      domain1 := h.2.1.1.2.2.2
      domain0 := h.2.1.2.1.1
      partConj := h.2.1.2.1.2.1
      partPlus := h.2.1.2.1.2.2
      partBang := h.2.1.2.2.1
      partAll := h.2.1.2.2.2.1
      partEx := h.2.1.2.2.2.2
      partNabla := h.2.2.1.1.1
      formTensor := h.2.2.1.1.2.1
      formLolli := h.2.2.1.1.2.2
      formConj := h.2.2.1.2.1
      formPlus := h.2.2.1.2.2.1
      formBang := h.2.2.1.2.2.2
      formAll := h.2.2.2.1.1
      formEx := h.2.2.2.1.2.1
      formNabla := h.2.2.2.1.2.2
      formAllPred := h.2.2.2.2.1.1
      formExPred := h.2.2.2.2.1.2
      contextNil := h.2.2.2.2.2.1
      contextCons := h.2.2.2.2.2.2 }
  . intro h
    exact (And.intro (And.intro (And.intro (And.intro (And.intro h.numberZero
    (And.intro h.numberSucc
    h.scopeNil))
    (And.intro h.scopeCons
    (And.intro h.groupNil
    h.groupCons)))
    (And.intro (And.intro h.argsNil
    (And.intro h.argsCons
    h.oldAtom))
    (And.intro h.oldEq
    (And.intro h.oldFresh
    h.oldOne))))
    (And.intro (And.intro (And.intro h.oldTop
    (And.intro h.oldZero
    h.oldMu))
    (And.intro h.equationsNil
    (And.intro h.equationsCons
    h.partRecur)))
    (And.intro (And.intro h.partFixed
    (And.intro h.formFixed
    h.formPred))
    (And.intro (And.intro h.oldTensor
    h.oldLolli)
    (And.intro h.oldConj
    h.oldPlus)))))
    (And.intro (And.intro (And.intro (And.intro h.oldBang
    (And.intro h.oldAll
    h.oldEx))
    (And.intro h.oldNabla
    (And.intro h.partTensor
    h.domain1)))
    (And.intro (And.intro h.domain0
    (And.intro h.partConj
    h.partPlus))
    (And.intro h.partBang
    (And.intro h.partAll
    h.partEx))))
    (And.intro (And.intro (And.intro h.partNabla
    (And.intro h.formTensor
    h.formLolli))
    (And.intro h.formConj
    (And.intro h.formPlus
    h.formBang)))
    (And.intro (And.intro h.formAll
    (And.intro h.formEx
    h.formNabla))
    (And.intro (And.intro h.formAllPred
    h.formExPred)
    (And.intro h.contextNil
    h.contextCons))))))

end Local
def program := together Terms.program Local.program
def facts (s : Terms.SignatureData) (t : Bits) := exists x, Terms.Input s x /\ t = mark 0 x
abbrev Query (s : Terms.SignatureData) := Holds program (facts s)

theorem rules (s : Terms.SignatureData) : Local.Laws (Query s) :=
  (Local.laws_iff _).mp (Theory.rules program (facts s)).2

theorem includeTerms {s : Terms.SignatureData} {x : Bits} (h : Terms.Query s x) :
    Query s (mark 0 x) :=
  Theory.lift 0 ((scoped_iff _ _ _).mp (Theory.rules program (facts s)).1)
    (fun x m => .intro x (.intro m rfl)) h

theorem reflect {s : Terms.SignatureData} {x : Bits} {P : Bits -> Prop}
    (laws : Local.Laws (both (Terms.meaning s) P)) (h : Query s (mark 1 x)) : P x :=
  holds_iff.mp h _ (includeBoth (Terms.closed s) ((Local.laws_iff _).mpr laws)) (by
    intro _ eq
    let .intro t (.intro m e) := eq
    subst_vars
    exact Terms.inputs s m)

end Logic.Reasoning.Specification.Indexed.Formulas
