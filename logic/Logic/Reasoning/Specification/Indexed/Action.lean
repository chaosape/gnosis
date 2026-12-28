import Logic.Reasoning.Specification.Indexed.Terms

/-! Environments are programs on de Bruijn positions. Entering a lambda
keeps its newest position and weakens the images of older positions.
Composition evaluates the first image in the second environment. -/
namespace Logic.Reasoning.Specification.Indexed.Action

open Higher.Horn Higher.Horn.Algebra BinderTrial
open Theory (mark)
open Lookup (up)
open Terms (varCode constCode appCode lamCode)

variable {X : Type} [Algebra X]
def unitEnv : X := mark 0 tip
def shift : X := mark 1 tip
def under (e : X) := mark 2 e
def push (x e : X) := mark 3 (pair x e)
def compose (e f : X) := mark 4 (pair e f)
def append (xs e : X) := mark 5 (pair xs e)
def lookup (e i : X) := mark 0 (pair e i)
def run (e x : X) := mark 1 (pair e x)
def many (e xs : X) := mark 2 (pair e xs)
def wrap (ks e : X) := mark 3 (pair ks e)
def single (x : X) := push x unitEnv

def identityClause : Program :=
  let i : Pattern 1 := .var 0
  .bind (.head (pair (lookup unitEnv i) (varCode i)))

def weakenClause : Program :=
  let i : Pattern 1 := .var 0
  .bind (.head (pair (lookup shift i) (varCode (up i))))

def keepClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (pair (lookup (under e) (leaf 0)) (varCode (leaf 0))))

def liftClause : Program :=
  let e : Pattern 4 := .var 3
  let i : Pattern 4 := .var 2
  let t : Pattern 4 := .var 1
  let u : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (pair (lookup e i) (t)) (
    .need (pair (run shift t) (u)) (
    .head (pair (lookup (under e) (up i)) (u))))))))

def headClause : Program :=
  let x : Pattern 2 := .var 1
  let e : Pattern 2 := .var 0
  .bind (.bind (.head (pair (lookup (push x e) (leaf 0)) (x))))

def tailClause : Program :=
  let x : Pattern 4 := .var 3
  let e : Pattern 4 := .var 2
  let i : Pattern 4 := .var 1
  let t : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (pair (lookup e i) (t)) (
    .head (pair (lookup (push x e) (up i)) (t)))))))

def chainClause : Program :=
  let e : Pattern 5 := .var 4
  let f : Pattern 5 := .var 3
  let i : Pattern 5 := .var 2
  let t : Pattern 5 := .var 1
  let u : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (pair (lookup e i) (t)) (
    .need (pair (run f t) (u)) (
    .head (pair (lookup (compose e f) i) (u)))))))))

def emptyClause : Program :=
  let e : Pattern 3 := .var 2
  let i : Pattern 3 := .var 1
  let t : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (pair (lookup e i) (t)) (
    .head (pair (lookup (append (leaf 0) e) i) (t))))))

def prefixHeadClause : Program :=
  let x : Pattern 3 := .var 2
  let xs : Pattern 3 := .var 1
  let e : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (pair (lookup (append (fork x xs) e) (leaf 0)) (x)))))

def prefixTailClause : Program :=
  let x : Pattern 5 := .var 4
  let xs : Pattern 5 := .var 3
  let e : Pattern 5 := .var 2
  let i : Pattern 5 := .var 1
  let t : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (pair (lookup (append xs e) i) (t)) (
    .head (pair (lookup (append (fork x xs) e) (up i)) (t))))))))

def variableAtClause : Program :=
  let e : Pattern 3 := .var 2
  let i : Pattern 3 := .var 1
  let t : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (pair (lookup e i) (t)) (
    .head (pair (run e (varCode i)) (t))))))

def constantClause : Program :=
  let e : Pattern 3 := .var 2
  let c : Pattern 3 := .var 1
  let xs : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (pair (run e (constCode c xs)) (constCode c xs)))))

def applicationClause : Program :=
  let e : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let f : Pattern 6 := .var 3
  let x : Pattern 6 := .var 2
  let u : Pattern 6 := .var 1
  let v : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (pair (run e f) (u)) (
    .need (pair (run e x) (v)) (
    .head (pair (run e (appCode a f x)) (appCode a u v))))))))))

def lambdaClause : Program :=
  let e : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (pair (run (under e) x) (y)) (
    .head (pair (run e (lamCode a b x)) (lamCode a b y))))))))

def noneClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (pair (many e (leaf 0)) (leaf 0)))

def moreClause : Program :=
  let e : Pattern 5 := .var 4
  let x : Pattern 5 := .var 3
  let xs : Pattern 5 := .var 2
  let y : Pattern 5 := .var 1
  let ys : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (pair (run e x) (y)) (
    .need (pair (many e xs) (ys)) (
    .head (pair (many e (fork x xs)) (fork y ys)))))))))

def baseClause : Program :=
  let e : Pattern 1 := .var 0
  .bind (.head (pair (wrap (leaf 0) e) (e)))

def stepClause : Program :=
  let s : Pattern 4 := .var 3
  let ks : Pattern 4 := .var 2
  let e : Pattern 4 := .var 1
  let f : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (pair (wrap ks e) (f)) (
    .head (pair (wrap (fork s ks) e) (under f)))))))

def program : Program :=
  (.alt (.alt (.alt (.alt identityClause
    weakenClause)
    (.alt keepClause
    liftClause))
    (.alt (.alt headClause
    tailClause)
    (.alt chainClause
    (.alt emptyClause
    prefixHeadClause))))
    (.alt (.alt (.alt prefixTailClause
    variableAtClause)
    (.alt constantClause
    applicationClause))
    (.alt (.alt lambdaClause
    noneClause)
    (.alt moreClause
    (.alt baseClause
    stepClause)))))

structure Laws (P : X -> Prop) : Prop where
  identity (i : X) :
    P (pair (lookup unitEnv i) (varCode i))
  weaken (i : X) :
    P (pair (lookup shift i) (varCode (up i)))
  keep (e : X) :
    P (pair (lookup (under e) (leaf 0)) (varCode (leaf 0)))
  lift (e i t u : X) :
    P (pair (lookup e i) (t)) ->
    P (pair (run shift t) (u)) ->
    P (pair (lookup (under e) (up i)) (u))
  head (x e : X) :
    P (pair (lookup (push x e) (leaf 0)) (x))
  tail (x e i t : X) :
    P (pair (lookup e i) (t)) ->
    P (pair (lookup (push x e) (up i)) (t))
  chain (e f i t u : X) :
    P (pair (lookup e i) (t)) ->
    P (pair (run f t) (u)) ->
    P (pair (lookup (compose e f) i) (u))
  empty (e i t : X) :
    P (pair (lookup e i) (t)) ->
    P (pair (lookup (append (leaf 0) e) i) (t))
  prefixHead (x xs e : X) :
    P (pair (lookup (append (fork x xs) e) (leaf 0)) (x))
  prefixTail (x xs e i t : X) :
    P (pair (lookup (append xs e) i) (t)) ->
    P (pair (lookup (append (fork x xs) e) (up i)) (t))
  variableAt (e i t : X) :
    P (pair (lookup e i) (t)) ->
    P (pair (run e (varCode i)) (t))
  constant (e c xs : X) :
    P (pair (run e (constCode c xs)) (constCode c xs))
  application (e a f x u v : X) :
    P (pair (run e f) (u)) ->
    P (pair (run e x) (v)) ->
    P (pair (run e (appCode a f x)) (appCode a u v))
  lambda (e a b x y : X) :
    P (pair (run (under e) x) (y)) ->
    P (pair (run e (lamCode a b x)) (lamCode a b y))
  none (e : X) :
    P (pair (many e (leaf 0)) (leaf 0))
  more (e x xs y ys : X) :
    P (pair (run e x) (y)) ->
    P (pair (many e xs) (ys)) ->
    P (pair (many e (fork x xs)) (fork y ys))
  base (e : X) :
    P (pair (wrap (leaf 0) e) (e))
  step (s ks e f : X) :
    P (pair (wrap ks e) (f)) ->
    P (pair (wrap (fork s ks) e) (under f))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  next =>
    intro h
    exact {
      identity := h.1.1.1.1
      weaken := h.1.1.1.2
      keep := h.1.1.2.1
      lift := h.1.1.2.2
      head := h.1.2.1.1
      tail := h.1.2.1.2
      chain := h.1.2.2.1
      empty := h.1.2.2.2.1
      prefixHead := h.1.2.2.2.2
      prefixTail := h.2.1.1.1
      variableAt := h.2.1.1.2
      constant := h.2.1.2.1
      application := h.2.1.2.2
      lambda := h.2.2.1.1
      none := h.2.2.1.2
      more := h.2.2.2.1
      base := h.2.2.2.2.1
      step := h.2.2.2.2.2 }
  next =>
    intro h
    exact (And.intro (And.intro (And.intro (And.intro h.identity
      h.weaken)
      (And.intro h.keep
      h.lift))
      (And.intro (And.intro h.head
      h.tail)
      (And.intro h.chain
      (And.intro h.empty
      h.prefixHead))))
      (And.intro (And.intro (And.intro h.prefixTail
      h.variableAt)
      (And.intro h.constant
      h.application))
      (And.intro (And.intro h.lambda
      h.none)
      (And.intro h.more
      (And.intro h.base
      h.step)))))

inductive Eval : Bits -> Bits -> Prop where
  | identity {i : Bits} :
    Eval (lookup unitEnv i) (varCode i)
  | weaken {i : Bits} :
    Eval (lookup shift i) (varCode (up i))
  | keep {e : Bits} :
    Eval (lookup (under e) (leaf 0)) (varCode (leaf 0))
  | lift {e i t u : Bits} :
    Eval (lookup e i) (t) ->
    Eval (run shift t) (u) ->
    Eval (lookup (under e) (up i)) (u)
  | head {x e : Bits} :
    Eval (lookup (push x e) (leaf 0)) (x)
  | tail {x e i t : Bits} :
    Eval (lookup e i) (t) ->
    Eval (lookup (push x e) (up i)) (t)
  | chain {e f i t u : Bits} :
    Eval (lookup e i) (t) ->
    Eval (run f t) (u) ->
    Eval (lookup (compose e f) i) (u)
  | empty {e i t : Bits} :
    Eval (lookup e i) (t) ->
    Eval (lookup (append (leaf 0) e) i) (t)
  | prefixHead {x xs e : Bits} :
    Eval (lookup (append (fork x xs) e) (leaf 0)) (x)
  | prefixTail {x xs e i t : Bits} :
    Eval (lookup (append xs e) i) (t) ->
    Eval (lookup (append (fork x xs) e) (up i)) (t)
  | variableAt {e i t : Bits} :
    Eval (lookup e i) (t) ->
    Eval (run e (varCode i)) (t)
  | constant {e c xs : Bits} :
    Eval (run e (constCode c xs)) (constCode c xs)
  | application {e a f x u v : Bits} :
    Eval (run e f) (u) ->
    Eval (run e x) (v) ->
    Eval (run e (appCode a f x)) (appCode a u v)
  | lambda {e a b x y : Bits} :
    Eval (run (under e) x) (y) ->
    Eval (run e (lamCode a b x)) (lamCode a b y)
  | none {e : Bits} :
    Eval (many e (leaf 0)) (leaf 0)
  | more {e x xs y ys : Bits} :
    Eval (run e x) (y) ->
    Eval (many e xs) (ys) ->
    Eval (many e (fork x xs)) (fork y ys)
  | base {e : Bits} :
    Eval (wrap (leaf 0) e) (e)
  | step {s ks e f : Bits} :
    Eval (wrap ks e) (f) ->
    Eval (wrap (fork s ks) e) (under f)

def meaning : Bits -> Prop
  | .tip => False
  | .pair z t => Eval z t

theorem closed : Closed program meaning := by
  apply (laws_iff _).mpr
  exact {
    identity := fun _ => Eval.identity
    weaken := fun _ => Eval.weaken
    keep := fun _ => Eval.keep
    lift := fun _ _ _ _ p0 p1 => Eval.lift p0 p1
    head := fun _ _ => Eval.head
    tail := fun _ _ _ _ p0 => Eval.tail p0
    chain := fun _ _ _ _ _ p0 p1 => Eval.chain p0 p1
    empty := fun _ _ _ p0 => Eval.empty p0
    prefixHead := fun _ _ _ => Eval.prefixHead
    prefixTail := fun _ _ _ _ _ p0 => Eval.prefixTail p0
    variableAt := fun _ _ _ p0 => Eval.variableAt p0
    constant := fun _ _ _ => Eval.constant
    application := fun _ _ _ _ _ _ p0 p1 => Eval.application p0 p1
    lambda := fun _ _ _ _ _ p0 => Eval.lambda p0
    none := fun _ => Eval.none
    more := fun _ _ _ _ _ p0 p1 => Eval.more p0 p1
    base := fun _ => Eval.base
    step := fun _ _ _ _ p0 => Eval.step p0 }

theorem eval_iff {m : RMode} {z t : Bits} :
    Higher.Derives m [] (ask program (pair z t)) <-> Eval z t := by
  constructor
  next => exact fun h => sound closed h
  next =>
    intro h
    have l := (laws_iff _).mp (groundRules program m (V := []) [])
    induction h with
    | identity => exact l.identity _
    | weaken => exact l.weaken _
    | keep => exact l.keep _
    | lift _ _ ih0 ih1 => exact l.lift _ _ _ _ ih0 ih1
    | head => exact l.head _ _
    | tail _ ih0 => exact l.tail _ _ _ _ ih0
    | chain _ _ ih0 ih1 => exact l.chain _ _ _ _ _ ih0 ih1
    | empty _ ih0 => exact l.empty _ _ _ ih0
    | prefixHead => exact l.prefixHead _ _ _
    | prefixTail _ ih0 => exact l.prefixTail _ _ _ _ _ ih0
    | variableAt _ ih0 => exact l.variableAt _ _ _ ih0
    | constant => exact l.constant _ _ _
    | application _ _ ih0 ih1 => exact l.application _ _ _ _ _ _ ih0 ih1
    | lambda _ ih0 => exact l.lambda _ _ _ _ _ ih0
    | none => exact l.none _
    | more _ _ ih0 ih1 => exact l.more _ _ _ _ _ ih0 ih1
    | base => exact l.base _
    | step _ ih0 => exact l.step _ _ _ _ ih0

theorem functional {z x y : Bits} (h : Eval z x) (q : Eval z y) : x = y := by
  induction h generalizing y <;> cases q <;> try rfl
  case lift.lift | chain.chain =>
    rename_i ih jh _ p q
    cases ih p
    exact jh q
  case application.application | more.more =>
    rename_i ih jh _ _ p q
    cases ih p
    cases jh q
    rfl
  case lambda.lambda | step.step =>
    rename_i ih _ p
    cases ih p
    rfl
  all_goals
    rename_i ih p
    exact ih p

end Logic.Reasoning.Specification.Indexed.Action
