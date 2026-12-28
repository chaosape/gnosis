import Logic.Reasoning.Specification.Indexed.Types
import Logic.Reasoning.Specification.Indexed.Lookup

/-! Term formation with explicit instantiation. The only data declarations
are constructor arities and uninstantiated type schemes. The R program
performs vector length checks and fills the type parameters itself. -/
namespace Logic.Reasoning.Specification.Indexed.Terms

open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (num count count_num)
variable {X : Type} [Algebra X]

def ground (x : X) := pair (num 0) x
def hole (i : X) := pair (num 1) i
def branch (l r : X) := pair (num 2) (pair l r)

def varCode (i : X) := fork (leaf 0) i
def constCode (c xs : X) := fork (leaf 1) (fork c xs)
def appCode (a f x : X) := fork (leaf 2) (fork a (fork f x))
def lamCode (a b x : X) := fork (leaf 3) (fork a (fork b x))

def look (g i a : X) := mark 0 (Lookup.atIndex g i a)
def domain (a : X) := mark 1 (Formation.typeOf a)
def args (n xs : X) := mark 1 (Formation.vector n xs)
def decl (c n b : X) := mark 2 (pair c (pair n b))
def inst (g b t : X) := mark 3 (pair g (pair b t))
def term (g t x : X) := mark 4 (pair g (pair t x))

namespace Local

def closedValueClause : Program :=
  let g : Pattern 2 := .var 1
  let a : Pattern 2 := .var 0
  .bind (.bind (.head (inst g (ground a) a)))

def formalClause : Program :=
  let g : Pattern 3 := .var 2
  let i : Pattern 3 := .var 1
  let a : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (look g i a) (
    .head (inst g (hole i) a)))))

def buildClause : Program :=
  let g : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (inst g a x) (
    .need (inst g b y) (
    .head (inst g (branch a b) (fork x y)))))))))

def variableAtClause : Program :=
  let g : Pattern 3 := .var 2
  let i : Pattern 3 := .var 1
  let a : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (look g i a) (
    .head (term g a (varCode i))))))

def constantClause : Program :=
  let g : Pattern 6 := .var 5
  let c : Pattern 6 := .var 4
  let n : Pattern 6 := .var 3
  let b : Pattern 6 := .var 2
  let xs : Pattern 6 := .var 1
  let t : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (decl c n b) (
    .need (args n xs) (
    .need (inst xs b t) (
    .head (term g t (constCode c xs)))))))))))

def applicationClause : Program :=
  let g : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let x : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (term g (Formation.fn a b) f) (
    .need (term g a x) (
    .head (term g b (appCode a f x)))))))))

def lambdaClause : Program :=
  let g : Pattern 4 := .var 3
  let a : Pattern 4 := .var 2
  let b : Pattern 4 := .var 1
  let x : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (domain a) (
    .need (term (fork a g) b x) (
    .head (term g (Formation.fn a b) (lamCode a b x))))))))

def program : Program :=
  (.alt (.alt closedValueClause
    (.alt formalClause
    buildClause))
    (.alt (.alt variableAtClause
    constantClause)
    (.alt applicationClause
    lambdaClause)))

structure Laws (P : X -> Prop) : Prop where
  closedValue (g a : X) :
    P (inst g (ground a) a)
  formal (g i a : X) :
    P (look g i a) ->
    P (inst g (hole i) a)
  build (g a b x y : X) :
    P (inst g a x) ->
    P (inst g b y) ->
    P (inst g (branch a b) (fork x y))
  variableAt (g i a : X) :
    P (look g i a) ->
    P (term g a (varCode i))
  constant (g c n b xs t : X) :
    P (decl c n b) ->
    P (args n xs) ->
    P (inst xs b t) ->
    P (term g t (constCode c xs))
  application (g a b f x : X) :
    P (term g (Formation.fn a b) f) ->
    P (term g a x) ->
    P (term g b (appCode a f x))
  lambda (g a b x : X) :
    P (domain a) ->
    P (term (fork a g) b x) ->
    P (term g (Formation.fn a b) (lamCode a b x))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  next =>
    intro h
    exact {
      closedValue := h.1.1
      formal := h.1.2.1
      build := h.1.2.2
      variableAt := h.2.1.1
      constant := h.2.1.2
      application := h.2.2.1
      lambda := h.2.2.2 }
  next =>
    intro h
    exact (And.intro (And.intro h.closedValue
      (And.intro h.formal
      h.build))
      (And.intro (And.intro h.variableAt
      h.constant)
      (And.intro h.application
      h.lambda)))

end Local

def program : Program :=
  .alt (namespaceAt 0 Lookup.program) (.alt (namespaceAt 1 Formation.core) Local.program)

structure SignatureData where
  arity : Nat -> Nat
  parameters : Nat -> Nat
  scheme : Nat -> Bits

variable (s : SignatureData)
inductive Input : Bits -> Prop where
  | arities {x} : Types.Arity s.arity x -> Input (mark 1 x)
  | constant (c : Nat) : Input (decl (leaf c) (num (s.parameters c)) (s.scheme c))

inductive Fill (g : Bits) : Bits -> Bits -> Prop where
  | closedValue (x : Bits) : Fill g (ground x) x
  | formal {i a} : Lookup.Entry g i a -> Fill g (hole i) a
  | build {a b x y} : Fill g a x -> Fill g b y -> Fill g (branch a b) (fork x y)

inductive Typed : Bits -> Bits -> Bits -> Prop where
  | variableAt {g i a} : Lookup.Entry g i a -> Typed g a (varCode i)
  | constant (g : Bits) (c : Nat) {xs t} :
    Holds Formation.core (Types.Arity s.arity) (Formation.vector (num (s.parameters c)) xs) ->
    Fill xs (s.scheme c) t -> Typed g t (constCode (leaf c) xs)
  | application {g a b f x} : Typed g (Formation.fn a b) f -> Typed g a x ->
    Typed g b (appCode a f x)
  | lambda {g a b x} :
    Holds Formation.core (Types.Arity s.arity) (Formation.typeOf a) ->
    Typed (fork a g) b x -> Typed g (Formation.fn a b) (lamCode a b x)

def meaning : Bits -> Prop
  | .pair n body =>
    match count n, body with
    | 0, t => Higher.Derives .free [] (ask Lookup.program t)
    | 1, t => Holds Formation.core (Types.Arity s.arity) t
    | 2, .pair c (.pair k b) =>
      exists i, c = leaf i /\ k = num (s.parameters i) /\ b = s.scheme i
    | 3, .pair g (.pair b t) => Fill g b t
    | 4, .pair g (.pair t x) => Typed s g t x
    | _, _ => False
  | .tip => False

theorem inputs {x} (h : Input s x) : meaning s x := by
  cases h with
  | arities e => exact useEquation e
  | constant c => exact Exists.intro c (And.intro rfl (And.intro rfl rfl))

theorem closed : Closed program (meaning s) := by
  refine And.intro ((scoped_iff _ _ _).mpr ?_) (And.intro
    ((scoped_iff _ _ _).mpr ?_) ((Local.laws_iff _).mpr ?_))
  next => exact groundRules Lookup.program .free (V := []) []
  next => exact Theory.rules Formation.core (Types.Arity s.arity)
  exact {
    closedValue := fun _ x => Fill.closedValue x
    formal := fun _ _ _ p => Fill.formal ((Lookup.entry_iff (m := .free)).mp p)
    build := fun _ _ _ _ _ p q => Fill.build p q
    variableAt := fun _ _ _ p => Typed.variableAt ((Lookup.entry_iff (m := .free)).mp p)
    constant := by
      intro g c n b xs t p q r
      cases p; rename_i i hi
      rw [hi.1]
      rw [hi.2.1] at q
      rw [hi.2.2] at r
      exact Typed.constant g i q r
    application := fun _ _ _ _ _ p q => Typed.application p q
    lambda := fun _ _ _ _ p q => Typed.lambda p q }

abbrev Query := Holds program (Input s)

theorem rules : Local.Laws (Query s) :=
  (Local.laws_iff _).mp (Theory.rules program (Input s)).2.2

theorem liftTypes {x} (h : Holds Formation.core (Types.Arity s.arity) x) :
    Query s (mark 1 x) :=
  Theory.lift 1 ((scoped_iff _ _ _).mp (Theory.rules program (Input s)).2.1)
    (fun _ p => .arities p) h

theorem liftLookup {g i a} (h : Lookup.Entry g i a) : Query s (look g i a) := by
  have law := (scoped_iff Lookup.program 0 _).mp (Theory.rules program (Input s)).1
  induction h with
  | head => exact law.1 _ _
  | tail _ _ ih => exact law.2 _ _ _ _ ih

theorem fill_iff {g b t} : Query s (inst g b t) <-> Fill g b t := by
  constructor
  next => exact fun h => holds_iff.mp h (meaning s) (closed s) (fun _ => inputs s)
  next =>
    intro h
    induction h with
    | closedValue => exact (rules s).closedValue _ _
    | formal p => exact (rules s).formal _ _ _ (liftLookup s p)
    | build _ _ ih jh => exact (rules s).build _ _ _ _ _ ih jh

theorem typed_iff {g t x} : Query s (term g t x) <-> Typed s g t x := by
  constructor
  next => exact fun h => holds_iff.mp h (meaning s) (closed s) (fun _ => inputs s)
  next =>
    intro h
    induction h with
    | variableAt p => exact (rules s).variableAt _ _ _ (liftLookup s p)
    | constant _ c p q =>
      exact (rules s).constant _ _ _ _ _ _ (useEquation (Input.constant (s := s) c)) (liftTypes s p) ((fill_iff s).mpr q)
    | application _ _ ih jh => exact (rules s).application _ _ _ _ _ ih jh
    | lambda p _ ih => exact (rules s).lambda _ _ _ _ (liftTypes s p) ih

end Logic.Reasoning.Specification.Indexed.Terms
