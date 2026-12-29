import Logic.Reasoning.Specification.Indexed.Action

/-! Beta/eta conversion in R. Every intermediate term in a conversion
chain is checked at the same scope and type. Beta substitution and eta
weakening use the R term evaluator. No normal forms are supplied. -/
namespace Logic.Reasoning.Specification.Indexed.Conversion

open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (count)
open Terms (appCode lamCode varCode)
open Formation (fn)
open Action (run shift single)
variable {X : Type} [Algebra X]

def sortOf (a : X) := mark 0 (Terms.domain a)
def typed (g a t : X) := mark 0 (Terms.term g a t)
def evaluate (e t v : X) := mark 1 (pair (run e t) v)
def equiv (g a t u : X) := mark 2 (pair g (pair a (pair t u)))

namespace Local
def refl : Program :=
  let g : Pattern 3 := .var 2
  let a : Pattern 3 := .var 1
  let t : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (typed g a t)
    (.head (equiv g a t t)))))

def symm : Program :=
  let g : Pattern 4 := .var 3
  let a : Pattern 4 := .var 2
  let t : Pattern 4 := .var 1
  let u : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (equiv g a t u)
    (.head (equiv g a u t))))))

def trans : Program :=
  let g : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let t : Pattern 5 := .var 2
  let u : Pattern 5 := .var 1
  let v : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (equiv g a t u)
    (.need (equiv g a u v)
    (.head (equiv g a t v))))))))

def app : Program :=
  let g : Pattern 7 := .var 6
  let a : Pattern 7 := .var 5
  let b : Pattern 7 := .var 4
  let f : Pattern 7 := .var 3
  let k : Pattern 7 := .var 2
  let x : Pattern 7 := .var 1
  let y : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (sortOf a)
    (.need (equiv g (fn a b) f k)
    (.need (equiv g a x y)
    (.head (equiv g b (appCode a f x) (appCode a k y))))))))))))

def lam : Program :=
  let g : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let x : Pattern 5 := .var 1
  let y : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (equiv (fork a g) b x y)
    (.head (equiv g (fn a b) (lamCode a b x) (lamCode a b y))))))))

def beta : Program :=
  let g : Pattern 6 := .var 5
  let a : Pattern 6 := .var 4
  let b : Pattern 6 := .var 3
  let t : Pattern 6 := .var 2
  let x : Pattern 6 := .var 1
  let v : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (sortOf a)
    (.need (typed (fork a g) b t)
    (.need (typed g a x)
    (.need (evaluate (single x) t v)
    (.head (equiv g b (appCode a (lamCode a b t) x) v)))))))))))

def eta : Program :=
  let g : Pattern 5 := .var 4
  let a : Pattern 5 := .var 3
  let b : Pattern 5 := .var 2
  let f : Pattern 5 := .var 1
  let k : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (typed g (fn a b) f)
    (.need (evaluate shift f k)
    (.head (equiv g (fn a b) (lamCode a b (appCode a k (varCode (leaf 0)))) f))))))))

def program : Program :=
  (.alt (.alt refl
    (.alt symm
    trans))
    (.alt (.alt app
    lam)
    (.alt beta
    eta)))

structure Laws (P : X -> Prop) : Prop where
  refl : forall g a t, P (typed g a t) -> P (equiv g a t t)
  symm : forall g a t u, P (equiv g a t u) -> P (equiv g a u t)
  trans : forall g a t u v, P (equiv g a t u) -> P (equiv g a u v) -> P (equiv g a t v)
  app : forall g a b f k x y, P (sortOf a) -> P (equiv g (fn a b) f k) -> P (equiv g a x y) -> P (equiv g b (appCode a f x) (appCode a k y))
  lam : forall g a b x y, P (equiv (fork a g) b x y) -> P (equiv g (fn a b) (lamCode a b x) (lamCode a b y))
  beta : forall g a b t x v, P (sortOf a) -> P (typed (fork a g) b t) -> P (typed g a x) -> P (evaluate (single x) t v) -> P (equiv g b (appCode a (lamCode a b t) x) v)
  eta : forall g a b f k, P (typed g (fn a b) f) -> P (evaluate shift f k) -> P (equiv g (fn a b) (lamCode a b (appCode a k (varCode (leaf 0)))) f)

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  . intro h
    exact {
      refl := h.1.1
      symm := h.1.2.1
      trans := h.1.2.2
      app := h.2.1.1
      lam := h.2.1.2
      beta := h.2.2.1
      eta := h.2.2.2 }
  . intro h
    exact (And.intro (And.intro h.refl
    (And.intro h.symm
    h.trans))
    (And.intro (And.intro h.app
    h.lam)
    (And.intro h.beta
    h.eta)))

end Local

def program : Program :=
  .alt (namespaceAt 0 Terms.program) (.alt (namespaceAt 1 Action.program) Local.program)
variable (s : Terms.SignatureData)
def facts (x : Bits) := exists t, Terms.Input s t /\ x = mark 0 t
abbrev Query := Holds program (facts s)
abbrev SortOK (x : Bits) := Holds Formation.core (Types.Arity s.arity) (Formation.typeOf x)

inductive Related : Bits -> Bits -> Bits -> Bits -> Prop where
  | refl {g a t} :
    Terms.Typed s g a t ->
    Related g a t t
  | symm {g a t u} :
    Related g a t u ->
    Related g a u t
  | trans {g a t u v} :
    Related g a t u ->
    Related g a u v ->
    Related g a t v
  | app {g a b f k x y} :
    SortOK s a ->
    Related g (fn a b) f k ->
    Related g a x y ->
    Related g b (appCode a f x) (appCode a k y)
  | lam {g a b x y} :
    Related (fork a g) b x y ->
    Related g (fn a b) (lamCode a b x) (lamCode a b y)
  | beta {g a b t x v} :
    SortOK s a ->
    Terms.Typed s (fork a g) b t ->
    Terms.Typed s g a x ->
    Action.Eval (run (single x) t) v ->
    Related g b (appCode a (lamCode a b t) x) v
  | eta {g a b f k} :
    Terms.Typed s g (fn a b) f ->
    Action.Eval (run shift f) k ->
    Related g (fn a b) (lamCode a b (appCode a k (varCode (leaf 0)))) f

def meaning : Bits -> Prop
  | .pair i t => match count i, t with
    | 0, x => Terms.meaning s x
    | 1, x => Reach Action.program x
    | 2, .pair g (.pair a (.pair x y)) => Related s g a x y
    | _, _ => False
  | _ => False

theorem closed : Closed program (meaning s) := by
  refine .intro ((scoped_iff _ _ _).mpr (Terms.closed s)) (.intro
    ((scoped_iff _ _ _).mpr (groundRules Action.program .free (V := []) []))
    ((Local.laws_iff _).mpr ?_))
  exact {
    refl _ _ _ h := Related.refl h
    symm _ _ _ _ h := Related.symm h
    trans _ _ _ _ _ p q := Related.trans p q
    app _ _ _ _ _ _ _ a p q := Related.app a p q
    lam _ _ _ _ _ p := Related.lam p
    beta _ _ _ _ _ _ a t x h := Related.beta a t x ((Action.eval_iff (m := .free)).mp h)
    eta _ _ _ _ _ f h := Related.eta f ((Action.eval_iff (m := .free)).mp h) }

theorem inputs {x} (h : facts s x) : meaning s x := by
  let .intro _ (.intro m eq) := h
  subst x
  exact Terms.inputs s m

theorem rules : Local.Laws (Query s) :=
  (Local.laws_iff _).mp (Theory.rules program (facts s)).2.2

variable {s} {g a x y t : Bits}

theorem includeTerms (p : Terms.Query s x) : Query s (mark 0 x) :=
  Theory.lift 0 ((scoped_iff _ _ _).mp (Theory.rules program (facts s)).1)
    (fun x m => .intro x (.intro m rfl)) p

theorem typeProof (p : SortOK s a) : Query s (sortOf a) :=
  includeTerms (Terms.liftTypes s p)

theorem termProof (p : Terms.Typed s g a x) : Query s (typed g a x) :=
  includeTerms ((Terms.typed_iff s).mpr p)

theorem computation (p : Action.Eval (run t x) y) : Query s (evaluate t x y) :=
  (exact_iff _ _ _).mp ((Action.eval_iff (m := .free)).mpr p) _
    ((scoped_iff _ _ _).mp (Theory.rules program (facts s)).2.1)

theorem related_iff : Query s (equiv g a x y) <-> Related s g a x y := by
  refine Iff.intro (fun h => holds_iff.mp h _ (closed s) (fun _ => inputs s)) ?_
  intro h
  induction h with
  | refl t => exact (rules s).refl _ _ _ (termProof t)
  | symm _ ih => exact (rules s).symm _ _ _ _ ih
  | trans _ _ ih jh => exact (rules s).trans _ _ _ _ _ ih jh
  | app k _ _ ih jh => exact (rules s).app _ _ _ _ _ _ _ (typeProof k) ih jh
  | lam _ ih => exact (rules s).lam _ _ _ _ _ ih
  | beta a t x h =>
    exact (rules s).beta _ _ _ _ _ _
      (typeProof a) (termProof t) (termProof x) (computation h)
  | eta f h => exact (rules s).eta _ _ _ _ _ (termProof f) (computation h)

end Logic.Reasoning.Specification.Indexed.Conversion
