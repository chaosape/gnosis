import Logic.Reasoning.Higher.Horn.Model
import Logic.Reasoning.Specification.Propositional.Internal.Code

/-! Finitary presentations of a data theory. A library gives a fixed
set of ground equations. Each proof uses only finitely many, expanded
as branches of the existing least definition. No new inference rule,
proof assumption, model condition, or termination oracle is involved. -/
namespace Logic.Reasoning.Specification.Indexed.Theory
open Higher.Horn BinderTrial

def literal : Bits -> Pattern 0
  | .tip => .tip
  | .pair x y => .pair (literal x) (literal y)

theorem evalLiteral (b : Bits) : (literal b).eval (Fin.elim0 : Fin 0 -> Bits) = b := by
  induction b with
  | tip => rfl
  | pair x y ih jh => exact congr (congrArg Bits.pair ih) jh

def supply (d : Program) : List Bits -> Program
  | [] => d
  | b :: bs => .alt (.head (literal b)) (supply d bs)

theorem supply_iff (d : Program) (bs : List Bits) (p : Bits -> Prop) :
    Closed (supply d bs) p <-> Closed d p /\ forall b, List.Mem b bs -> p b := by
  induction bs with
  | nil => exact Iff.intro (fun h => And.intro h (fun _ e => nomatch e)) And.left
  | cons b bs ih =>
    change p ((literal b).eval Fin.elim0) /\ Closed (supply d bs) p <-> _
    rw [evalLiteral, ih]
    constructor
    next =>
      intro k
      refine And.intro k.2.1 ?_
      intro x e
      cases e with
      | head => exact k.1
      | tail _ e => exact k.2.2 x e
    next =>
      intro k
      exact And.intro (k.2 b (.head _)) (And.intro k.1 (fun x e => k.2 x (.tail _ e)))

def Proves (d : Program) (xs : List Bits) (x : Bits) :=
  Higher.Derives .free [] (ask (supply d xs) x)

def Legal (ops : Bits -> Prop) (xs : List Bits) := forall x, List.Mem x xs -> ops x

def Holds (d : Program) (ops : Bits -> Prop) (x : Bits) :=
  exists xs, Legal ops xs /\ Proves d xs x

variable {ops : Bits -> Prop} {d : Program} {x : Bits}

theorem monotone {xs ys : List Bits} (sub : List.Subset xs ys) (h : Proves d xs x) :
    Proves d ys x := by
  apply (exact_iff _ _ _).mpr
  intro p k
  have u := (supply_iff d ys p).mp k
  exact sound ((supply_iff d xs p).mpr (And.intro u.1 (fun _ i => u.2 _ (sub i)))) h

theorem useEquation (e : ops x) : Holds d ops x := by
  refine Exists.intro [x] (And.intro ?_ ?_)
  next =>
    intro y k
    cases k with
    | head => exact e
    | tail _ k => cases k
  apply (exact_iff _ _ _).mpr
  intro p h
  exact ((supply_iff _ _ _).mp h).2 _ (.head _)

private theorem withReserve {n : Nat} (c : Clause n) (v : Fin n -> Bits)
    (xs : List Bits) (ok : Legal ops xs)
    (h : forall ys, List.Subset xs ys -> c.closed (Proves d ys) v) :
    c.closed (Holds d ops) v := by
  induction c generalizing xs with
  | head t => exact Exists.intro xs (And.intro ok (h xs (fun _ p => p)))
  | alt l r ih jh =>
    exact And.intro (ih v xs ok (fun y i => (h y i).1)) (jh v xs ok (fun y i => (h y i).2))
  | bind c ih => exact fun a => ih (extend a v) xs ok (fun y i => h y i a)
  | need t c ih =>
    intro hp
    cases hp; rename_i zs hz
    apply ih v (xs ++ zs)
    next =>
      intro y e
      exact (List.mem_append.mp e).elim (ok y) (hz.1 y)
    intro ys i
    apply h ys (fun _ e => i (List.mem_append.mpr (.inl e)))
    exact monotone (fun _ e => i (List.mem_append.mpr (.inr e))) hz.2

theorem rules (d : Program) (ops : Bits -> Prop) : Closed d (Holds d ops) := by
  apply withReserve _ _ [] (fun _ p => nomatch p)
  intro ys _
  exact ((supply_iff _ _ _).mp (groundRules (supply d ys) .free (V := []) [])).1

theorem holds_iff :
    Holds d ops x <-> forall p : Bits -> Prop, Closed d p ->
      (forall y, ops y -> p y) -> p x := by
  constructor
  next =>
    intro h p k i
    cases h; rename_i xs hx
    exact sound ((supply_iff _ _ _).mpr (And.intro k (fun y m => i y (hx.1 y m)))) hx.2
  next =>
    intro h
    exact h _ (rules d ops) (fun _ e => useEquation e)

/-- Prefix every query with the same tag, including recursive calls.
This lets a larger definition use a previously checked one at a fresh
tag without reinterpreting its recursive occurrences. -/
def mark {X : Type} [Algebra X] (n : Nat) (x : X) :=
  Algebra.pair (Propositional.Internal.num n) x

def namespaceAt (k : Nat) : {n : Nat} -> Clause n -> Clause n
  | _, .head t => .head (mark k t)
  | _, .need t c => .need (mark k t) (namespaceAt k c)
  | _, .alt l r => .alt (namespaceAt k l) (namespaceAt k r)
  | _, .bind c => .bind (namespaceAt k c)

theorem evalMark {X : Type} [Algebra X] {n : Nat} (e : Fin n -> X) (k : Nat) (t : Pattern n) :
    (mark k t).eval e = mark k (t.eval e) := by
  have aux : (Propositional.Internal.num k : Pattern n).eval e =
      Propositional.Internal.num k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (Algebra.pair Algebra.tip) ih
  exact congrArg (fun a => Algebra.pair a (t.eval e)) aux

theorem namespace_iff {X : Type} [Algebra X] {n : Nat} (c : Clause n) (k : Nat)
    (p : X -> Prop) (e : Fin n -> X) :
    (namespaceAt k c).closed p e <-> c.closed (fun x => p (mark k x)) e := by
  induction c with
  | head => simp only [namespaceAt, Clause.closed, evalMark]
  | need _ _ ih => simp only [namespaceAt, Clause.closed, evalMark, ih]
  | alt _ _ ih jh => simp only [namespaceAt, Clause.closed, ih, jh]
  | bind _ ih => simp only [namespaceAt, Clause.closed, ih]

theorem scoped_iff {X : Type} [Algebra X] (d : Program) (k : Nat) (p : X -> Prop) :
    Closed (namespaceAt k d) p <-> Closed d (fun x => p (mark k x)) :=
  namespace_iff d k p Fin.elim0

theorem lift {e : Program} {f : Bits -> Prop} (k : Nat)
    (ok : Closed d (fun v => Holds e f (mark k v)))
    (included : forall y, ops y -> f (mark k y))
    (h : Holds d ops x) : Holds e f (mark k x) :=
  holds_iff.mp h (fun v => Holds e f (mark k v)) ok
    (fun y hy => useEquation (included y hy))

def together (source body : Program) : Program := .alt (namespaceAt 0 source) body

def both (p q : Bits -> Prop) : Bits -> Prop
  | .pair .tip x => p x
  | .pair (.pair _ _) x => q x
  | _ => False

def Reach (d : Program) (x : Bits) := Higher.Derives .free [] (ask d x)

theorem lower {d b : Program} {x : Bits} (h : Reach d x) :
    Reach (together d b) (mark 0 x) :=
  (exact_iff _ _ _).mp h (fun v => Reach (together d b) (mark 0 v))
    ((scoped_iff d 0 _).mp (groundRules (together d b) .free (V := []) []).1)

theorem includeBoth {d b : Program} {p q : Bits -> Prop} (left : Closed d p)
    (right : Closed b (both p q)) : Closed (together d b) (both p q) :=
  And.intro ((scoped_iff _ _ _).mpr left) right

theorem upper {d b : Program} {x : Bits} {p q : Bits -> Prop} (left : Closed d p)
    (right : Closed b (both p q)) (h : Reach (together d b) (mark 1 x)) :
    q x := sound (includeBoth left right) h

theorem upperRules (d b : Program) : Closed b (Reach (together d b)) :=
  (groundRules (together d b) .free (V := []) []).2

end Logic.Reasoning.Specification.Indexed.Theory
