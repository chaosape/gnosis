import Lucifer.Nominal.Names

namespace Lucifer.Nominal.FunctionSupport

/-- A function into truth values whose transposition support is explicit.
    This is a semantic domain, not an object-language predicate binder. -/
structure SupportedPredicate where
  predicate : Name -> Prop
  support : List Name
  supported : Supports support predicate

def always : SupportedPredicate where
  predicate := fun _ => True
  support := []
  supported := fun _ _ _ _ _ => Iff.rfl

def atName (n : Name) : SupportedPredicate where
  predicate := fun m => m = n
  support := [n]
  supported := by
    intro a b ha hb m
    have na : Not (n = a) := by intro eq; subst a; exact ha (.head _)
    have nb : Not (n = b) := by intro eq; subst b; exact hb (.head _)
    have fixed : swap a b n = n := by simp only [swap, na, nb, ite_false]
    constructor
    . intro eq
      have back := congrArg (swap a b) eq
      simpa only [swap_twice, fixed] using back
    . intro eq
      subst m
      exact fixed

def conjunction (P Q : SupportedPredicate) : SupportedPredicate where
  predicate := fun n => P.predicate n /\ Q.predicate n
  support := P.support ++ Q.support
  supported := by
    intro a b ha hb n
    have aa := outsideAppend.mp ha
    have bb := outsideAppend.mp hb
    exact and_congr (P.supported a b aa.1 bb.1 n) (Q.supported a b aa.2 bb.2 n)

def disjunction (P Q : SupportedPredicate) : SupportedPredicate where
  predicate := fun n => P.predicate n \/ Q.predicate n
  support := P.support ++ Q.support
  supported := by
    intro a b ha hb n
    have aa := outsideAppend.mp ha
    have bb := outsideAppend.mp hb
    exact or_congr (P.supported a b aa.1 bb.1 n) (Q.supported a b aa.2 bb.2 n)

def negation (P : SupportedPredicate) : SupportedPredicate where
  predicate := fun n => Not (P.predicate n)
  support := P.support
  supported := fun a b ha hb n => not_congr (P.supported a b ha hb n)

theorem genericAtFresh (P : SupportedPredicate) (a : Name) (fresh : Outside a P.support) :
    Cofinite P.predicate <-> P.predicate a := cofinite_iff_fresh P.supported fresh

def evenName (n : Name) : Prop := n % 2 = 0

private theorem memberBound {E : List Name} {n : Name} (mem : List.Mem n E) : n <= E.foldr max 0 := by
  induction E with
  | nil => cases mem
  | cons a E ih =>
    cases mem with
    | head => exact Nat.le_max_left ..
    | tail _ mem => exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

/-- Full predicate function spaces contain a value with no finite support:
    swapping a sufficiently large even and odd name changes this predicate. -/
theorem evenNameNotSupported (E : List Name) : Not (Supports E evenName) := by
  intro support
  let bound := E.foldr max 0
  let a := 2 * (bound + 1)
  let b := a + 1
  have ha : Outside a E := by
    intro mem
    have below := memberBound mem
    change a <= bound at below
    change 2 * (bound + 1) <= bound at below
    exact (show forall n : Nat, Not (2 * (n + 1) <= n) from by intro n; omega) bound below
  have hb : Outside b E := by
    intro mem
    have below := memberBound mem
    change b <= bound at below
    change 2 * (bound + 1) + 1 <= bound at below
    exact (show forall n : Nat, Not (2 * (n + 1) + 1 <= n) from by intro n; omega) bound below
  have even : evenName a :=
    (show forall n : Nat, (2 * (n + 1)) % 2 = 0 from by intro n; omega) bound
  have odd : evenName b := by simpa only [swap_left] using (support a b ha hb a).mpr even
  change (2 * (bound + 1) + 1) % 2 = 0 at odd
  exact (show forall n : Nat, Not ((2 * (n + 1) + 1) % 2 = 0) from by intro n; omega) bound odd

/-- A full arrow carrier Name -> Prop cannot satisfy a universal finite
    transposition-support law under the pointwise action on predicates. -/
theorem fullFunctionSpaceNotFinite :
    Not (forall P : Name -> Prop, Exists fun E : List Name => Supports E P) := by
  intro finite
  let .intro E support := finite evenName
  exact evenNameNotSupported E support

theorem evenNameNotRepresentable : Not (Exists fun P : SupportedPredicate => P.predicate = evenName) := by
  intro representation
  let .intro P eq := representation
  exact evenNameNotSupported P.support (eq.subst P.supported)

end Lucifer.Nominal.FunctionSupport
