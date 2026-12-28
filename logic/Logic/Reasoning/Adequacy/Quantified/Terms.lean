import Logic.Reasoning.Adequacy.Quantified.Lookup
import Logic.Reasoning.Adequacy.Quantified.Formation
import Logic.Reasoning.Specification.Indexed.Terms

/-! Exact open term formation. Variables, formal scheme parameters,
constant identifiers and nominal permissions have distinct roles.
A proof in R must reconstruct a term at the supplied signature. -/
namespace Logic.Reasoning.Adequacy.Quantified.Terms
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Specification.Indexed
open BinderTrial (Bits)
open Specification.Indexed.Terms
open Specification.Indexed.Lookup (Entry up)
open Specification.Propositional.Internal (num)
open Specification.Indexed.Theory (Holds)

variable {a : Nat -> Nat} {k n : Nat} {S : Logic.HigherOrder.Signature}
  {G : List (Ty S.arity)} {s : Ty S.arity}

def path : Nat -> Bits
  | 0 => leaf 0
  | i+1 => up (path i)

def bundle : (k : Nat) -> (Fin k -> Bits) -> Bits
  | 0, _ => ground (leaf 0)
  | k+1, f => branch (f 0) (bundle k (fun i => f i.succ))

def expression : TypeExpr a n -> Bits
  | .param i => hole (path i.val)
  | .base i => ground (leaf i)
  | .arrow x y => branch (ground (leaf 0)) (branch (expression x) (expression y))
  | .con c f => branch (ground (leaf (c+1))) (bundle _ (fun i => expression (f i)))

def signature (S : Logic.HigherOrder.Signature) : SignatureData :=
  .mk S.arity S.parameters (fun c => expression (S.constantType c))

theorem entry_unique {g i x y} (p : Entry g i x) (q : Entry g i y) : x = y := by
  induction p with
  | head => cases q; rfl
  | tail _ _ ih => cases q; apply ih; assumption

theorem fill_unique {g t x y} (p : Fill g t x) (q : Fill g t y) : x = y := by
  induction p generalizing y with
  | closedValue => cases q; rfl
  | formal p => cases q; exact entry_unique p (by assumption)
  | build _ _ ih jh =>
    cases q
    exact congr (congrArg fork (ih (by assumption))) (jh (by assumption))

theorem paramAt (f : Fin n -> Ty a) (i : Fin n) :
    Entry (data f) (path i.val) (data (f i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact .head (data (f 0)) (data (fun i : Fin n => f i.succ))
    | succ j => exact .tail (data (f 0)) (ih (fun i => f i.succ) j)

theorem fill_bundle (g : Bits) (u : Fin k -> Bits) (t : Fin k -> Ty a)
    (ok : forall i, Fill g (u i) (data (t i))) : Fill g (bundle k u) (data t) := by
  induction k with
  | zero => exact .closedValue (leaf 0)
  | succ k ih => exact .build (ok 0) (ih (fun i => u i.succ)
      (fun i => t i.succ) (fun i => ok i.succ))

theorem fill_expr (t : TypeExpr a n) (f : Fin n -> Ty a) :
    Fill (data f) (expression t) (data (t.subst f)) := by
  induction t with
  | param i => exact .formal (paramAt f i)
  | base i => exact .closedValue (leaf i)
  | arrow _ _ ih jh => exact .build (.closedValue (leaf 0)) (.build ih jh)
  | con c k ih =>
    exact .build (.closedValue (leaf (c+1)))
      (fill_bundle (data f) _ (fun i => (k i).subst f) ih)

theorem instantiate_iff (S : Logic.HigherOrder.Signature) (t : TypeExpr S.arity n)
    (f : Fin n -> Ty S.arity) (y : Bits) :
    Query (signature S) (inst (data f) (expression t) y) <-> y = data (t.subst f) := by
  rw [fill_iff]
  constructor
  next => exact fun h => fill_unique h (fill_expr t f)
  next => intro h; rw [h]; exact fill_expr t f

theorem type_iff (a : Nat -> Nat) (x : Bits) :
    Holds Specification.Indexed.Formation.core (Types.Arity a)
      (Specification.Indexed.Formation.typeOf x) <-> exists t : Ty a, x = data t := by
  rw [Types.supported]
  exact Formation.finite_iff (m := .free) a x

theorem args_iff (a : Nat -> Nat) (n : Nat) (x : Bits) :
    Holds Specification.Indexed.Formation.core (Types.Arity a)
      (Specification.Indexed.Formation.vector (num n) x) <->
      exists f : Fin n -> Ty a, x = data f := by
  rw [Types.supported]
  constructor
  next =>
    intro h
    cases h; rename_i cs hc
    have w := (Specification.Indexed.Formation.well_iff (i := some n)
      (m := .free) (a := a) (cs := cs) (x := x)).mp hc
    cases Formation.reconstruct w; rename_i f hf
    exact Exists.intro f hf.2
  next =>
    intro h
    cases h; rename_i f e
    rw [e]
    let cs := (List.ofFn (fun i => Formation.symbols (f i))).flatten
    have incl (i : Fin n) : Formation.Covered cs (f i) := by
      intro j hj
      exact List.mem_flatten.mpr (Exists.intro _ (And.intro
        (List.mem_ofFn.mpr (Exists.intro i rfl)) hj))
    exact Exists.intro cs ((Specification.Indexed.Formation.well_iff
      (i := some n) (x := data f)).mpr
      (Formation.vectorIntro f (fun i => Formation.introduce _ (incl i))))

theorem encodeTerm (t : Logic.HigherOrder.Term S G s) :
    Typed (signature S) (data G) (data s) (data t) := by
  induction t with
  | @var g a v =>
    have p := (Lookup.variableAt_iff (m := .free) (G := g) (s := data a) (i := data v)).mpr
      (Exists.intro a (Exists.intro v (And.intro rfl rfl)))
    exact .variableAt (Specification.Indexed.Lookup.entry_iff.mp p)
  | @const g c f =>
    exact .constant (data g) c ((args_iff S.arity _ (data f)).mpr (Exists.intro f rfl))
      (fill_expr (S.constantType c) f)
  | app _ _ ih jh => exact .application ih jh
  | @lam g a b _ ih =>
    exact .lambda ((type_iff S.arity _).mpr (Exists.intro a rfl)) ih

theorem arrow_parts (t : Ty a) {x y : Bits}
    (h : Specification.Indexed.Formation.fn x y = data t) :
    exists p q : Ty a, t = .arrow p q /\ x = data p /\ y = data q := by
  cases t with
  | param i => exact Fin.elim0 i
  | base => cases h
  | con => cases h
  | arrow p q =>
    refine Exists.intro p (Exists.intro q (And.intro rfl ?_))
    change fork _ (fork x y) = fork _ (fork (data p) (data q)) at h
    cases h
    exact And.intro rfl rfl

theorem recoverTerm (S : Logic.HigherOrder.Signature) {g x a : Bits}
    (p : Typed (signature S) g a x) (G : List (Ty S.arity)) (e : g = data G) :
    exists s : Ty S.arity, exists t : Logic.HigherOrder.Term S G s, a = data s /\ x = data t := by
  induction p generalizing G with
  | variableAt h =>
    cases Lookup.variableAtRecover h G e; rename_i s hs
    cases hs; rename_i i hi
    rw [hi.2]
    exact Exists.intro s (Exists.intro (.var i) (And.intro hi.1 rfl))
  | @constant _ c xs b h k =>
    cases (args_iff S.arity (S.parameters c) xs).mp h; rename_i f ef
    rw [ef] at k
    rw [ef]
    exact Exists.intro _ (Exists.intro (.const c f)
      (And.intro (fill_unique k (fill_expr (S.constantType c) f)) rfl))
  | @application g a b f x _ _ ih jh =>
    cases ih G e; rename_i s hs
    cases hs; rename_i u hu
    cases arrow_parts s hu.1; rename_i i hi
    cases hi; rename_i o ho
    cases jh G e; rename_i d hd
    cases hd; rename_i v hv
    have eq : i = d := Basics.data_inj (ho.2.1.symm.trans hv.1)
    subst d
    rw [hu.2, hv.2, ho.2.1]
    cases ho.1
    exact Exists.intro o (Exists.intro (.app u v) (And.intro ho.2.2 rfl))
  | @lambda g a b x h _ ih =>
    cases (type_iff S.arity a).mp h; rename_i i hi
    have eg : fork a g = data (i :: G) := by rw [hi,e]; rfl
    cases ih (i :: G) eg; rename_i o ho
    cases ho; rename_i u hu
    rw [hi, hu.1, hu.2]
    exact Exists.intro (.arrow i o) (Exists.intro (.lam u) (And.intro rfl rfl))

theorem term_iff (S : Logic.HigherOrder.Signature) (G : List (Ty S.arity)) (a x : Bits) :
    Query (signature S) (term (data G) a x) <->
      exists s : Ty S.arity, exists t : Logic.HigherOrder.Term S G s, a = data s /\ x = data t := by
  rw [typed_iff]
  constructor
  next => exact fun h => recoverTerm S h G rfl
  next =>
    intro h
    cases h; rename_i s hs
    cases hs; rename_i t ht
    rw [ht.1, ht.2]
    exact encodeTerm t

end Logic.Reasoning.Adequacy.Quantified.Terms
