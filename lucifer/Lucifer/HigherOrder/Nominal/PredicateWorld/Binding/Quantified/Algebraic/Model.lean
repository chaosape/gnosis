import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Parameters
import Lucifer.HigherOrder.Quantified.Indexed.Model

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
open Lucifer.HigherOrder.Quantified.Indexed (Hom)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Algebra-valued interpretation over mixed histories. Opaque fixed leaves
    are signature generators; expanded specifications use only atoms and tests.
    Predicate quantifiers are interpreted in extended fibers, not by restricting
    their syntax to a predicative fragment. -/
structure Base (S : Signature) (N : List (Ty S.arity)) where
  fiber : {P G : _} -> History S N P G -> AlgebraModel
  reindex : {P Q G H : _} -> {h : History S N P G} -> {k : History S N Q H} -> Action h k -> Hom (fiber h) (fiber k)
  fixed : {P G : _} -> (h : History S N P G) -> Inductive.Positive.Formula S N G -> (fiber h).Carrier
  pred : {P G K : _} -> (h : History S N P G) -> Slot P K -> Substitution S K G -> (fiber h).Carrier
  all : {P G : _} -> (h : History S N P G) -> (s : Ty S.arity) -> (fiber (.ordinary s h)).Carrier -> (fiber h).Carrier
  ex : {P G : _} -> (h : History S N P G) -> (s : Ty S.arity) -> (fiber (.ordinary s h)).Carrier -> (fiber h).Carrier
  allPred : {P G : _} -> (h : History S N P G) -> (K : List (Ty S.arity)) -> (fiber (.predicate K h)).Carrier -> (fiber h).Carrier
  exPred : {P G : _} -> (h : History S N P G) -> (K : List (Ty S.arity)) -> (fiber (.predicate K h)).Carrier -> (fiber h).Carrier
  generic : {P G : _} -> (h : History S N P G) -> (s : Ty S.arity) -> (allowed : List.Mem s N) ->
    (fiber (.fresh s allowed h)).Carrier -> (fiber h).Carrier

namespace Base
variable (M : Base S N)

def interp {P G} (h : History S N P G) : Formula S N P G -> (M.fiber h).Carrier
  | .fixed a => M.fixed h a
  | .pred i args => M.pred h i args
  | .tensor a b => (M.fiber h).mul (interp h a) (interp h b)
  | .lolli a b => (M.fiber h).hom (interp h a) (interp h b)
  | .conj a b => (M.fiber h).meet (interp h a) (interp h b)
  | .plus a b => (M.fiber h).join (interp h a) (interp h b)
  | .bang a => (M.fiber h).box (interp h a)
  | .all s a => M.all h s (interp (.ordinary s h) a)
  | .ex s a => M.ex h s (interp (.ordinary s h) a)
  | .allPred K a => M.allPred h K (interp (.predicate K h) a)
  | .exPred K a => M.exPred h K (interp (.predicate K h) a)
  | .nabla s allowed a => M.generic h s allowed (interp (.fresh s allowed h) a)

def context {P G} (h : History S N P G) : Context S N P G -> (M.fiber h).Carrier
  | [] => (M.fiber h).unit
  | a :: g => (M.fiber h).mul (M.interp h a) (context h g)

def termWeakening {P G} (h : History S N P G) (s : Ty S.arity) := M.reindex (Action.ofMap (.dropOrdinary h s))
def predicateWeakening {P G} (h : History S N P G) (K : List (Ty S.arity)) := M.reindex (Action.ofMap (.dropPredicate h K))
def freshWeakening {P G} (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) := M.reindex (Action.ofMap (.dropFresh h s allowed))
def termInstance {P G s} (h : History S N P G) (t : Term S G s) := M.reindex (Action.ofMap (.assignTerm t (.identity h)))
def predicateInstance {P G K} (h : History S N P G) (a : Formula S N P (K ++ G)) := M.reindex (Action.ofMap (.assignPredicate a (.identity h)))

def Valid {P G} (h : History S N P G) (g : Context S N P G) (a : Formula S N P G) : Prop :=
  (M.fiber h).le (M.context h g) (M.interp h a)

theorem singleton {P G} (h : History S N P G) (a : Formula S N P G) : M.context h [a] = M.interp h a := by
  rw [context, context, (M.fiber h).comm, (M.fiber h).leftId]

theorem append {P G} (h : History S N P G) (g d : Context S N P G) :
    M.context h (g ++ d) = (M.fiber h).mul (M.context h g) (M.context h d) := by
  induction g with
  | nil => exact ((M.fiber h).leftId _).symm
  | cons a g ih => simp only [List.cons_append, context, ih, (M.fiber h).assoc]

theorem perm {P G} (h : History S N P G) {g d : Context S N P G} (p : g.Perm d) : M.context h g = M.context h d := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [context, ih]
  | swap a b g => simp only [context, <- (M.fiber h).assoc]; rw [(M.fiber h).comm (M.interp h a) (M.interp h b)]
  | trans p q ih jh => exact ih.trans jh

end Base

/-- A mixed-history linear doctrine. All laws concern algebra elements,
    substitution, or the independently presented pure equational theory.
    No field assumes logical derivability, soundness, cut or completeness.
    Generic discharge is lax monoidal; it is not an ordinary quantifier
    adjunction and does not identify separately scoped names. -/
structure Model (S : Signature) (N : List (Ty S.arity)) extends Base S N where
  identity : forall {P G} (h : History S N P G) x, (reindex (.identity h)).map x = x
  compose : forall {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) x, (reindex n).map ((reindex m).map x) = (reindex (m.compose n)).map x
  naturality : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) a,
    toBase.interp k (m.apply a) = (reindex m).map (toBase.interp h a)
  one : forall {P G} (h : History S N P G), fixed h .one = (fiber h).unit
  top : forall {P G} (h : History S N P G), fixed h .top = (fiber h).greatest
  zero : forall {P G} (h : History S N P G), fixed h .zero = (fiber h).least
  allAdj : forall {P G} (h : History S N P G) s x y,
    (fiber (.ordinary s h)).le ((toBase.termWeakening h s).map x) y <-> (fiber h).le x (all h s y)
  exAdj : forall {P G} (h : History S N P G) s x y,
    (fiber h).le (ex h s x) y <-> (fiber (.ordinary s h)).le x ((toBase.termWeakening h s).map y)
  allPredAdj : forall {P G} (h : History S N P G) K x y,
    (fiber (.predicate K h)).le ((toBase.predicateWeakening h K).map x) y <-> (fiber h).le x (allPred h K y)
  exPredAdj : forall {P G} (h : History S N P G) K x y,
    (fiber h).le (exPred h K x) y <-> (fiber (.predicate K h)).le x ((toBase.predicateWeakening h K).map y)
  allMap : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) s x,
    (reindex m).map (all h s x) = all k s ((reindex (m.liftArguments [s])).map x)
  exMap : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) s x,
    (reindex m).map (ex h s x) = ex k s ((reindex (m.liftArguments [s])).map x)
  allPredMap : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) K x,
    (reindex m).map (allPred h K x) = allPred k K ((reindex (m.liftPredicate K)).map x)
  exPredMap : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) K x,
    (reindex m).map (exPred h K x) = exPred k K ((reindex (m.liftPredicate K)).map x)
  genericMap : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) s (allowed : List.Mem s N) x,
    (reindex m).map (generic h s allowed x) = generic k s allowed ((reindex (m.liftFresh s allowed)).map x)
  termSection : forall {P G s} (h : History S N P G) (t : Term S G s) x,
    (toBase.termInstance h t).map ((toBase.termWeakening h s).map x) = x
  predicateSection : forall {P G K} (h : History S N P G) (v : Formula S N P (K ++ G)) x,
    (toBase.predicateInstance h v).map ((toBase.predicateWeakening h K).map x) = x
  genericMono : forall {P G} (h : History S N P G) s (allowed : List.Mem s N) {x y},
    (fiber (.fresh s allowed h)).le x y -> (fiber h).le (generic h s allowed x) (generic h s allowed y)
  genericUnit : forall {P G} (h : History S N P G) s (allowed : List.Mem s N),
    (fiber h).le (fiber h).unit (generic h s allowed (fiber (.fresh s allowed h)).unit)
  genericMul : forall {P G} (h : History S N P G) s (allowed : List.Mem s N) x y,
    (fiber h).le ((fiber h).mul (generic h s allowed x) (generic h s allowed y))
      (generic h s allowed ((fiber (.fresh s allowed h)).mul x y))
  genericOutside : forall {P G} (h : History S N P G) s (allowed : List.Mem s N) x y,
    (fiber h).le ((fiber h).mul (generic h s allowed x) y)
      (generic h s allowed ((fiber (.fresh s allowed h)).mul x ((toBase.freshWeakening h s allowed).map y)))
  genericCounit : forall {P G} (h : History S N P G) s (allowed : List.Mem s N) x,
    (fiber h).le (generic h s allowed ((toBase.freshWeakening h s allowed).map x)) x
  factDrop : forall {P G} (h : History S N P G) f, (fiber h).le (toBase.interp h (.fact f)) (fiber h).unit
  factBox : forall {P G} (h : History S N P G) f,
    (fiber h).le (toBase.interp h (.fact f)) ((fiber h).box (toBase.interp h (.fact f)))
  facts : forall {P G} (h : History S N P G) fs f, Equational.Entails h.terms fs f ->
    (fiber h).le (toBase.context h (fs.map Formula.fact)) (toBase.interp h (.fact f))
  inconsistent : forall {P G} (h : History S N P G) fs, Equational.Inconsistent h.terms fs ->
    (fiber h).le (toBase.context h (fs.map Formula.fact)) (fiber h).least
  congruence : forall {P Q G H} {h : History S N P G} {k : History S N Q H} (m n : Action h k) fs,
    @Eq (Replacement S N P Q H) m.predicates n.predicates ->
    (forall {s} (v : Var G s), Equational.Entails k.terms fs (.equal (m.terms v) (n.terms v))) ->
    forall x, (fiber k).le ((fiber k).mul (toBase.context k (fs.map Formula.fact)) ((reindex m).map x)) ((reindex n).map x)

def Valid {P G} (h : History S N P G) (g : Context S N P G) (a : Formula S N P G) : Prop :=
  forall M : Model S N, M.toBase.Valid h g a

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
