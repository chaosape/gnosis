import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorldRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem InstanceEquality.term {s} (body : Formula S N P (s :: G))
    {fs : List (Equational.Fact S N G)} {t u : Term S G s}
    (eq : Equational.Entails h.terms fs (.equal t u)) :
    InstanceEquality h fs (body.instantiateTerm t) (body.instantiateTerm u) := by
  have result := InstanceEquality.substitute (h := h) body (Substitution.single t) (Substitution.single u)
    (Replacement.identity P G) (by
      intro v z
      cases z with
      | here => exact eq
      | there z => exact Equational.Entails.refl _)
  rw [Formula.replaceIdentity, Formula.replaceIdentity] at result
  exact result

/-- This rule accepts any deep formula as the term context, including
    captured predicate quantifiers and generic binders. -/
theorem Derives.rewriteTerm {mode : Mode} {s} (body : Formula S N P (s :: G))
    {fs : List (Equational.Fact S N G)} {t u : Term S G s} {g : Context S N P G}
    (eq : Equational.Entails h.terms fs (.equal t u))
    (p : Derives mode h g (body.instantiateTerm t)) :
    Derives mode h (fs.map Formula.fact ++ g) (body.instantiateTerm u) :=
  .rewrite (InstanceEquality.term body eq) p

theorem InstanceEquality.predicate {K} (i : Inductive.Kernel.Predicate.Slot P K)
    {fs : List (Equational.Fact S N G)} (args other : Substitution S K G)
    (eq : forall {s} (v : Var K s), Equational.Entails h.terms fs (.equal (args v) (other v))) :
    InstanceEquality h fs (.pred i args) (.pred i other) := by
  have result := InstanceEquality.substitute (h := h) (.pred i (identitySubstitution K)) args other
    (Replacement.identity P G) eq
  rw [Formula.replaceIdentity, Formula.replaceIdentity] at result
  exact result

theorem Derives.predicateCongruence {mode : Mode} {K} (i : Inductive.Kernel.Predicate.Slot P K)
    {fs : List (Equational.Fact S N G)} (args other : Substitution S K G)
    (eq : forall {s} (v : Var K s), Equational.Entails h.terms fs (.equal (args v) (other v))) :
    Derives mode h (fs.map Formula.fact ++ [.pred i args]) (.pred i other) :=
  .rewrite (InstanceEquality.predicate i args other eq) .id

namespace AssumedFacts

/-- The side-world API shares its existing fact prefix and leaves the
    program-independent linear context untouched. -/
theorem Derives.rewrite {mode : Mode} {w : World S N P G} {g : Context S N P G} {a b}
    (eq : InstanceEquality w.history w.facts a b) (p : Derives mode w g a) : Derives mode w g b :=
  Quantified.Derives.contractFacts w.facts (by
    simpa only [List.append_assoc] using Quantified.Derives.rewrite eq p)

theorem Derives.rewriteTerm {mode : Mode} {w : World S N P G} {s} (body : Formula S N P (s :: G))
    {t u : Term S G s} {g : Context S N P G} (eq : w.Proves (.equal t u))
    (p : Derives mode w g (body.instantiateTerm t)) : Derives mode w g (body.instantiateTerm u) :=
  p.rewrite (InstanceEquality.term body eq)

end AssumedFacts
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
