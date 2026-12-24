import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.HistoryFacts
import Lucifer.HigherOrder.Nominal.Equational.TermCongruence
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementComposition

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Two instances of the same deep formula with equal term arguments and
    identical captured predicate replacements. This is a syntactic equality
    certificate, not an assumption about object derivability. -/
inductive InstanceEquality {P G} (h : History S N P G) (fs : List (Equational.Fact S N G)) :
    Formula S N P G -> Formula S N P G -> Prop where
  | substitute {Q H} (body : Formula S N Q H) (sigma tau : Substitution S H G)
      (labels : Replacement S N Q P G)
      (equal : forall {s} (v : Var H s), Equational.Entails h.terms fs (.equal (sigma v) (tau v))) :
      InstanceEquality h fs ((body.substitute sigma).replace labels) ((body.substitute tau).replace labels)

theorem InstanceEquality.transport {P Q G H} {h : History S N P G} {k : History S N Q H}
    {fs : List (Equational.Fact S N G)} {a b : Formula S N P G}
    (eq : InstanceEquality h fs a b) (m : WorldMap h k) :
    InstanceEquality k (fs.map (Equational.Fact.substitute m.terms)) (m.apply a) (m.apply b) := by
  cases eq with
  | substitute body sigma tau labels equal =>
    change InstanceEquality k _ (((body.substitute sigma).replace labels).substitute m.terms |>.replace m.predicates)
      (((body.substitute tau).replace labels).substitute m.terms |>.replace m.predicates)
    rw [Formula.actionComposition, Formula.actionComposition]
    exact .substitute body (composeSubstitution sigma m.terms) (composeSubstitution tau m.terms)
      (Replacement.compose labels m.terms m.predicates)
      (fun v => assumedFactTransport (equal v) m)

theorem InstanceEquality.symm {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {a b : Formula S N P G}
    (eq : InstanceEquality h fs a b) : InstanceEquality h fs b a := by
  cases eq with
  | substitute body sigma tau labels equal =>
    exact .substitute body tau sigma labels (fun v => .symm (equal v))

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
