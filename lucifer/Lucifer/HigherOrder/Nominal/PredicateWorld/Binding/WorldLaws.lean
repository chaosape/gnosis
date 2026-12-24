import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.EigenSubstitution

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem Replacement.composeAssociative {P Q R T G H J} (r : Replacement S N P Q G)
    (sigma : Substitution S G H) (q : Replacement S N Q R H)
    (tau : Substitution S H J) (u : Replacement S N R T J) :
    @Eq (Replacement S N P T J) (Replacement.compose (Replacement.compose r sigma q) tau u)
      (Replacement.compose r (composeSubstitution sigma tau) (Replacement.compose q tau u)) := by
  simp only [Replacement.composeBind, Replacement.bindMapTerms,
    Replacement.mapTermsComposition, Replacement.bindAssociative]

/-- World maps are syntax trees, so association of their constructors is not
    literal equality. SameSubstitution compares the extracted term and
    predicate substitutions, without appealing to resource semantics. -/
def WorldMap.SameSubstitution {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m n : WorldMap h k) : Prop :=
  @Eq (Substitution S G H) m.terms n.terms /\ @Eq (Replacement S N P Q H) m.predicates n.predicates

theorem WorldMap.SameSubstitution.refl {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) : m.SameSubstitution m := .intro rfl rfl

theorem WorldMap.SameSubstitution.symm {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k} (eq : m.SameSubstitution n) : n.SameSubstitution m := .intro eq.1.symm eq.2.symm

theorem WorldMap.SameSubstitution.trans {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n u : WorldMap h k} (eq : m.SameSubstitution n) (next : n.SameSubstitution u) :
    m.SameSubstitution u := .intro (eq.1.trans next.1) (eq.2.trans next.2)

theorem WorldMap.SameSubstitution.apply {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k} (eq : m.SameSubstitution n) (a : Formula S N P G) : m.apply a = n.apply a := by
  unfold WorldMap.apply
  rw [eq.1, eq.2]

theorem WorldMap.SameSubstitution.compose {P Q R G H J}
    {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    {m m' : WorldMap h k} {n n' : WorldMap k l}
    (eq : m.SameSubstitution m') (next : n.SameSubstitution n') :
    (m.compose n).SameSubstitution (m'.compose n') := by
  constructor
  next =>
    change @Eq (Substitution S G J) (composeSubstitution m.terms n.terms) (composeSubstitution m'.terms n'.terms)
    rw [eq.1, next.1]
  next =>
    change @Eq (Replacement S N P R J) (Replacement.compose m.predicates n.terms n.predicates)
      (Replacement.compose m'.predicates n'.terms n'.predicates)
    rw [eq.2, next.1, next.2]

theorem WorldMap.composeAssociative {P Q R T G H J L}
    {h : History S N P G} {k : History S N Q H} {l : History S N R J} {v : History S N T L}
    (m : WorldMap h k) (n : WorldMap k l) (u : WorldMap l v) :
    ((m.compose n).compose u).SameSubstitution (m.compose (n.compose u)) :=
  .intro (Inductive.Positive.argsComposition m.terms n.terms u.terms)
    (Replacement.composeAssociative m.predicates n.terms n.predicates u.terms u.predicates)

theorem WorldMap.composeLeftIdentity {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) : ((WorldMap.identity h).compose m).SameSubstitution m := by
  refine .intro rfl ?_
  change @Eq (Replacement S N P Q H) (Replacement.compose (Replacement.identity P G) m.terms m.predicates) m.predicates
  rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity]

theorem WorldMap.composeRightIdentity {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) : (m.compose (WorldMap.identity k)).SameSubstitution m := by
  refine .intro (Inductive.Positive.argsIdentity m.terms) ?_
  change @Eq (Replacement S N P Q H) (Replacement.compose m.predicates (identitySubstitution H) (Replacement.identity Q H)) m.predicates
  rw [Replacement.composeBind, Replacement.mapTermsIdentity, Replacement.bindRightIdentity]

theorem WorldMap.SameSubstitution.liftOrdinary {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k} (eq : m.SameSubstitution n) (s : Ty S.arity) :
    (WorldMap.liftOrdinary s m).SameSubstitution (WorldMap.liftOrdinary s n) := by
  constructor
  next =>
    change @Eq (Substitution S (s :: G) (s :: H)) (Substitution.lift s m.terms) (Substitution.lift s n.terms)
    rw [eq.1]
  next =>
    change @Eq (Replacement S N P Q (s :: H))
      (Replacement.mapTerms m.predicates _) (Replacement.mapTerms n.predicates _)
    rw [eq.2]

theorem WorldMap.SameSubstitution.liftFresh {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k} (eq : m.SameSubstitution n) (s : Ty S.arity) (allowed : List.Mem s N) :
    (WorldMap.liftFresh s allowed m).SameSubstitution (WorldMap.liftFresh s allowed n) := eq.liftOrdinary s

theorem WorldMap.SameSubstitution.liftPredicate {P Q G H} {h : History S N P G} {k : History S N Q H}
    {m n : WorldMap h k} (eq : m.SameSubstitution n) (K : List (Ty S.arity)) :
    (WorldMap.liftPredicate K m).SameSubstitution (WorldMap.liftPredicate K n) := by
  refine .intro eq.1 ?_
  change @Eq (Replacement S N (K :: P) (K :: Q) H) (Replacement.lift K m.predicates) (Replacement.lift K n.predicates)
  rw [eq.2]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
