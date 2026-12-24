import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Transport

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Extracted substitutions with a syntactic world-map witness. Equal extracted
    maps are equal actions, so candidate indexing does not observe composition
    trees. The witness is syntax, not semantic validity or derivability. -/
structure Action {P Q G H} (h : History S N P G) (k : History S N Q H) where
  terms : Substitution S G H
  predicates : Replacement S N P Q H
  represented : exists m : WorldMap h k,
    @Eq (Substitution S G H) terms m.terms /\ @Eq (Replacement S N P Q H) predicates m.predicates

def Action.ofMap {P Q G H} {h : History S N P G} {k : History S N Q H} (m : WorldMap h k) : Action h k :=
  .mk m.terms m.predicates (.intro m (.intro rfl rfl))

theorem Action.ext {P Q G H} {h : History S N P G} {k : History S N Q H} {m n : Action h k}
    (terms : @Eq (Substitution S G H) m.terms n.terms)
    (predicates : @Eq (Replacement S N P Q H) m.predicates n.predicates) : m = n := by
  cases m
  cases n
  congr 1

def Action.identity {P G} (h : History S N P G) : Action h h := .ofMap (.identity h)

def Action.compose {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) : Action h l where
  terms := composeSubstitution m.terms n.terms
  predicates := Replacement.compose m.predicates n.terms n.predicates
  represented := by
    let .intro m' (.intro ht hp) := m.represented
    let .intro n' (.intro kt kp) := n.represented
    refine .intro (m'.compose n') ?_
    rw [ht, hp, kt, kp]
    exact .intro rfl rfl

def Action.apply {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (a : Formula S N P G) : Formula S N Q H := (a.substitute m.terms).replace m.predicates

def Action.context {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (g : Context S N P G) : Context S N Q H := g.map m.apply

theorem Action.applyIdentity {P G} {h : History S N P G} (a : Formula S N P G) : (Action.identity h).apply a = a := by
  change (a.substitute (identitySubstitution G)).replace (Replacement.identity P G) = a
  rw [Formula.substituteIdentity, Formula.replaceIdentity]

theorem Action.contextIdentity {P G} {h : History S N P G} (g : Context S N P G) : (Action.identity h).context g = g := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [context, List.map_cons, applyIdentity] at *; rw [ih]

theorem Action.applyComposition {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) (a : Formula S N P G) : n.apply (m.apply a) = (m.compose n).apply a :=
  a.actionComposition m.terms m.predicates n.terms n.predicates

theorem Action.contextComposition {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) (g : Context S N P G) : n.context (m.context g) = (m.compose n).context g := by
  simp only [context, List.map_map, Function.comp_def, applyComposition]

theorem Action.leftIdentity {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) :
    (Action.identity h).compose m = m := by
  apply Action.ext
  . rfl
  . change @Eq (Replacement S N P Q H) (Replacement.compose (Replacement.identity P G) m.terms m.predicates) m.predicates
    rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity]

theorem Action.rightIdentity {P Q G H} {h : History S N P G} {k : History S N Q H} (m : Action h k) :
    m.compose (Action.identity k) = m := by
  apply Action.ext
  . exact Inductive.Positive.argsIdentity m.terms
  . change @Eq (Replacement S N P Q H) (Replacement.compose m.predicates (identitySubstitution H) (Replacement.identity Q H)) m.predicates
    rw [Replacement.composeBind, Replacement.mapTermsIdentity, Replacement.bindRightIdentity]

theorem Action.associative {P Q R T G H J L} {h : History S N P G} {k : History S N Q H}
    {l : History S N R J} {v : History S N T L} (m : Action h k) (n : Action k l) (u : Action l v) :
    (m.compose n).compose u = m.compose (n.compose u) :=
  Action.ext (Inductive.Positive.argsComposition _ _ _) (Replacement.composeAssociative _ _ _ _ _)

theorem Derives.action {mode : Mode} {P Q G H} {h : History S N P G} {k : History S N Q H} {g c}
    (p : Derives mode h g c) (m : Action h k) : Derives mode k (m.context g) (m.apply c) := by
  let .intro n (.intro ht hp) := m.represented
  have result := p.substitute n
  change Derives mode k (g.map (fun a => (a.substitute m.terms).replace m.predicates))
    ((c.substitute m.terms).replace m.predicates)
  rw [ht, hp]
  exact result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
