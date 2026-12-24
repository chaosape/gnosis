import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derivation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
variable {S : Signature} {N : List (Ty S.arity)}

/-- A mixed declaration history with a reusable context of pure facts.
    The interpretation as an explicit prefix keeps linear resources separate. -/
structure World (S : Signature) (N : List (Ty S.arity))
    (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) where
  history : History S N P G
  facts : List (Equational.Fact S N G)

def World.base {P G} (h : History S N P G) : World S N P G := .mk h []
def World.assume {P G} (w : World S N P G) (f : Equational.Fact S N G) : World S N P G :=
  .mk w.history (f :: w.facts)
def World.ordinary {P G} (w : World S N P G) (s : Ty S.arity) : World S N P (s :: G) :=
  .mk (.ordinary s w.history) (w.facts.map (Equational.Fact.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s)))
def World.fresh {P G} (w : World S N P G) (s : Ty S.arity) (allowed : List.Mem s N) : World S N P (s :: G) :=
  .mk (.fresh s allowed w.history) (w.facts.map (Equational.Fact.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s)))
def World.predicate {P G} (w : World S N P G) (K : List (Ty S.arity)) : World S N (K :: P) G :=
  .mk (.predicate K w.history) w.facts

abbrev World.Proves {P G} (w : World S N P G) (f : Equational.Fact S N G) := Equational.Entails w.history.terms w.facts f
abbrev World.Inconsistent {P G} (w : World S N P G) := Equational.Inconsistent w.history.terms w.facts

structure World.Map {P Q G H} (w : World S N P G) (v : World S N Q H) where
  scope : WorldMap w.history v.history
  facts : forall f, List.Mem f w.facts -> v.Proves (f.substitute scope.terms)

theorem World.Map.proves {P Q G H} {w : World S N P G} {v : World S N Q H}
    (m : World.Map w v) {f : Equational.Fact S N G} (pf : w.Proves f) : v.Proves (f.substitute m.scope.terms) := by
  apply (assumedFactTransport pf m.scope).replace
  intro a member
  let .intro b (.intro mem eq) := List.mem_map.mp member
  subst a
  exact m.facts b mem

def World.Map.identity {P G} (w : World S N P G) : World.Map w w where
  scope := .identity w.history
  facts := fun f mem => by
    change w.Proves (f.substitute Term.var)
    rw [Equational.Fact.substituteIdentity]
    exact .hyp mem

def World.Map.compose {P Q R G H J} {w : World S N P G} {v : World S N Q H} {u : World S N R J}
    (m : World.Map w v) (n : World.Map v u) : World.Map w u where
  scope := .compose m.scope n.scope
  facts := fun f mem => by
    have result := n.proves (m.facts f mem)
    rwa [Equational.Fact.substituteComposition] at result

def World.Map.liftPredicate {P Q G H} {w : World S N P G} {v : World S N Q H}
    (K : List (Ty S.arity)) (m : World.Map w v) : World.Map (w.predicate K) (v.predicate K) where
  scope := .liftPredicate K m.scope
  facts := m.facts

def World.Map.assume {P Q G H} {w : World S N P G} {v : World S N Q H}
    (m : World.Map w v) (f : Equational.Fact S N G) : World.Map (w.assume f) (v.assume (f.substitute m.scope.terms)) where
  scope := m.scope
  facts := fun a mem => by
    cases mem with
    | head => exact .hyp (.head _)
    | tail _ member => exact (m.facts a member).weaken (fun _ hm => .tail _ hm)

abbrev Derives (mode : Mode) {P G} (w : World S N P G) (g : Context S N P G) (c : Formula S N P G) :=
  Quantified.Derives mode w.history (w.facts.map Formula.fact ++ g) c
abbrev CutFree {P G} := Derives (S := S) (N := N) .free (P := P) (G := G)
abbrev Provable {P G} := Derives (S := S) (N := N) .full (P := P) (G := G)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
