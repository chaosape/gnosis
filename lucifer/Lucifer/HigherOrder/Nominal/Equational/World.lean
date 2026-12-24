import Lucifer.HigherOrder.Nominal.Equational.Theory
import Lucifer.HigherOrder.Quantified.Substitution

namespace Lucifer.HigherOrder.Nominal.Equational
open Lucifer.HigherOrder.Quantified (weakeningSubstitution liftSubstitution instantiateSubstitution substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

structure World (S : Signature) (N : List (Ty S.arity)) (G : List (Ty S.arity)) where
  history : Scoped.History S N G
  facts : List (Fact S N G)

namespace World

def base {G} (hist : Scoped.History S N G) : World S N G := .mk hist []
def ordinary {G} (s : Ty S.arity) (w : World S N G) : World S N (s :: G) :=
  .mk (.ordinary s w.history) (w.facts.map (Fact.substitute (weakeningSubstitution s)))
def fresh {G} (s : Ty S.arity) (allowed : List.Mem s N) (w : World S N G) : World S N (s :: G) :=
  .mk (.fresh s allowed w.history) (w.facts.map (Fact.substitute (weakeningSubstitution s)))
def assume {G} (w : World S N G) (f : Fact S N G) : World S N G := .mk w.history (f :: w.facts)

abbrev Proves {G} (w : World S N G) (f : Fact S N G) := Entails w.history w.facts f
abbrev Inconsistent {G} (w : World S N G) := Equational.Inconsistent w.history w.facts

structure Map {G H} (g : World S N G) (h : World S N H) where
  scope : Scoped.History.Map g.history h.history
  facts : forall f, List.Mem f g.facts -> h.Proves (f.substitute scope.terms)

def Map.terms {G H} {g : World S N G} {h : World S N H} (m : Map g h) : Substitution S G H := m.scope.terms

theorem Map.transport {G H} {g : World S N G} {h : World S N H} (m : Map g h) {f : Fact S N G}
    (p : g.Proves f) : h.Proves (f.substitute m.terms) := p.transport m.scope m.facts

def Map.id {G} (g : World S N G) : Map g g where
  scope := .id g.history
  facts := fun f mem => by
    simpa only [Scoped.History.Map.terms, Fact.substituteIdentity] using Entails.hyp mem

def Map.comp {G H K} {g : World S N G} {h : World S N H} {k : World S N K}
    (m : Map g h) (n : Map h k) : Map g k where
  scope := .comp m.scope n.scope
  facts := fun f mem => by
    have result := n.transport (m.facts f mem)
    simpa only [Map.terms, Scoped.History.Map.terms, Fact.substituteComposition] using result

def Map.dropOrdinary {G} (s : Ty S.arity) (g : World S N G) : Map g (ordinary s g) where
  scope := .dropOrdinary s g.history
  facts := fun f mem => .hyp (List.mem_map.mpr (.intro f (.intro mem rfl)))

def Map.dropFresh {G} (s : Ty S.arity) (allowed : List.Mem s N) (g : World S N G) : Map g (fresh s allowed g) where
  scope := .dropFresh s allowed g.history
  facts := fun f mem => .hyp (List.mem_map.mpr (.intro f (.intro mem rfl)))

theorem factLiftWeaken {G H} (sigma : Substitution S G H) (s : Ty S.arity) (f : Fact S N G) :
    (f.substitute (weakeningSubstitution s)).substitute (liftSubstitution s sigma) =
      (f.substitute sigma).substitute (weakeningSubstitution s) := by
  cases f <;> simp only [Fact.substitute, substituteByWeakening, substWeaken]

def Map.liftOrdinary {G H} {g : World S N G} {h : World S N H} (s : Ty S.arity) (m : Map g h) :
    Map (ordinary s g) (ordinary s h) where
  scope := .liftOrdinary s m.scope
  facts := fun f mem => by
    let .intro a (.intro member eq) := List.mem_map.mp mem
    subst f
    have result := (dropOrdinary s h).transport (m.facts a member)
    simpa only [Proves, ordinary, fresh, Map.terms, Map.dropOrdinary, Map.dropFresh, Scoped.History.Map.terms, factLiftWeaken] using result

def Map.liftFresh {G H} {g : World S N G} {h : World S N H} (s : Ty S.arity) (allowed : List.Mem s N) (m : Map g h) :
    Map (fresh s allowed g) (fresh s allowed h) where
  scope := .liftFresh s allowed m.scope
  facts := fun f mem => by
    let .intro a (.intro member eq) := List.mem_map.mp mem
    subst f
    have result := (dropFresh s allowed h).transport (m.facts a member)
    simpa only [Proves, ordinary, fresh, Map.terms, Map.dropOrdinary, Map.dropFresh, Scoped.History.Map.terms, factLiftWeaken] using result

private theorem instantiateWeakenTerm {G s t} (x : Term S G s) (value : Term S G t) :
    subst (Substitution.single x) (weaken s value) = value := HigherOrder.instantiateWeaken value x

def instantiate {G s} (g : World S N G) (t : Term S G s) : Map (ordinary s g) g where
  scope := Scoped.History.instantiate g.history t
  facts := fun f mem => by
    let .intro a (.intro member eq) := List.mem_map.mp mem
    subst f
    have identity : (a.substitute (weakeningSubstitution s)).substitute
        (Scoped.History.instantiate g.history t).terms = a := by
      rw [Scoped.History.instantiateTerms]
      cases a <;> simp only [Fact.substitute, substituteByWeakening, instantiateWeakenTerm]
    exact identity.symm.subst (Entails.hyp member)

theorem instantiateTerms {G s} (g : World S N G) (t : Term S G s) :
    ((instantiate g t).terms : Substitution S (s :: G) G) =
      (instantiateSubstitution s t : Substitution S (s :: G) G) := Scoped.History.instantiateTerms g.history t

def Map.addFact {G} (g : World S N G) (f : Fact S N G) : Map g (g.assume f) where
  scope := .id g.history
  facts := fun a mem => by
    simp only [Scoped.History.Map.terms, Fact.substituteIdentity]
    exact .hyp (.tail f mem)

def Map.discharge {G} (g : World S N G) (f : Fact S N G) (p : g.Proves f) : Map (g.assume f) g where
  scope := .id g.history
  facts := fun a mem => by
    simp only [Scoped.History.Map.terms, Fact.substituteIdentity]
    cases mem with
    | head => exact p
    | tail _ mem => exact .hyp mem

def Map.liftAssume {G H} {g : World S N G} {h : World S N H} (m : Map g h) (f : Fact S N G) :
    Map (g.assume f) (h.assume (f.substitute m.terms)) where
  scope := m.scope
  facts := fun a mem => by
    cases mem with
    | head => exact .hyp (.head _)
    | tail _ mem =>
      have result := (addFact h (f.substitute m.terms)).transport (m.facts a mem)
      simpa only [Proves, assume, Map.terms, Map.addFact, Scoped.History.Map.terms, Fact.substituteIdentity] using result

theorem Map.inconsistent {G H} {g : World S N G} {h : World S N H} (m : Map g h)
    (p : g.Inconsistent) : h.Inconsistent := by
  let .intro s (.intro allowed (.intro t proof)) := p
  exact .intro s (.intro allowed (.intro (subst m.terms t) (m.transport proof)))

theorem Map.liftOrdinaryTerms {G H} {g : World S N G} {h : World S N H} (s : Ty S.arity) (m : Map g h) :
    ((m.liftOrdinary s).terms : Substitution S (s :: G) (s :: H)) =
      (liftSubstitution s m.terms : Substitution S (s :: G) (s :: H)) := rfl

theorem Map.liftFreshTerms {G H} {g : World S N G} {h : World S N H} (s : Ty S.arity) (allowed : List.Mem s N) (m : Map g h) :
    ((m.liftFresh s allowed).terms : Substitution S (s :: G) (s :: H)) =
      (liftSubstitution s m.terms : Substitution S (s :: G) (s :: H)) := rfl

theorem Map.liftAssumeTerms {G H} {g : World S N G} {h : World S N H} (m : Map g h) (f : Fact S N G) :
    ((m.liftAssume f).terms : Substitution S G H) = (m.terms : Substitution S G H) := rfl

def Map.assumeTarget {G H} {g : World S N G} {h : World S N H} (m : Map g h) (f : Fact S N H) :
    Map g (h.assume f) where
  scope := m.scope
  facts := fun a mem => (m.facts a mem).weaken (fun _ member => .tail _ member)

end World
end Lucifer.HigherOrder.Nominal.Equational
