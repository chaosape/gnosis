import Lucifer.Nominal.Constraints.Theory

namespace Lucifer.Nominal.Equational
open FirstOrder Constraints.Theory
variable {N : List Ty}

structure World (N : List Ty) (G : List Ty) where
  history : Scoped.History N G
  facts : List (Fact N G)

namespace World

def base {G} (hist : Scoped.History N G) : World N G := .mk hist []
def ordinary {G} (s : Ty) (w : World N G) : World N (s :: G) :=
  .mk (.ordinary s w.history) (w.facts.map (Fact.substitute (weakeningSubstitution s)))
def fresh {G} (s : Ty) (allowed : List.Mem s N) (w : World N G) : World N (s :: G) :=
  .mk (.fresh s allowed w.history) (w.facts.map (Fact.substitute (weakeningSubstitution s)))
def assume {G} (w : World N G) (f : Fact N G) : World N G := .mk w.history (f :: w.facts)

abbrev Proves {G} (w : World N G) (f : Fact N G) := Entails w.history w.facts f
abbrev Inconsistent {G} (w : World N G) := Constraints.Theory.Inconsistent w.history w.facts

structure Map {G H} (g : World N G) (h : World N H) where
  scope : Scoped.History.Map g.history h.history
  facts : forall f, List.Mem f g.facts -> h.Proves (f.substitute scope.terms)

def Map.terms {G H} {g : World N G} {h : World N H} (m : Map g h) : Substitution G H := m.scope.terms

theorem Map.transport {G H} {g : World N G} {h : World N H} (m : Map g h) {f : Fact N G}
    (p : g.Proves f) : h.Proves (f.substitute m.terms) := p.transport m.scope m.facts

def Map.id {G} (g : World N G) : Map g g where
  scope := .id g.history
  facts := fun f mem => by
    simpa only [Scoped.History.Map.terms, Fact.substituteIdentity] using Entails.hyp mem

def Map.comp {G H K} {g : World N G} {h : World N H} {k : World N K}
    (m : Map g h) (n : Map h k) : Map g k where
  scope := .comp m.scope n.scope
  facts := fun f mem => by
    have result := n.transport (m.facts f mem)
    simpa only [Map.terms, Scoped.History.Map.terms, Fact.substituteComposition] using result

def Map.dropOrdinary {G} (s : Ty) (g : World N G) : Map g (ordinary s g) where
  scope := .dropOrdinary s g.history
  facts := fun f mem => .hyp (List.mem_map.mpr (.intro f (.intro mem rfl)))

def Map.dropFresh {G} (s : Ty) (allowed : List.Mem s N) (g : World N G) : Map g (fresh s allowed g) where
  scope := .dropFresh s allowed g.history
  facts := fun f mem => .hyp (List.mem_map.mpr (.intro f (.intro mem rfl)))

theorem factLiftWeaken {G H} (sigma : Substitution G H) (s : Ty) (f : Fact N G) :
    (f.substitute (weakeningSubstitution s)).substitute (liftSubstitution s sigma) =
      (f.substitute sigma).substitute (weakeningSubstitution s) := by
  cases f <;> simp only [Fact.substitute, substituteByWeakening, substituteWeaken]

def Map.liftOrdinary {G H} {g : World N G} {h : World N H} (s : Ty) (m : Map g h) :
    Map (ordinary s g) (ordinary s h) where
  scope := .liftOrdinary s m.scope
  facts := fun f mem => by
    let .intro a (.intro member eq) := List.mem_map.mp mem
    subst f
    have result := (dropOrdinary s h).transport (m.facts a member)
    simpa only [Proves, ordinary, fresh, Map.terms, Map.dropOrdinary, Map.dropFresh, Scoped.History.Map.terms, factLiftWeaken] using result

def Map.liftFresh {G H} {g : World N G} {h : World N H} (s : Ty) (allowed : List.Mem s N) (m : Map g h) :
    Map (fresh s allowed g) (fresh s allowed h) where
  scope := .liftFresh s allowed m.scope
  facts := fun f mem => by
    let .intro a (.intro member eq) := List.mem_map.mp mem
    subst f
    have result := (dropFresh s allowed h).transport (m.facts a member)
    simpa only [Proves, ordinary, fresh, Map.terms, Map.dropOrdinary, Map.dropFresh, Scoped.History.Map.terms, factLiftWeaken] using result

def instantiate {G s} (g : World N G) (t : Term G s) : Map (ordinary s g) g where
  scope := Scoped.History.instantiate g.history t
  facts := fun f mem => by
    let .intro a (.intro member eq) := List.mem_map.mp mem
    subst f
    have identity : (a.substitute (weakeningSubstitution s)).substitute
        (Scoped.History.instantiate g.history t).terms = a := by
      rw [Scoped.History.instantiateTerms]
      cases a <;> simp only [Fact.substitute, substituteByWeakening, instantiateWeakenTerm]
    exact identity.symm.subst (Entails.hyp member)

theorem instantiateTerms {G s} (g : World N G) (t : Term G s) :
    (instantiate g t).terms = instantiateSubstitution s t := Scoped.History.instantiateTerms g.history t

def Map.addFact {G} (g : World N G) (f : Fact N G) : Map g (g.assume f) where
  scope := .id g.history
  facts := fun a mem => by
    simp only [Scoped.History.Map.terms, Fact.substituteIdentity]
    exact .hyp (.tail f mem)

def Map.discharge {G} (g : World N G) (f : Fact N G) (p : g.Proves f) : Map (g.assume f) g where
  scope := .id g.history
  facts := fun a mem => by
    simp only [Scoped.History.Map.terms, Fact.substituteIdentity]
    cases mem with
    | head => exact p
    | tail _ mem => exact .hyp mem

def Map.liftAssume {G H} {g : World N G} {h : World N H} (m : Map g h) (f : Fact N G) :
    Map (g.assume f) (h.assume (f.substitute m.terms)) where
  scope := m.scope
  facts := fun a mem => by
    cases mem with
    | head => exact .hyp (.head _)
    | tail _ mem =>
      have result := (addFact h (f.substitute m.terms)).transport (m.facts a mem)
      simpa only [Proves, assume, Map.terms, Map.addFact, Scoped.History.Map.terms, Fact.substituteIdentity] using result

theorem Map.inconsistent {G H} {g : World N G} {h : World N H} (m : Map g h)
    (p : g.Inconsistent) : h.Inconsistent := by
  let .intro s (.intro allowed (.intro t proof)) := p
  exact .intro s (.intro allowed (.intro (FirstOrder.substitute m.terms t) (m.transport proof)))

theorem Map.liftOrdinaryTerms {G H} {g : World N G} {h : World N H} (s : Ty) (m : Map g h) :
    (m.liftOrdinary s).terms = liftSubstitution s m.terms := rfl

theorem Map.liftFreshTerms {G H} {g : World N G} {h : World N H} (s : Ty) (allowed : List.Mem s N) (m : Map g h) :
    (m.liftFresh s allowed).terms = liftSubstitution s m.terms := rfl

theorem Map.liftAssumeTerms {G H} {g : World N G} {h : World N H} (m : Map g h) (f : Fact N G) :
    (m.liftAssume f).terms = m.terms := rfl

def Map.assumeTarget {G H} {g : World N G} {h : World N H} (m : Map g h) (f : Fact N H) :
    Map g (h.assume f) where
  scope := m.scope
  facts := fun a mem => (m.facts a mem).weaken (fun _ member => .tail _ member)

end World
end Lucifer.Nominal.Equational
