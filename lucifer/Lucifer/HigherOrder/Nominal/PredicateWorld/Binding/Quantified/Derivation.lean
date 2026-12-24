import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Context
import Lucifer.Derivation
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.InstanceEquality
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.HistoryFacts

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Development judgment for the propositional and term/predicate-quantified
    binding core. Fixed leaves are opaque except the three units and pure tests. This is not
    yet an embedding of the positive inductive judgment. Generic resource
    blocks use one shared fresh declaration. Pure facts have explicit finite
    equational entailment and contradiction rules; pure tests are reusable.
    Equality rewriting uses explicit term-instance certificates. Captured
    induction remains absent.
    Both modes have identical logical rules; only full mode admits cut. -/
inductive Derives (m : Mode) : {P : List (List (Ty S.arity))} -> {G : List (Ty S.arity)} ->
    History S N P G -> Context S N P G -> Formula S N P G -> Prop where
  | id {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {A : Formula S N P G} : Derives m g [A] A
  | exchange {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {C : Formula S N P G} :
      Gamma.Perm Delta -> Derives m g Gamma C -> Derives m g Delta C
  | oneR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} : Derives m (G := G) g ([] : Context S N P G) (Formula.fixed .one)
  | oneL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G} :
      Derives m g Gamma C -> Derives m g ((Formula.fixed .one) :: Gamma) C
  | tensorR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {A B : Formula S N P G} :
      Derives m g Gamma A -> Derives m g Delta B -> Derives m g (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Derives m g (A :: B :: Gamma) C -> Derives m g (Formula.tensor A B :: Gamma) C
  | lolliR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Derives m g (A :: Gamma) B -> Derives m g Gamma (Formula.lolli A B)
  | lolliL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {A B C : Formula S N P G} :
      Derives m g Gamma A -> Derives m g (B :: Delta) C ->
      Derives m g (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Derives m g Gamma A -> Derives m g Gamma B -> Derives m g Gamma (Formula.conj A B)
  | withL1 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Derives m g (A :: Gamma) C -> Derives m g (Formula.conj A B :: Gamma) C
  | withL2 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Derives m g (B :: Gamma) C -> Derives m g (Formula.conj A B :: Gamma) C
  | plusR1 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Derives m g Gamma A -> Derives m g Gamma (Formula.plus A B)
  | plusR2 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Derives m g Gamma B -> Derives m g Gamma (Formula.plus A B)
  | plusL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Derives m g (A :: Gamma) C -> Derives m g (B :: Gamma) C ->
      Derives m g (Formula.plus A B :: Gamma) C
  | topR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} : Derives m g Gamma (Formula.fixed .top)
  | zeroL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G} :
      Derives m g ((Formula.fixed .zero) :: Gamma) C
  | promote {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A : Formula S N P G} :
      Reusable Gamma -> Derives m g Gamma A -> Derives m g Gamma (Formula.bang A)
  | derelict {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} :
      Derives m g (A :: Gamma) C -> Derives m g (Formula.bang A :: Gamma) C
  | weaken {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} :
      Derives m g Gamma C -> Derives m g (Formula.bang A :: Gamma) C
  | contract {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} :
      Derives m g (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Derives m g (Formula.bang A :: Gamma) C

  | allR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} :
      Derives m (.ordinary s h) (weakenTerm s g) a -> Derives m h g (.all s a)
  | allL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G}
      (t : Term S G s) : Derives m h (a.instantiateTerm t :: g) c -> Derives m h (.all s a :: g) c
  | exR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      (t : Term S G s) : Derives m h g (a.instantiateTerm t) -> Derives m h g (.ex s a)
  | exL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G} :
      Derives m (.ordinary s h) (a :: weakenTerm s g) (c.substitute (weakeningSubstitution s)) ->
      Derives m h (.ex s a :: g) c
  -- Predicate eigenvariables are declared after the entire earlier history.
  -- Instantiations carry formal arguments followed by the capture context.
  | allPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} :
      Derives m (.predicate K h) (weakenPredicate K g) a -> Derives m h g (.allPred K a)
  | allPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G}
      (value : Formula S N P (K ++ G)) :
      Derives m h (a.instantiatePredicate value :: g) c -> Derives m h (.allPred K a :: g) c
  | exPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      (value : Formula S N P (K ++ G)) :
      Derives m h g (a.instantiatePredicate value) -> Derives m h g (.exPred K a)
  | exPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G} :
      Derives m (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)) ->
      Derives m h (.exPred K a :: g) c
  -- All selected generic resources share this one fresh declaration.
  | blockR {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {b : Formula S N P (s :: G)} :
      Derives m (.fresh s allowed h) (bodies ++ weakenTerm s g) b ->
      Derives m h (bodies.map (.nabla s allowed) ++ g) (.nabla s allowed b)
  | blockL {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {c : Formula S N P G} :
      Derives m (.fresh s allowed h) (bodies ++ weakenTerm s g) (c.substitute (weakeningSubstitution s)) ->
      Derives m h (bodies.map (.nabla s allowed) ++ g) c
  | cut {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G} :
      m = .full -> Derives m h g a -> Derives m h (a :: d) c -> Derives m h (g ++ d) c
  | factR {P G} {h : History S N P G} {g : Context S N P G} {f : Equational.Fact S N G} :
      HistoryProves h f -> Derives m h g (.fixed .one) -> Derives m h g (.fact f)
  | factL {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} (f : Equational.Fact S N G) :
      Derives m h g c -> Derives m h (.fact f :: g) c
  | contractFact {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} (f : Equational.Fact S N G) :
      Derives m h (.fact f :: .fact f :: g) c -> Derives m h (.fact f :: g) c
  -- Only pure tests occur in this context. Their equational entailment does
  -- not authorize copying or dropping unrelated linear resources.
  | facts {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G} :
      Equational.Entails h.terms fs f -> Derives m h (fs.map Formula.fact) (.fact f)
  | absurdFacts {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {c : Formula S N P G} :
      Equational.Inconsistent h.terms fs -> Derives m h (fs.map Formula.fact ++ g) c
  -- The fact prefix is pure. Every linear occurrence in g is retained.
  | rewrite {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {a b : Formula S N P G} :
      InstanceEquality h fs a b -> Derives m h g a -> Derives m h (fs.map Formula.fact ++ g) b

abbrev CutFree {P G} := Derives (S := S) (N := N) .free (P := P) (G := G)
abbrev Provable {P G} := Derives (S := S) (N := N) .full (P := P) (G := G)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
