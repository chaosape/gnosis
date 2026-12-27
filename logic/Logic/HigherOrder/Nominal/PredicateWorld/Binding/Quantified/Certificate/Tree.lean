import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Facts
import Logic.Derivation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Typed certificate data for every rule of the quantified core. Indices
    enforce the claimed sequent and shared history. No constructor carries
    a Derives, Entails, Apart or InstanceEquality proof. Promotion and cut
    mode are checked at runtime; conversion leaves are unchecked claims until
    the beta/eta decision procedure accepts them. -/
inductive Tree (m : Mode) : {P : List (List (Ty S.arity))} -> {G : List (Ty S.arity)} ->
    History S N P G -> Context S N P G -> Formula S N P G -> Type where
  | id {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {A : Formula S N P G} : Tree m g [A] A
  | exchange {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {C : Formula S N P G} :
      Permutation Gamma Delta -> Tree m g Gamma C -> Tree m g Delta C
  | oneR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} : Tree m (G := G) g ([] : Context S N P G) (Formula.fixed .one)
  | oneL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G} :
      Tree m g Gamma C -> Tree m g ((Formula.fixed .one) :: Gamma) C
  | tensorR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {A B : Formula S N P G} :
      Tree m g Gamma A -> Tree m g Delta B -> Tree m g (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Tree m g (A :: B :: Gamma) C -> Tree m g (Formula.tensor A B :: Gamma) C
  | lolliR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Tree m g (A :: Gamma) B -> Tree m g Gamma (Formula.lolli A B)
  | lolliL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {A B C : Formula S N P G} :
      Tree m g Gamma A -> Tree m g (B :: Delta) C ->
      Tree m g (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Tree m g Gamma A -> Tree m g Gamma B -> Tree m g Gamma (Formula.conj A B)
  | withL1 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Tree m g (A :: Gamma) C -> Tree m g (Formula.conj A B :: Gamma) C
  | withL2 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Tree m g (B :: Gamma) C -> Tree m g (Formula.conj A B :: Gamma) C
  | plusR1 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Tree m g Gamma A -> Tree m g Gamma (Formula.plus A B)
  | plusR2 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} :
      Tree m g Gamma B -> Tree m g Gamma (Formula.plus A B)
  | plusL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} :
      Tree m g (A :: Gamma) C -> Tree m g (B :: Gamma) C ->
      Tree m g (Formula.plus A B :: Gamma) C
  | topR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} : Tree m g Gamma (Formula.fixed .top)
  | zeroL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G} :
      Tree m g ((Formula.fixed .zero) :: Gamma) C
  | promote {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A : Formula S N P G} :
      Tree m g Gamma A -> Tree m g Gamma (Formula.bang A)
  | derelict {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} :
      Tree m g (A :: Gamma) C -> Tree m g (Formula.bang A :: Gamma) C
  | weaken {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} :
      Tree m g Gamma C -> Tree m g (Formula.bang A :: Gamma) C
  | contract {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} :
      Tree m g (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Tree m g (Formula.bang A :: Gamma) C

  | allR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} :
      Tree m (.ordinary s h) (weakenTerm s g) a -> Tree m h g (.all s a)
  | allL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G}
      (t : Term S G s) : Tree m h (a.instantiateTerm t :: g) c -> Tree m h (.all s a :: g) c
  | exR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      (t : Term S G s) : Tree m h g (a.instantiateTerm t) -> Tree m h g (.ex s a)
  | exL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G} :
      Tree m (.ordinary s h) (a :: weakenTerm s g) (c.substitute (weakeningSubstitution s)) ->
      Tree m h (.ex s a :: g) c
  -- Predicate eigenvariables are declared after the entire earlier history.
  -- Instantiations carry formal arguments followed by the capture context.
  | allPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} :
      Tree m (.predicate K h) (weakenPredicate K g) a -> Tree m h g (.allPred K a)
  | allPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G}
      (value : Formula S N P (K ++ G)) :
      Tree m h (a.instantiatePredicate value :: g) c -> Tree m h (.allPred K a :: g) c
  | exPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      (value : Formula S N P (K ++ G)) :
      Tree m h g (a.instantiatePredicate value) -> Tree m h g (.exPred K a)
  | exPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G} :
      Tree m (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)) ->
      Tree m h (.exPred K a :: g) c
  -- All selected generic resources share this one fresh declaration.
  | blockR {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {b : Formula S N P (s :: G)} :
      Tree m (.fresh s allowed h) (bodies ++ weakenTerm s g) b ->
      Tree m h (bodies.map (.nabla s allowed) ++ g) (.nabla s allowed b)
  | blockL {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {c : Formula S N P G} :
      Tree m (.fresh s allowed h) (bodies ++ weakenTerm s g) (c.substitute (weakeningSubstitution s)) ->
      Tree m h (bodies.map (.nabla s allowed) ++ g) c
  | cut {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G} :
      Tree m h g a -> Tree m h (a :: d) c -> Tree m h (g ++ d) c
  | factR {P G} {h : History S N P G} {g : Context S N P G} {f : Equational.Fact S N G} :
      FactTree h.terms [] f -> Tree m h g (.fixed .one) -> Tree m h g (.fact f)
  | factL {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} (f : Equational.Fact S N G) :
      Tree m h g c -> Tree m h (.fact f :: g) c
  | contractFact {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} (f : Equational.Fact S N G) :
      Tree m h (.fact f :: .fact f :: g) c -> Tree m h (.fact f :: g) c
  -- Only pure tests occur in this context. Their equational entailment does
  -- not authorize copying or dropping unrelated linear resources.
  | facts {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G} :
      FactTree h.terms fs f -> Tree m h (fs.map Formula.fact) (.fact f)
  | absurdFacts {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {c : Formula S N P G} :
      ConflictTree h.terms fs -> Tree m h (fs.map Formula.fact ++ g) c
  -- The fact prefix is pure. Every linear occurrence in g is retained.
  | rewrite {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {a b : Formula S N P G} :
      InstanceTree h fs a b -> Tree m h g a -> Tree m h (fs.map Formula.fact ++ g) b

def fullMode : Mode -> Bool
  | .full => true
  | .free => false

theorem fullMode_iff (m : Mode) : fullMode m = true <-> m = .full := by
  cases m <;> simp [fullMode]

def Tree.check {m P G h g c} : Tree (S := S) (N := N) m (P := P) (G := G) h g c -> Bool
  | .id | .oneR | .topR | .zeroL => true
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .derelict p | .weaken p | .contract p
  | .allR p | .allL _ p | .exR _ p | .exL p | .allPredR p | .allPredL _ p
  | .exPredR _ p | .exPredL p | .blockR p | .blockL p
  | .factL _ p | .contractFact _ p => p.check
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => p.check && q.check
  | .promote (Gamma := g) p => reusable g && p.check
  | .cut p q => fullMode m && p.check && q.check
  | .factR f p => f.check && p.check
  | .facts f => f.check
  | .absurdFacts f => f.check
  | .rewrite eq p => eq.check && p.check

/-- This inspection is executable even for a rejected certificate. -/
def Tree.hasCut {m P G h g c} : Tree (S := S) (N := N) m (P := P) (G := G) h g c -> Bool
  | .id | .oneR | .topR | .zeroL | .facts _ | .absurdFacts _ => false
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .derelict p | .weaken p | .contract p | .promote p
  | .allR p | .allL _ p | .exR _ p | .exL p | .allPredR p | .allPredL _ p
  | .exPredR _ p | .exPredL p | .blockR p | .blockL p
  | .factL _ p | .contractFact _ p | .factR _ p | .rewrite _ p => p.hasCut
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => p.hasCut || q.hasCut
  | .cut _ _ => true

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
