import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {m : Mode}

/-- Computational output with erased preservation evidence. The two Boolean
    indices refer to the input, even when substitution repairs a failed check. -/
structure TransportResult (mode : Mode) {P G} (h : History S N P G)
    (g : Context S N P G) (c : Formula S N P G) (accepted cuts : Bool) where
  tree : Tree mode h g c
  acceptance : accepted = true -> tree.check = true
  cutEq : tree.hasCut = cuts

def TransportResult.weakenAcceptance {P G h g c a b cuts}
    (p : TransportResult (S := S) (N := N) m (P := P) (G := G) h g c a cuts)
    (implication : b = true -> a = true) : TransportResult m h g c b cuts :=
  .mk p.tree (fun ok => p.acceptance (implication ok)) p.cutEq

/-- Reindex transport evidence by propositional equalities between its public
    context, formula and Boolean indices. These equalities are normally
    consequences of unfolding `mapContext`, `WorldMap.apply` and the two tree
    inspections. Keeping them as explicit arguments avoids manufacturing a
    cast between different instances of `TransportResult` itself. -/
def TransportResult.reindex {P G h g g' c c' a a' b b'}
    (p : TransportResult (S := S) (N := N) m (P := P) (G := G) h g c a b)
    (hg : g = g') (hc : c = c') (ha : a = a') (hb : b = b') :
    TransportResult m h g' c' a' b' := by
  cases hg
  cases hc
  cases ha
  cases hb
  exact p

def TransportResult.id {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {A : Formula S N P G}
     :
    TransportResult m g [A] A true false :=
  .mk (Tree.id)
    (fun _ => rfl)
    rfl

def TransportResult.exchange {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {C : Formula S N P G} {okLeft cutLeft : Bool}
    (side : Permutation Gamma Delta) (p : TransportResult m g Gamma C okLeft cutLeft) :
    TransportResult m g Delta C okLeft cutLeft :=
  .mk (Tree.exchange side p.tree)
    p.acceptance
    p.cutEq

def TransportResult.oneR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G}
     :
    TransportResult m (G := G) g ([] : Context S N P G) (Formula.fixed .one) true false :=
  .mk (Tree.oneR)
    (fun _ => rfl)
    rfl

def TransportResult.oneL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g Gamma C okLeft cutLeft) :
    TransportResult m g ((Formula.fixed .one) :: Gamma) C okLeft cutLeft :=
  .mk (Tree.oneL p.tree)
    p.acceptance
    p.cutEq

def TransportResult.tensorR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {A B : Formula S N P G} {okLeft okRight cutLeft cutRight : Bool}
    (p : TransportResult m g Gamma A okLeft cutLeft) (q : TransportResult m g Delta B okRight cutRight) :
    TransportResult m g (Gamma ++ Delta) (Formula.tensor A B) (okLeft && okRight) (cutLeft || cutRight) :=
  .mk (Tree.tensorR p.tree q.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change p.tree.check && q.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro (p.acceptance ok.1) (q.acceptance ok.2))
    (by
      change (p.tree.hasCut || q.tree.hasCut) = (cutLeft || cutRight)
      rw [p.cutEq, q.cutEq])

def TransportResult.tensorL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g (A :: B :: Gamma) C okLeft cutLeft) :
    TransportResult m g (Formula.tensor A B :: Gamma) C okLeft cutLeft :=
  .mk (Tree.tensorL p.tree)
    p.acceptance
    p.cutEq

def TransportResult.lolliR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g (A :: Gamma) B okLeft cutLeft) :
    TransportResult m g Gamma (Formula.lolli A B) okLeft cutLeft :=
  .mk (Tree.lolliR p.tree)
    p.acceptance
    p.cutEq

def TransportResult.lolliL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma Delta : Context S N P G} {A B C : Formula S N P G} {okLeft okRight cutLeft cutRight : Bool}
    (p : TransportResult m g Gamma A okLeft cutLeft) (q : TransportResult m g (B :: Delta) C okRight cutRight) :
    TransportResult m g (Formula.lolli A B :: Gamma ++ Delta) C (okLeft && okRight) (cutLeft || cutRight) :=
  .mk (Tree.lolliL p.tree q.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change p.tree.check && q.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro (p.acceptance ok.1) (q.acceptance ok.2))
    (by
      change (p.tree.hasCut || q.tree.hasCut) = (cutLeft || cutRight)
      rw [p.cutEq, q.cutEq])

def TransportResult.withR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} {okLeft okRight cutLeft cutRight : Bool}
    (p : TransportResult m g Gamma A okLeft cutLeft) (q : TransportResult m g Gamma B okRight cutRight) :
    TransportResult m g Gamma (Formula.conj A B) (okLeft && okRight) (cutLeft || cutRight) :=
  .mk (Tree.withR p.tree q.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change p.tree.check && q.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro (p.acceptance ok.1) (q.acceptance ok.2))
    (by
      change (p.tree.hasCut || q.tree.hasCut) = (cutLeft || cutRight)
      rw [p.cutEq, q.cutEq])

def TransportResult.withL1 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g (A :: Gamma) C okLeft cutLeft) :
    TransportResult m g (Formula.conj A B :: Gamma) C okLeft cutLeft :=
  .mk (Tree.withL1 p.tree)
    p.acceptance
    p.cutEq

def TransportResult.withL2 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g (B :: Gamma) C okLeft cutLeft) :
    TransportResult m g (Formula.conj A B :: Gamma) C okLeft cutLeft :=
  .mk (Tree.withL2 p.tree)
    p.acceptance
    p.cutEq

def TransportResult.plusR1 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g Gamma A okLeft cutLeft) :
    TransportResult m g Gamma (Formula.plus A B) okLeft cutLeft :=
  .mk (Tree.plusR1 p.tree)
    p.acceptance
    p.cutEq

def TransportResult.plusR2 {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g Gamma B okLeft cutLeft) :
    TransportResult m g Gamma (Formula.plus A B) okLeft cutLeft :=
  .mk (Tree.plusR2 p.tree)
    p.acceptance
    p.cutEq

def TransportResult.plusL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A B C : Formula S N P G} {okLeft okRight cutLeft cutRight : Bool}
    (p : TransportResult m g (A :: Gamma) C okLeft cutLeft) (q : TransportResult m g (B :: Gamma) C okRight cutRight) :
    TransportResult m g (Formula.plus A B :: Gamma) C (okLeft && okRight) (cutLeft || cutRight) :=
  .mk (Tree.plusL p.tree q.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change p.tree.check && q.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro (p.acceptance ok.1) (q.acceptance ok.2))
    (by
      change (p.tree.hasCut || q.tree.hasCut) = (cutLeft || cutRight)
      rw [p.cutEq, q.cutEq])

def TransportResult.topR {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G}
     :
    TransportResult m g Gamma (Formula.fixed .top) true false :=
  .mk (Tree.topR)
    (fun _ => rfl)
    rfl

def TransportResult.zeroL {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {C : Formula S N P G}
     :
    TransportResult m g ((Formula.fixed .zero) :: Gamma) C true false :=
  .mk (Tree.zeroL)
    (fun _ => rfl)
    rfl

def TransportResult.promote {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g Gamma A okLeft cutLeft) :
    TransportResult m g Gamma (Formula.bang A) (reusable Gamma && okLeft) cutLeft :=
  .mk (Tree.promote p.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change reusable Gamma && p.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro ok.1 (p.acceptance ok.2))
    p.cutEq

def TransportResult.derelict {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g (A :: Gamma) C okLeft cutLeft) :
    TransportResult m g (Formula.bang A :: Gamma) C okLeft cutLeft :=
  .mk (Tree.derelict p.tree)
    p.acceptance
    p.cutEq

def TransportResult.weaken {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g Gamma C okLeft cutLeft) :
    TransportResult m g (Formula.bang A :: Gamma) C okLeft cutLeft :=
  .mk (Tree.weaken p.tree)
    p.acceptance
    p.cutEq

def TransportResult.contract {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {g : History S N P G} {Gamma : Context S N P G} {A C : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m g (Formula.bang A :: Formula.bang A :: Gamma) C okLeft cutLeft) :
    TransportResult m g (Formula.bang A :: Gamma) C okLeft cutLeft :=
  .mk (Tree.contract p.tree)
    p.acceptance
    p.cutEq

def TransportResult.allR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {okLeft cutLeft : Bool}
    (p : TransportResult m (.ordinary s h) (weakenTerm s g) a okLeft cutLeft) :
    TransportResult m h g (.all s a) okLeft cutLeft :=
  .mk (Tree.allR p.tree)
    p.acceptance
    p.cutEq

def TransportResult.allL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G}
      (t : Term S G s) {okLeft cutLeft : Bool}
    (p : TransportResult m h (a.instantiateTerm t :: g) c okLeft cutLeft) :
    TransportResult m h (.all s a :: g) c okLeft cutLeft :=
  .mk (Tree.allL t p.tree)
    p.acceptance
    p.cutEq

def TransportResult.exR {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)}
      (t : Term S G s) {okLeft cutLeft : Bool}
    (p : TransportResult m h g (a.instantiateTerm t) okLeft cutLeft) :
    TransportResult m h g (.ex s a) okLeft cutLeft :=
  .mk (Tree.exR t p.tree)
    p.acceptance
    p.cutEq

def TransportResult.exL {P G s} {h : History S N P G} {g : Context S N P G} {a : Formula S N P (s :: G)} {c : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m (.ordinary s h) (a :: weakenTerm s g) (c.substitute (weakeningSubstitution s)) okLeft cutLeft) :
    TransportResult m h (.ex s a :: g) c okLeft cutLeft :=
  .mk (Tree.exL p.tree)
    p.acceptance
    p.cutEq

def TransportResult.allPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {okLeft cutLeft : Bool}
    (p : TransportResult m (.predicate K h) (weakenPredicate K g) a okLeft cutLeft) :
    TransportResult m h g (.allPred K a) okLeft cutLeft :=
  .mk (Tree.allPredR p.tree)
    p.acceptance
    p.cutEq

def TransportResult.allPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G}
      (value : Formula S N P (K ++ G)) {okLeft cutLeft : Bool}
    (p : TransportResult m h (a.instantiatePredicate value :: g) c okLeft cutLeft) :
    TransportResult m h (.allPred K a :: g) c okLeft cutLeft :=
  .mk (Tree.allPredL value p.tree)
    p.acceptance
    p.cutEq

def TransportResult.exPredR {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G}
      (value : Formula S N P (K ++ G)) {okLeft cutLeft : Bool}
    (p : TransportResult m h g (a.instantiatePredicate value) okLeft cutLeft) :
    TransportResult m h g (.exPred K a) okLeft cutLeft :=
  .mk (Tree.exPredR value p.tree)
    p.acceptance
    p.cutEq

def TransportResult.exPredL {P G K} {h : History S N P G} {g : Context S N P G} {a : Formula S N (K :: P) G} {c : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)) okLeft cutLeft) :
    TransportResult m h (.exPred K a :: g) c okLeft cutLeft :=
  .mk (Tree.exPredL p.tree)
    p.acceptance
    p.cutEq

def TransportResult.blockR {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {b : Formula S N P (s :: G)} {okLeft cutLeft : Bool}
    (p : TransportResult m (.fresh s allowed h) (bodies ++ weakenTerm s g) b okLeft cutLeft) :
    TransportResult m h (bodies.map (.nabla s allowed) ++ g) (.nabla s allowed b) okLeft cutLeft :=
  .mk (Tree.blockR p.tree)
    p.acceptance
    p.cutEq

def TransportResult.blockL {P G s} {allowed : List.Mem s N} {h : History S N P G}
      {bodies : Context S N P (s :: G)} {g : Context S N P G} {c : Formula S N P G} {okLeft cutLeft : Bool}
    (p : TransportResult m (.fresh s allowed h) (bodies ++ weakenTerm s g) (c.substitute (weakeningSubstitution s)) okLeft cutLeft) :
    TransportResult m h (bodies.map (.nabla s allowed) ++ g) c okLeft cutLeft :=
  .mk (Tree.blockL p.tree)
    p.acceptance
    p.cutEq

def TransportResult.cut {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G} {okLeft okRight cutLeft cutRight : Bool}
    (p : TransportResult m h g a okLeft cutLeft) (q : TransportResult m h (a :: d) c okRight cutRight) :
    TransportResult m h (g ++ d) c ((fullMode m && okLeft) && okRight) true :=
  .mk (Tree.cut p.tree q.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change (fullMode m && p.tree.check) && q.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro (.intro ok.1.1 (p.acceptance ok.1.2)) (q.acceptance ok.2))
    rfl

def TransportResult.factR {P G} {h : History S N P G} {g : Context S N P G} {f : Equational.Fact S N G} {okLeft cutLeft : Bool}
    (side : FactTree h.terms [] f) (p : TransportResult m h g (.fixed .one) okLeft cutLeft) :
    TransportResult m h g (.fact f) (side.check && okLeft) cutLeft :=
  .mk (Tree.factR side p.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change side.check && p.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro ok.1 (p.acceptance ok.2))
    p.cutEq

def TransportResult.factL {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} (f : Equational.Fact S N G) {okLeft cutLeft : Bool}
    (p : TransportResult m h g c okLeft cutLeft) :
    TransportResult m h (.fact f :: g) c okLeft cutLeft :=
  .mk (Tree.factL f p.tree)
    p.acceptance
    p.cutEq

def TransportResult.contractFact {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} (f : Equational.Fact S N G) {okLeft cutLeft : Bool}
    (p : TransportResult m h (.fact f :: .fact f :: g) c okLeft cutLeft) :
    TransportResult m h (.fact f :: g) c okLeft cutLeft :=
  .mk (Tree.contractFact f p.tree)
    p.acceptance
    p.cutEq

def TransportResult.facts {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G}
    (side : FactTree h.terms fs f) :
    TransportResult m h (fs.map Formula.fact) (.fact f) side.check false :=
  .mk (Tree.facts side)
    (fun ok => ok)
    rfl

def TransportResult.absurdFacts {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {c : Formula S N P G}
    (side : ConflictTree h.terms fs) :
    TransportResult m h (fs.map Formula.fact ++ g) c side.check false :=
  .mk (Tree.absurdFacts side)
    (fun ok => ok)
    rfl

def TransportResult.rewrite {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
      {g : Context S N P G} {a b : Formula S N P G} {okLeft cutLeft : Bool}
    (side : InstanceTree h fs a b) (p : TransportResult m h g a okLeft cutLeft) :
    TransportResult m h (fs.map Formula.fact ++ g) b (side.check && okLeft) cutLeft :=
  .mk (Tree.rewrite side p.tree)
    (by
      intro ok
      simp only [Bool.and_eq_true] at ok
      change side.check && p.tree.check = true
      simp only [Bool.and_eq_true]
      exact .intro ok.1 (p.acceptance ok.2))
    p.cutEq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
