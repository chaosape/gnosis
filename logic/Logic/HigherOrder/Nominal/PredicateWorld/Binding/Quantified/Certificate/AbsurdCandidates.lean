import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Producer
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IndexCast

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

private def Tree.context {P G} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P G} (_ : Tree .full h g a) : Context S N P G := g

private def Tree.history {P G} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P G} (_ : Tree .full h g a) : History S N P G := h

private theorem castTree_hasCut {P G} {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} (p : Tree .full h g c) (eq : g = d) :
    (Eq.ndrec (motive := fun ctx => Tree .full h ctx c) p eq).hasCut = p.hasCut := by
  cases eq
  rfl

private theorem castTreeTerminates_iff {P G} {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} (p : Tree .full h g c) (eq : g = d) :
    Terminates (Eq.ndrec (motive := fun ctx => Tree .full h ctx c) p eq) <->
      Terminates p := by
  cases eq
  rfl

private theorem treeCastHEq {P G} {h : History S N P G} {g d : Context S N P G}
    {a : Formula S N P G} (p : Tree .full h g a) (eq : g = d) :
    HEq (Eq.ndrec (motive := fun ctx => Tree .full h ctx a) p eq) p := by
  cases eq
  rfl

private theorem absurdProducerCutTerminates {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {g d : Context S N P G}
    {a c : Formula S N P G} (evidence : ConflictTree h.terms fs)
    (q : Tree .full h (a :: d) c) :
    Terminates ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := g) (c := a)
      evidence).producerCut q).tree := by
  rw [Tree.producerCut.eq_def]
  dsimp only
  apply terminatesOfCutFree
  rw [ReductionResult.castContextTree]
  rw [castTree_hasCut]
  rfl

private theorem absurdPureCutTerminates {P G} {h : History S N P G}
    {fs pre : List (Equational.Fact S N G)} {g d : Context S N P G}
    {rest : List (Equational.Fact S N G)}
    {a c : Formula S N P G} {f : Equational.Fact S N G}
    (evidence : ConflictTree h.terms fs)
    (consumer : PureConsumer h pre d c) (focus : Focus f pre rest)
    (isFact : a = Formula.fact f) :
    Terminates ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := g)
      (c := a) evidence).pureCut consumer focus isFact).tree := by
  cases isFact
  rw [Tree.pureCut.eq_def]
  dsimp only
  exact absurdProducerCutTerminates evidence _

private theorem absurdPureContractCutTerminates {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {g d : Context S N P G}
    {a c : Formula S N P G} {f : Equational.Fact S N G}
    (evidence : ConflictTree h.terms fs)
    (consumer : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (isFact : a = Formula.fact f) :
    Terminates ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := g)
      (c := a) evidence).pureContractCut consumer isFact).tree := by
  cases isFact
  rw [Tree.pureContractCut.eq_def]
  dsimp only
  exact absurdProducerCutTerminates evidence _

private theorem TransportResult.reindexTreeHEq {mode Q H} {k : History S N Q H}
    {g d : Context S N Q H}
    {c : Formula S N Q H} {a b : Bool}
    (p : TransportResult mode k g c a b) (hg : g = d) :
    HEq (p.reindex hg rfl rfl rfl).tree p.tree := by
  cases hg
  rfl

private theorem TransportResult.reindexHEq {mode Q H} {k : History S N Q H}
    {g d : Context S N Q H} {c c' : Formula S N Q H}
    {a b a' b' : Bool}
    (p : TransportResult mode k g c a b) (hg : g = d) (hc : c = c')
    (ha : a = a') (hb : b = b') :
    HEq (p.reindex hg hc ha hb).tree p.tree := by
  cases hg
  cases hc
  cases ha
  cases hb
  rfl

private theorem absurdTransportHEq {P Q G H} {h : History S N P G}
    {k : History S N Q H} {fs : List (Equational.Fact S N G)}
    {extra : Context S N P G} (m : WorldMap h k) (c : Formula S N P G)
    (evidence : ConflictTree h.terms fs) :
    HEq ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra) (c := c)
      evidence).transport m).tree
      (Tree.absurdFacts (m := .full) (h := k)
        (fs := fs.map (Equational.Fact.substitute m.terms))
        (g := mapContext m extra) (c := m.apply c) (evidence.world m).val) := by
  unfold Tree.transport
  dsimp only
  let p := (TransportResult.absurdFacts (m := .full) (h := k)
    (g := mapContext m extra) (c := m.apply c) (evidence.world m).val).weakenAcceptance
      (evidence.world m).property
  change HEq (p.reindex _ rfl rfl rfl).tree
    (Tree.absurdFacts (m := .full) (h := k)
      (fs := fs.map (Equational.Fact.substitute m.terms))
      (g := mapContext m extra) (c := m.apply c) (evidence.world m).val)
  exact p.reindexTreeHEq _

private theorem treeRetypeHEq {mode P G} {h : History S N P G}
    {g : Context S N P G} {a b : Formula S N P G}
    (p : Tree mode h g a) (eq : a = b) : HEq (p.retype rfl eq) p := by
  cases eq
  rfl

private theorem absurdMappedContext {P Q G H} {h : History S N P G}
    {k : History S N Q H} {fs : List (Equational.Fact S N G)}
    {extra : Context S N P G} (m : WorldMap h k) :
    (fs.map (Equational.Fact.substitute m.terms)).map Formula.fact ++
        mapContext m extra = mapContext m (fs.map Formula.fact ++ extra) := by
  simp only [mapContext, List.map_append]
  exact (congrArg (fun l => l ++ List.map m.apply extra)
    (worldMapFactContext m fs)).symm

private theorem absurdOrdinaryContext {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G} (s : Ty S.arity) :
    (fs.map (Equational.Fact.substitute (WorldMap.dropOrdinary h s).terms)).map Formula.fact ++
        mapContext (.dropOrdinary h s) extra =
      weakenTerm s (fs.map Formula.fact ++ extra) := by
  calc
    _ = mapContext (.dropOrdinary h s) (fs.map Formula.fact ++ extra) :=
      absurdMappedContext (.dropOrdinary h s)
    _ = weakenTerm s (fs.map Formula.fact ++ extra) := by
      unfold mapContext weakenTerm
      apply List.map_congr_left
      intro a member
      change (WorldMap.dropOrdinary h s).apply a = a.substitute _
      unfold WorldMap.apply WorldMap.terms WorldMap.predicates
      exact Formula.replaceIdentity _

private theorem absurdPredicateContext {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G} (K : List (Ty S.arity)) :
    (fs.map (Equational.Fact.substitute (WorldMap.dropPredicate h K).terms)).map Formula.fact ++
        mapContext (.dropPredicate h K) extra =
      weakenPredicate K (fs.map Formula.fact ++ extra) := by
  calc
    _ = mapContext (.dropPredicate h K) (fs.map Formula.fact ++ extra) :=
      absurdMappedContext (.dropPredicate h K)
    _ = weakenPredicate K (fs.map Formula.fact ++ extra) := by
      unfold mapContext weakenPredicate
      apply List.map_congr_left
      intro a member
      change (WorldMap.dropPredicate h K).apply a = a.rename _
      exact dropPredicateApply h K a

private theorem absurdFreshContext {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G}
    (s : Ty S.arity) (allowed : List.Mem s N) :
    (fs.map (Equational.Fact.substitute (WorldMap.dropFresh h s allowed).terms)).map Formula.fact ++
        mapContext (.dropFresh h s allowed) extra =
      weakenTerm s (fs.map Formula.fact ++ extra) := by
  calc
    _ = mapContext (.dropFresh h s allowed) (fs.map Formula.fact ++ extra) :=
      absurdMappedContext (.dropFresh h s allowed)
    _ = weakenTerm s (fs.map Formula.fact ++ extra) := by
      unfold mapContext weakenTerm
      apply List.map_congr_left
      intro a member
      change (WorldMap.dropFresh h s allowed).apply a = a.substitute _
      unfold WorldMap.apply WorldMap.terms WorldMap.predicates
      exact Formula.replaceIdentity _

private theorem absurdTransport_target_cast_heq {P Q G H} {h : History S N P G}
    {k : History S N Q H} {fs : List (Equational.Fact S N G)}
    {extra : Context S N P G}
    (m : WorldMap h k) (c : Formula S N P G) (target : Formula S N Q H)
    (formulaEq : m.apply c = target) (evidence : ConflictTree h.terms fs)
    {expected : Context S N Q H}
    (contextEq : (fs.map (Equational.Fact.substitute m.terms)).map Formula.fact ++
      mapContext m extra = expected) :
    HEq ((Tree.absurdFacts (m := .full) (h := h)
      (fs := fs) (g := extra) (c := c) evidence).transport m).tree
      (Eq.ndrec (motive := fun ctx => Tree .full _ ctx target)
        (Tree.absurdFacts (m := .full) (h := k)
          (fs := fs.map (Equational.Fact.substitute m.terms))
          (g := mapContext m extra) (c := target) (evidence.world m).val) contextEq) := by
  cases formulaEq
  let raw := Tree.absurdFacts (m := .full) (h := k)
    (fs := fs.map (Equational.Fact.substitute m.terms))
    (g := mapContext m extra) (c := m.apply c) (evidence.world m).val
  exact (absurdTransportHEq m c evidence).trans (treeCastHEq raw contextEq).symm

private theorem absurdEnterOrdinary_eq {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G}
    (evidence : ConflictTree h.terms fs)
    (s : Ty S.arity) (a : Formula S N P G) :
    ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra) (c := a)
      evidence).enterOrdinary s).tree =
      Eq.ndrec (motive := fun ctx => Tree .full (.ordinary s h) ctx
        (a.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
        (Tree.absurdFacts (m := .full) (h := .ordinary s h)
          (fs := fs.map (Equational.Fact.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
          (g := mapContext (.dropOrdinary h s) extra) (c := a.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s))
          (evidence.world (.dropOrdinary h s)).val)
        (absurdOrdinaryContext (h := h) (fs := fs) (extra := extra) s) := by
  let m := WorldMap.dropOrdinary h s
  unfold Tree.enterOrdinary
  dsimp only
  apply eq_of_heq
  refine (TransportResult.reindexHEq _ _ _ rfl rfl).trans ?_
  exact absurdTransport_target_cast_heq m a
    (a.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))
    (by simp only [m, WorldMap.apply, WorldMap.terms, WorldMap.predicates,
      Formula.replaceIdentity])
    evidence
    (absurdOrdinaryContext (h := h) (fs := fs) (extra := extra) s)

private theorem absurdEnterPredicate_eq {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G}
    (evidence : ConflictTree h.terms fs)
    (K : List (Ty S.arity)) (a : Formula S N P G) :
    ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra) (c := a)
      evidence).enterPredicate K).tree =
      Eq.ndrec (motive := fun ctx => Tree .full (.predicate K h) ctx
        (a.rename (fun i => .there (b := K) i)))
        (Tree.absurdFacts (m := .full) (h := .predicate K h)
          (fs := fs.map (Equational.Fact.substitute
            (WorldMap.dropPredicate h K).terms))
          (g := mapContext (.dropPredicate h K) extra)
          (c := a.rename (fun i => .there (b := K) i))
          (evidence.world (.dropPredicate h K)).val)
        (absurdPredicateContext (h := h) (fs := fs) (extra := extra) K) := by
  let m := WorldMap.dropPredicate h K
  unfold Tree.enterPredicate
  dsimp only
  apply eq_of_heq
  refine (TransportResult.reindexHEq _ _ _ rfl rfl).trans ?_
  exact absurdTransport_target_cast_heq m a
    (a.rename (fun i => .there (b := K) i))
    (dropPredicateApply h K a)
    evidence
    (absurdPredicateContext (h := h) (fs := fs) (extra := extra) K)

private theorem absurdEnterFresh_eq {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G}
    (evidence : ConflictTree h.terms fs)
    (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P G) :
    ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra) (c := a)
      evidence).enterFresh s allowed).tree =
      Eq.ndrec (motive := fun ctx => Tree .full (.fresh s allowed h) ctx
        (a.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
        (Tree.absurdFacts (m := .full) (h := .fresh s allowed h)
          (fs := fs.map (Equational.Fact.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
          (g := mapContext (.dropFresh h s allowed) extra) (c := a.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s))
          (evidence.world (.dropFresh h s allowed)).val)
        (absurdFreshContext (h := h) (fs := fs) (extra := extra) s allowed) := by
  let m := WorldMap.dropFresh h s allowed
  unfold Tree.enterFresh
  dsimp only
  apply eq_of_heq
  refine (TransportResult.reindexHEq _ _ _ rfl rfl).trans ?_
  exact absurdTransport_target_cast_heq m a
    (a.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))
    (by simp only [m, WorldMap.apply, WorldMap.terms, WorldMap.predicates,
      Formula.replaceIdentity])
    evidence
    (absurdFreshContext (h := h) (fs := fs) (extra := extra) s allowed)

private theorem absurdGenericRightCutTerminates {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {fs : List (Equational.Fact S N G)}
    {g d : Context S N P G} {rest : Context S N P (s :: G)}
    {a c : Formula S N P (s :: G)}
    {bodies : Context S N P (s :: G)}
    (evidence : ConflictTree h.terms fs) (q : Tree .full (.fresh s allowed h)
      (bodies ++ weakenTerm s d) c) (focus : Focus a bodies rest) :
    Terminates ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := g)
      (c := Formula.nabla s allowed a) evidence).genericRightCut q focus).tree := by
  rw [Tree.genericRightCut.eq_def]
  dsimp only
  exact absurdProducerCutTerminates evidence _

private theorem absurdGenericLeftCutTerminates {P G s} {allowed : List.Mem s N}
    {h : History S N P G} {fs : List (Equational.Fact S N G)}
    {g d : Context S N P G} {rest : Context S N P (s :: G)}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    {bodies : Context S N P (s :: G)}
    (evidence : ConflictTree h.terms fs) (q : Tree .full (.fresh s allowed h)
      (bodies ++ weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (focus : Focus a bodies rest) :
    Terminates ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := g)
      (c := Formula.nabla s allowed a) evidence).genericLeftCut q focus).tree := by
  rw [Tree.genericLeftCut.eq_def]
  dsimp only
  exact absurdProducerCutTerminates evidence _

private theorem consumerCut_castContext_iff {P G} {h : History S N P G}
    {gp gq ds rest : Context S N P G} {a c : Formula S N P G}
    (p : Tree .full h gp a) (eq : gp = gq)
    (q : Tree .full h ds c) (f : Focus a ds rest) :
    Terminates ((Eq.ndrec (motive := fun ctx => Tree .full h ctx a) p eq).consumerCut q f).tree <->
      Terminates (p.consumerCut q f).tree := by
  cases eq
  exact Iff.rfl

private theorem reductionResultCastTreeTerminates_iff {P G} {h : History S N P G}
    {g d : Context S N P G} {c : Formula S N P G} {ok : Bool}
    (r : ReductionResult h g c ok) (eq : g = d) :
    Terminates (r.castContext eq).tree <-> Terminates r.tree := by
  cases eq
  exact Iff.rfl

private theorem absurdRouteLolliTerminates {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} (evidence : ConflictTree h.terms fs)
    {extra : Context S N P G}
    {xs ys rest : Context S N P G} {a A B C : Formula S N P G}
    (q : Tree .full h xs A) (r : Tree .full h (B :: ys) C)
    (f : Focus a (xs ++ ys) rest)
    (qFree : q.hasCut = false) (rFree : r.hasCut = false)
    (left : forall {rem} (focus : Focus a xs rem),
      Terminates (((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra)
        (c := a) evidence).consumerCut q focus).tree))
    (right : forall {rem} (focus : Focus a ys rem),
      Terminates (((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra)
        (c := a) evidence).consumerCut r (Focus.tail focus)).tree)) :
    Terminates (((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra)
      (c := a) evidence).consumerCut (Tree.lolliL q r) (Focus.tail f)).tree) := by
  let p := Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra) (c := a) evidence
  change Terminates ((p.routeLolli q r (fun i => p.consumerCut q i)
    (fun i => p.consumerCut r (Focus.tail i)) (f.split xs ys)).tree)
  dsimp only [Tree.routeLolli]
  cases hpart : f.split xs ys with
  | left fq =>
      dsimp only
      dsimp only [ReductionResult.exchange]
      rw [ReductionResult.castContextTree]
      have tested : Terminates (Tree.lolliL ((p.consumerCut q fq).tree) r) :=
        (BinarySweep.lolliL (h := h)).terminates _ _
          (left fq) (terminatesOfCutFree r rFree)
      have casted : Terminates (Eq.ndrec (motive := fun ctx => Tree .full h ctx C)
        (Tree.lolliL ((p.consumerCut q fq).tree) r)
        (List.append_assoc (A.lolli B :: (fs.map Formula.fact ++ extra)) _ ys)) := by
        rw [castTreeTerminates_iff]
        exact tested
      change Terminates (Tree.exchange
        (Permutation.pullFront (A.lolli B) (fs.map Formula.fact ++ extra) _).reverse
        (Eq.ndrec (motive := fun ctx => Tree .full h ctx C)
          (Tree.lolliL ((p.consumerCut q fq).tree) r)
          (List.append_assoc (A.lolli B :: (fs.map Formula.fact ++ extra)) _ ys)))
      exact (UnarySweep.exchange
        (Permutation.pullFront (A.lolli B) (fs.map Formula.fact ++ extra) _).reverse).terminates _ casted
  | right fr =>
      dsimp only
      dsimp only [ReductionResult.exchange]
      apply (UnarySweep.exchange
        (Permutation.swapPrefix (A.lolli B :: q.context) (fs.map Formula.fact ++ extra) _)).terminates
      apply (BinarySweep.lolliL (h := h)).terminates
      exact terminatesOfCutFree q qFree
      apply (UnarySweep.exchange
          (Permutation.pullFront B (fs.map Formula.fact ++ extra) _)).terminates
      exact right fr

private theorem absurdConsumerTerminates {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
    {extra : Context S N P G}
    (evidence : ConflictTree h.terms fs) {a out : Formula S N P G} {ds rest : Context S N P G}
    (q : Tree .full h ds out) (f : Focus a ds rest) (free : q.hasCut = false) :
    Terminates ((Tree.absurdFacts (m := .full) (h := h) (fs := fs) (g := extra) (c := a)
      evidence).consumerCut q f).tree := by
  revert extra evidence free f
  induction q with
  | id =>
      intro extra evidence f free
      cases f with
      | head =>
          rw [Tree.consumerIdentity]
          apply terminatesOfCutFree
          rw [castTree_hasCut]
          rfl
      | tail i => cases i
  | exchange perm q ih =>
      intro extra evidence f free
      let pulled := perm.pullback f
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.exchange (pulled.exchange.appendLeft _)
        ((p.consumerCut q pulled.selected).tree))
      exact (UnarySweep.exchange
        (pulled.exchange.appendLeft _)).terminates _
        (ih (extra := extra) evidence pulled.selected freeQ)
  | oneR =>
      intro extra evidence f free
      cases f
  | oneL q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.oneL q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.oneL q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ _ _).reverse
            (Tree.oneL ((p.consumerCut q f).tree)))
          apply (UnarySweep.exchange (Permutation.pullFront _ _ _).reverse).terminates
          exact UnarySweep.oneL.terminates _ (ih (extra := extra) evidence f freeQ)
  | tensorR q r ih jh =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have both := Bool.or_eq_false_iff.mp free
      cases hpart : f.split q.context r.context with
      | left fq =>
          dsimp only [Tree.consumerCut]
          dsimp only [Tree.context]
          dsimp only [Tree.context] at hpart
          rw [hpart]
          dsimp only [Tree.routeTensor]
          rw [ReductionResult.castContextTree]
          rw [castTreeTerminates_iff]
          exact (BinarySweep.tensorR (h := q.history)).terminates _ _
            (ih (extra := extra) evidence fq both.1) (terminatesOfCutFree r both.2)
      | right fr =>
          dsimp only [Tree.consumerCut]
          dsimp only [Tree.context]
          dsimp only [Tree.context] at hpart
          rw [hpart]
          dsimp only [Tree.routeTensor]
          apply (UnarySweep.exchange
            (Permutation.swapPrefix q.context p.context _)).terminates
          exact (BinarySweep.tensorR (h := q.history)).terminates _ _
            (terminatesOfCutFree q both.1) (jh (extra := extra) evidence fr both.2)
  | tensorL q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.tensorL q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.tensorL q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.tensorL (Tree.exchange (Permutation.swapPrefix p.context [_, _] _)
              ((p.consumerCut q (Focus.tail (Focus.tail f))).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply UnarySweep.tensorL.terminates
          apply (UnarySweep.exchange (Permutation.swapPrefix p.context [_, _] _)).terminates
          exact ih (extra := extra) evidence (Focus.tail (Focus.tail f)) freeQ
  | lolliR q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.lolliR (Tree.exchange (Permutation.pullFront _ p.context _)
        ((p.consumerCut q (Focus.tail f)).tree)))
      apply UnarySweep.lolliR.terminates
      apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
      exact ih (extra := extra) evidence (Focus.tail f) freeQ
  | lolliL q r ih jh =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have both := Bool.or_eq_false_iff.mp free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.lolliL q r)).tree)
          exact absurdProducerCutTerminates evidence (Tree.lolliL q r)
      | tail f =>
          exact absurdRouteLolliTerminates evidence q r f both.1 both.2
            (fun focus => ih (extra := extra) evidence focus both.1)
            (fun focus => jh (extra := extra) evidence (Focus.tail focus) both.2)
  | withR q r ih jh =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have both := Bool.or_eq_false_iff.mp free
      change Terminates (Tree.withR
        ((p.consumerCut q f).tree) ((p.consumerCut r f).tree))
      exact (BinarySweep.withR (h := q.history)).terminates _ _
        (ih (extra := extra) evidence f both.1) (jh (extra := extra) evidence f both.2)
  | withL1 q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.withL1 q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.withL1 q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.withL1 (Tree.exchange (Permutation.pullFront _ p.context _)
              ((p.consumerCut q (Focus.tail f)).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply UnarySweep.withL1.terminates
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact ih (extra := extra) evidence (Focus.tail f) freeQ
  | withL2 q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.withL2 q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.withL2 q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.withL2 (Tree.exchange (Permutation.pullFront _ p.context _)
              ((p.consumerCut q (Focus.tail f)).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply UnarySweep.withL2.terminates
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact ih (extra := extra) evidence (Focus.tail f) freeQ
  | plusR1 q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.plusR1 ((p.consumerCut q f).tree))
      exact UnarySweep.plusR1.terminates _ (ih (extra := extra) evidence f freeQ)
  | plusR2 q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.plusR2 ((p.consumerCut q f).tree))
      exact UnarySweep.plusR2.terminates _ (ih (extra := extra) evidence f freeQ)
  | plusL q r ih jh =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have both := Bool.or_eq_false_iff.mp free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.plusL q r)).tree)
          exact absurdProducerCutTerminates evidence (Tree.plusL q r)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.plusL
              (Tree.exchange (Permutation.pullFront _ p.context _)
                ((p.consumerCut q (Focus.tail f)).tree))
              (Tree.exchange (Permutation.pullFront _ p.context _)
                ((p.consumerCut r (Focus.tail f)).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply (BinarySweep.plusL (h := q.history)).terminates
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact ih (extra := extra) evidence (Focus.tail f) both.1
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact jh (extra := extra) evidence (Focus.tail f) both.2
  | topR =>
      intro extra evidence f free
      change Terminates Tree.topR
      exact terminatesOfCutFree _ rfl
  | zeroL =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      cases f with
      | head =>
          change Terminates ((p.producerCut Tree.zeroL).tree)
          exact absurdProducerCutTerminates evidence Tree.zeroL
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse Tree.zeroL)
          exact (UnarySweep.exchange
            (Permutation.pullFront _ p.context _).reverse).terminates _
            (terminatesOfCutFree Tree.zeroL rfl)
  | promote q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      change Terminates ((p.consumerCut (Tree.promote q) f).tree)
      have direct : ((p.consumerCut (Tree.promote q) f).tree) =
          (p.producerCut (Tree.exchange f.front (Tree.promote q))).tree := rfl
      rw [direct]
      exact absurdProducerCutTerminates evidence
        (Tree.exchange f.front (Tree.promote q))
  | derelict q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.derelict q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.derelict q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.derelict (Tree.exchange (Permutation.pullFront _ p.context _)
              ((p.consumerCut q (Focus.tail f)).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply UnarySweep.derelict.terminates
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact ih (extra := extra) evidence (Focus.tail f) freeQ
  | weaken q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.weaken q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.weaken q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.weaken ((p.consumerCut q f).tree)))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          exact UnarySweep.weaken.terminates _
            (ih (extra := extra) evidence f freeQ)
  | contract q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.contract q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.contract q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.contract (Tree.exchange (Permutation.swapPrefix p.context [_, _] _)
              ((p.consumerCut q (Focus.tail (Focus.tail f))).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply UnarySweep.contract.terminates
          apply (UnarySweep.exchange (Permutation.swapPrefix p.context [_, _] _)).terminates
          exact ih (extra := extra) evidence (Focus.tail (Focus.tail f)) freeQ
  | allR q ih =>
      intro extra evidence f free
      rename_i s h0 g body
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      dsimp only [Tree.consumerCut]
      apply UnarySweep.allR.terminates
      apply (reductionResultCastTreeTerminates_iff _ _).mpr
      let fmap : Focus (Formula.substitute
          (Logic.HigherOrder.Quantified.weakeningSubstitution s) a)
          (weakenTerm s g) (List.map (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s)) rest) :=
        f.map (Formula.substitute
          (Logic.HigherOrder.Quantified.weakeningSubstitution s))
      change Terminates (((p.enterOrdinary s).tree.consumerCut q
        fmap).tree)
      let m := WorldMap.dropOrdinary h0 s
      let liftedEvidence := (evidence.world m).val
      let target := a.substitute
        (Logic.HigherOrder.Quantified.weakeningSubstitution s)
      let raw := Tree.absurdFacts (m := .full) (h := .ordinary s h0)
        (fs := fs.map (Equational.Fact.substitute m.terms))
        (g := mapContext m extra) (c := target) liftedEvidence
      have hcast : Tree.context raw = weakenTerm s (fs.map Formula.fact ++ extra) :=
        absurdOrdinaryContext (h := h0) (fs := fs) (extra := extra) s
      let castRaw := Eq.ndrec (motive := fun ctx => Tree .full (.ordinary s h0) ctx target)
        raw hcast
      have enteredEq : ((Tree.absurdFacts (m := .full) (h := h0) (fs := fs)
          (g := extra) (c := a) evidence).enterOrdinary s).tree = castRaw :=
        absurdEnterOrdinary_eq evidence s a
      rw [enteredEq]
      apply (consumerCut_castContext_iff raw hcast q fmap).mpr
      exact ih (extra := mapContext m extra) liftedEvidence fmap freeQ
  | allL value q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.allL value q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.allL value q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.allL value (Tree.exchange (Permutation.pullFront _ p.context _)
              ((p.consumerCut q (Focus.tail f)).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply (UnarySweep.allL value).terminates
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact ih (extra := extra) evidence (Focus.tail f) freeQ
  | exR value q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.exR value ((p.consumerCut q f).tree))
      exact (UnarySweep.exR value).terminates _
        (ih (extra := extra) evidence f freeQ)
  | exL q ih =>
      intro extra evidence f free
      rename_i P0 G0 ty hist ctx body result
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.exL q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.exL q)
      | tail f =>
          apply (UnarySweep.exchange _).terminates
          apply UnarySweep.exL.terminates
          apply (reductionResultCastTreeTerminates_iff _ _).mpr
          apply (UnarySweep.exchange _).terminates
          let fmap : Focus (a.substitute
              (Logic.HigherOrder.Quantified.weakeningSubstitution ty))
              (weakenTerm ty ctx) (List.map (Formula.substitute
                (Logic.HigherOrder.Quantified.weakeningSubstitution ty)) _) :=
            f.map (Formula.substitute
              (Logic.HigherOrder.Quantified.weakeningSubstitution ty))
          change Terminates (((p.enterOrdinary ty).tree.consumerCut q
            (Focus.tail fmap)).tree)
          let m := WorldMap.dropOrdinary hist ty
          let liftedEvidence := (evidence.world m).val
          let target := a.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution ty)
          let raw := Tree.absurdFacts (m := .full) (h := .ordinary ty hist)
            (fs := fs.map (Equational.Fact.substitute m.terms))
            (g := mapContext m extra) (c := target) liftedEvidence
          have hcast : Tree.context raw = weakenTerm ty (fs.map Formula.fact ++ extra) :=
            absurdOrdinaryContext (h := hist) (fs := fs) (extra := extra) ty
          let castRaw := Eq.ndrec
            (motive := fun ctx => Tree .full (.ordinary ty hist) ctx target) raw hcast
          have enteredEq : ((Tree.absurdFacts (m := .full) (h := hist) (fs := fs)
              (g := extra) (c := a) evidence).enterOrdinary ty).tree = castRaw :=
            absurdEnterOrdinary_eq evidence ty a
          rw [enteredEq]
          apply (consumerCut_castContext_iff raw hcast q (Focus.tail fmap)).mpr
          exact ih (extra := mapContext m extra) liftedEvidence
            (Focus.tail fmap) freeQ
  | allPredR q ih =>
      intro extra evidence f free
      rename_i K h0 g body
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      dsimp only [Tree.consumerCut]
      apply UnarySweep.allPredR.terminates
      apply (reductionResultCastTreeTerminates_iff _ _).mpr
      let fmap : Focus (a.rename (fun i => .there (b := K) i))
          (weakenPredicate K g) (List.map (Formula.rename
            (fun i => .there (b := K) i)) rest) :=
        f.map (Formula.rename (fun i => .there (b := K) i))
      change Terminates (((p.enterPredicate K).tree.consumerCut q fmap).tree)
      let m := WorldMap.dropPredicate h0 K
      let liftedEvidence := (evidence.world m).val
      let target := a.rename (fun i => .there (b := K) i)
      let raw := Tree.absurdFacts (m := .full) (h := .predicate K h0)
        (fs := fs.map (Equational.Fact.substitute m.terms))
        (g := mapContext m extra) (c := target) liftedEvidence
      have hcast : Tree.context raw = weakenPredicate K (fs.map Formula.fact ++ extra) :=
        absurdPredicateContext (h := h0) (fs := fs) (extra := extra) K
      let castRaw := Eq.ndrec (motive := fun ctx => Tree .full (.predicate K h0) ctx target)
        raw hcast
      have enteredEq : ((Tree.absurdFacts (m := .full) (h := h0) (fs := fs)
          (g := extra) (c := a) evidence).enterPredicate K).tree = castRaw :=
        absurdEnterPredicate_eq evidence K a
      rw [enteredEq]
      apply (consumerCut_castContext_iff raw hcast q fmap).mpr
      exact ih (extra := mapContext m extra) liftedEvidence fmap freeQ
  | allPredL value q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.allPredL value q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.allPredL value q)
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.allPredL value (Tree.exchange (Permutation.pullFront _ p.context _)
              ((p.consumerCut q (Focus.tail f)).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply (UnarySweep.allPredL value).terminates
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _)).terminates
          exact ih (extra := extra) evidence (Focus.tail f) freeQ
  | exPredR value q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.exPredR value ((p.consumerCut q f).tree))
      exact (UnarySweep.exPredR value).terminates _
        (ih (extra := extra) evidence f freeQ)
  | exPredL q ih =>
      intro extra evidence f free
      rename_i K h0 g body result
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      cases f with
      | head =>
          change Terminates ((p.producerCut (Tree.exPredL q)).tree)
          exact absurdProducerCutTerminates evidence (Tree.exPredL q)
      | tail f =>
          apply (UnarySweep.exchange _).terminates
          apply UnarySweep.exPredL.terminates
          apply (reductionResultCastTreeTerminates_iff _ _).mpr
          apply (UnarySweep.exchange _).terminates
          let fmap : Focus (a.rename (fun i => .there (b := K) i))
              (weakenPredicate K g) (List.map (Formula.rename
                (fun i => .there (b := K) i)) _) :=
            f.map (Formula.rename (fun i => .there (b := K) i))
          change Terminates (((p.enterPredicate K).tree.consumerCut q
            (Focus.tail fmap)).tree)
          let m := WorldMap.dropPredicate h0 K
          let liftedEvidence := (evidence.world m).val
          let target := a.rename (fun i => .there (b := K) i)
          let raw := Tree.absurdFacts (m := .full) (h := .predicate K h0)
            (fs := fs.map (Equational.Fact.substitute m.terms))
            (g := mapContext m extra) (c := target) liftedEvidence
          have hcast : Tree.context raw = weakenPredicate K (fs.map Formula.fact ++ extra) :=
            absurdPredicateContext (h := h0) (fs := fs) (extra := extra) K
          let castRaw := Eq.ndrec
            (motive := fun ctx => Tree .full (.predicate K h0) ctx target) raw hcast
          have enteredEq : ((Tree.absurdFacts (m := .full) (h := h0) (fs := fs)
              (g := extra) (c := a) evidence).enterPredicate K).tree = castRaw :=
            absurdEnterPredicate_eq evidence K a
          rw [enteredEq]
          apply (consumerCut_castContext_iff raw hcast q (Focus.tail fmap)).mpr
          exact ih (extra := mapContext m extra) liftedEvidence
            (Focus.tail fmap) freeQ
  | blockR q ih =>
      intro extra evidence f free
      rename_i s allowed h0 bodies g body
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      let part := f.split (bodies.map (Formula.nabla s allowed)) g
      change Terminates ((p.routeBlockR (bodies := bodies) (side := g) q
        (fun i => (p.enterFresh s allowed).tree.consumerCut q
          ((i.map (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies)) part).tree)
      cases part with
      | left selected =>
          dsimp only [Tree.routeBlockR]
          cases selected.unmap (Formula.nabla s allowed) bodies with
          | found original eq =>
              dsimp only [Tree.routeBlockR]
              cases eq
              exact absurdGenericRightCutTerminates evidence q original
      | right side =>
          dsimp only [Tree.routeBlockR]
          apply (UnarySweep.exchange _).terminates
          apply (UnarySweep.blockR allowed).terminates
          apply (reductionResultCastTreeTerminates_iff _ _).mpr
          apply (UnarySweep.exchange _).terminates
          let fmap : Focus (a.substitute
                (Logic.HigherOrder.Quantified.weakeningSubstitution s))
              (bodies ++ weakenTerm s g)
              (bodies ++ List.map (Formula.substitute
                (Logic.HigherOrder.Quantified.weakeningSubstitution s)) _) :=
            (side.map (Formula.substitute
              (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies
          change Terminates (((p.enterFresh s allowed).tree.consumerCut q fmap).tree)
          let m := WorldMap.dropFresh h0 s allowed
          let liftedEvidence := (evidence.world m).val
          let target := a.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s)
          let raw := Tree.absurdFacts (m := .full) (h := .fresh s allowed h0)
            (fs := fs.map (Equational.Fact.substitute m.terms))
            (g := mapContext m extra) (c := target) liftedEvidence
          have hcast : Tree.context raw = weakenTerm s (fs.map Formula.fact ++ extra) :=
            absurdFreshContext (h := h0) (fs := fs) (extra := extra) s allowed
          let castRaw := Eq.ndrec
            (motive := fun ctx => Tree .full (.fresh s allowed h0) ctx target) raw hcast
          have enteredEq : ((Tree.absurdFacts (m := .full) (h := h0) (fs := fs)
              (g := extra) (c := a) evidence).enterFresh s allowed).tree = castRaw :=
            absurdEnterFresh_eq evidence s allowed a
          rw [enteredEq]
          apply (consumerCut_castContext_iff raw hcast q fmap).mpr
          exact ih (extra := mapContext m extra) liftedEvidence fmap freeQ
  | blockL q ih =>
      intro extra evidence f free
      rename_i s allowed h0 bodies g result
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      let part := f.split (bodies.map (Formula.nabla s allowed)) g
      change Terminates ((p.routeBlockL (bodies := bodies) (side := g) q
        (fun i => (p.enterFresh s allowed).tree.consumerCut q
          ((i.map (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies)) part).tree)
      cases part with
      | left selected =>
          dsimp only [Tree.routeBlockL]
          cases selected.unmap (Formula.nabla s allowed) bodies with
          | found original eq =>
              dsimp only [Tree.routeBlockL]
              cases eq
              exact absurdGenericLeftCutTerminates evidence q original
      | right side =>
          dsimp only [Tree.routeBlockL]
          apply (UnarySweep.exchange _).terminates
          apply (UnarySweep.blockL allowed).terminates
          apply (reductionResultCastTreeTerminates_iff _ _).mpr
          apply (UnarySweep.exchange _).terminates
          let fmap : Focus (a.substitute
                (Logic.HigherOrder.Quantified.weakeningSubstitution s))
              (bodies ++ weakenTerm s g)
              (bodies ++ List.map (Formula.substitute
                (Logic.HigherOrder.Quantified.weakeningSubstitution s)) _) :=
            (side.map (Formula.substitute
              (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies
          change Terminates (((p.enterFresh s allowed).tree.consumerCut q fmap).tree)
          let m := WorldMap.dropFresh h0 s allowed
          let liftedEvidence := (evidence.world m).val
          let target := a.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s)
          let raw := Tree.absurdFacts (m := .full) (h := .fresh s allowed h0)
            (fs := fs.map (Equational.Fact.substitute m.terms))
            (g := mapContext m extra) (c := target) liftedEvidence
          have hcast : Tree.context raw = weakenTerm s (fs.map Formula.fact ++ extra) :=
            absurdFreshContext (h := h0) (fs := fs) (extra := extra) s allowed
          let castRaw := Eq.ndrec
            (motive := fun ctx => Tree .full (.fresh s allowed h0) ctx target) raw hcast
          have enteredEq : ((Tree.absurdFacts (m := .full) (h := h0) (fs := fs)
              (g := extra) (c := a) evidence).enterFresh s allowed).tree = castRaw :=
            absurdEnterFresh_eq evidence s allowed a
          rw [enteredEq]
          apply (consumerCut_castContext_iff raw hcast q fmap).mpr
          exact ih (extra := mapContext m extra) liftedEvidence fmap freeQ
  | cut q r ih jh =>
      intro extra evidence f free
      simp only [Tree.hasCut] at free
      exact Bool.noConfusion free
  | factR fact q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates (Tree.factR fact ((p.consumerCut q f).tree))
      exact (UnarySweep.factR fact).terminates _
        (ih (extra := extra) evidence f freeQ)
  | factL value q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.pureStructuralCut (Tree.factL value q) rfl).tree)
          rw [Tree.pureStructuralCut.eq_def]
          exact absurdPureCutTerminates evidence (pre := [value]) (.drop q)
            Focus.head rfl
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.factL value ((p.consumerCut q f).tree)))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          exact (UnarySweep.factL value).terminates _
            (ih (extra := extra) evidence f freeQ)
  | contractFact value q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change Terminates ((p.pureStructuralCut (Tree.contractFact value q) rfl).tree)
          rw [Tree.pureStructuralCut.eq_def]
          exact absurdPureContractCutTerminates evidence q rfl
      | tail f =>
          change Terminates (Tree.exchange (Permutation.pullFront _ p.context _).reverse
            (Tree.contractFact value (Tree.exchange (Permutation.swapPrefix p.context [_, _] _)
              ((p.consumerCut q (Focus.tail (Focus.tail f))).tree))))
          apply (UnarySweep.exchange (Permutation.pullFront _ p.context _).reverse).terminates
          apply (UnarySweep.contractFact value).terminates
          apply (UnarySweep.exchange (Permutation.swapPrefix p.context [_, _] _)).terminates
          exact ih (extra := extra) evidence (Focus.tail (Focus.tail f)) freeQ
  | facts evidenceQ =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      change Terminates ((p.routeFacts evidenceQ
        (f.unmap Formula.fact _)).tree)
      cases f.unmap Formula.fact _ with
      | found original eq =>
          dsimp only [Tree.routeFacts]
          rw [ReductionResult.castContextTree]
          exact (castTreeTerminates_iff _ _).mpr
            (absurdPureCutTerminates evidence (.facts evidenceQ) original eq.symm)
  | absurdFacts evidenceQ =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      change Terminates ((p.routeAbsurd evidenceQ
        (f.split (List.map Formula.fact _) _)).tree)
      cases f.split (List.map Formula.fact _) _ with
      | left selected =>
          dsimp only [Tree.routeAbsurd]
          cases selected.unmap Formula.fact _ with
          | found original eq =>
              exact absurdPureCutTerminates evidence (.absurd evidenceQ) original eq.symm
      | right ignored =>
          dsimp only [Tree.routeAbsurd]
          apply (UnarySweep.exchange
            (Permutation.swapPrefix (List.map Formula.fact _) p.context _)).terminates
          exact terminatesOfCutFree (Tree.absurdFacts evidenceQ) rfl
  | rewrite evidenceQ q ih =>
      intro extra evidence f free
      let p := Tree.absurdFacts (m := .full) (g := extra) (c := a) evidence
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change Terminates ((p.routeRewrite evidenceQ q
        (fun i => p.consumerCut q i)
        (f.split (List.map Formula.fact _) _)).tree)
      cases f.split (List.map Formula.fact _) _ with
      | left selected =>
          dsimp only [Tree.routeRewrite]
          cases selected.unmap Formula.fact _ with
          | found original eq =>
              exact absurdPureCutTerminates evidence (.rewrite evidenceQ q)
                original eq.symm
      | right side =>
          dsimp only [Tree.routeRewrite]
          apply (UnarySweep.exchange
            (Permutation.swapPrefix (List.map Formula.fact _) p.context _)).terminates
          exact (UnarySweep.rewrite evidenceQ).terminates _
            (ih (extra := extra) evidence side freeQ)

private theorem absurdCutSweep {P G} {h : History S N P G}
    {fs : List (Equational.Fact S N G)} {extra : Context S N P G}
    {c : Formula S N P G} {d out} (evidence : ConflictTree h.terms fs)
    (q : Tree .full h (c :: d) out)
    (free : q.hasCut = false) :
    (Tree.cut (Tree.absurdFacts (m := .full) (h := h) (fs := fs)
      (g := extra) (c := c) evidence) q).sweep.val =
      ((Tree.absurdFacts (m := .full) (h := h) (fs := fs)
        (g := extra) (c := c) evidence).consumerCut q .head).tree := by
  rw [Tree.sweep]
  have hp : (Tree.absurdFacts (m := .full) (h := h) (fs := fs)
      (g := extra) (c := c) evidence).hasCut = false := rfl
  simp only [hp, free, Bool.false_eq_true, dite_false]

namespace Candidates
variable {P G} {h : History S N P G}

/-- Every accepting explicit contradiction certificate belongs to every
    saturated candidate. The proof reduces any terminating consumer and discharges
    its selected occurrence through the checked consumer traversal. -/
theorem absurdFactsMember {g c} {fs : List (Equational.Fact S N G)} (x : Saturated h c)
    (evidence : ConflictTree h.terms fs) (accepted : evidence.check = true) :
    x.predicate (Tree.absurdFacts (m := .full) (g := g) (c := c) evidence) := by
  apply x.closed
  refine .intro accepted ?_
  intro d out q test
  let producer := Tree.absurdFacts (m := .full) (h := h) (fs := fs)
    (g := g) (c := c) evidence
  let .intro fuel done := test.1.2
  let q0 := (q.reduce fuel).val
  have q0Accepted : q0.check = true := Tree.reduceAccepted q fuel test.1.1
  have q0Free : q0.hasCut = false := done
  have consumerFinite : Terminates (producer.consumerCut q0 .head).tree :=
    absurdConsumerTerminates (extra := g) evidence q0 .head q0Free
  have reduced : Terminates (Tree.cut producer q0) := by
    have step : Next ((producer.consumerCut q0 .head).tree)
        (Tree.cut producer q0) := .intro rfl (absurdCutSweep evidence q0 q0Free).symm
    exact (nextTerminates_iff step).mp consumerFinite
  have producerFinite : Terminates producer := terminatesOfCutFree producer rfl
  exact (cutReduceRightTerminates_iff producer q fuel producerFinite).mp reduced

end Candidates

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
