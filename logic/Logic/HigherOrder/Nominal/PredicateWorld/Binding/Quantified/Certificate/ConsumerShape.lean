import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumeLeft

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

theorem Tree.shape_castTree {P G} {h : History S N P G} {g d c}
    (p : Tree .full h g c) (eq : g = d) :
    (Eq.ndrec (motive := fun ctx => Tree .full h ctx c) p eq).shape = p.shape := by
  cases eq
  rfl

theorem Tree.routes {P G} {h : History S N P G} {ds c} (q : Tree .full h ds c) : Routes q := by
  induction q with
  | id =>
    intro g a rest p f _ _ _ _
    cases f with
    | head => rw [Tree.consumerIdentity, Tree.shape_castTree]; rfl
    | tail i => cases i
  | oneR => intro g a rest p f; cases f
  | cut => intro _ _ _ _ _ _ _ _ bad; cases bad
  | withR q r ih jh =>
    intro g a rest p f hp hq fp fq
    simp only [Tree.check, Bool.and_eq_true] at hq
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at fq
    exact Skeleton.binary .withR (ih p f hp hq.1 fp fq.1) (jh p f hp hq.2 fp fq.2)
  | factR e q ih =>
    intro g a rest p f hp hq fp fq
    exact congrArg Skeleton.factR (ih p f hp (Bool.and_eq_true_iff.mp hq).2 fp fq)
  | exchange r q ih => exact Routes.exchange r q ih
  | oneL q ih => exact Routes.oneL q ih
  | tensorR q r ih jh => exact Routes.tensorR q r ih jh
  | tensorL q ih => exact Routes.tensorL q ih
  | lolliR q ih => exact Routes.lolliR q ih
  | lolliL q r ih jh => exact Routes.lolliL q r ih jh
  | withL1 q ih => exact Routes.withL1 q ih
  | withL2 q ih => exact Routes.withL2 q ih
  | plusR1 q ih =>
    intro g a rest p f hp hq fp fq
    exact congrArg Skeleton.plusR1 (ih p f hp hq fp fq)
  | plusR2 q ih =>
    intro g a rest p f hp hq fp fq
    exact congrArg Skeleton.plusR2 (ih p f hp hq fp fq)
  | plusL q r ih jh => exact Routes.plusL q r ih jh
  | topR => exact Routes.topR
  | zeroL => exact Routes.zeroL
  | promote q ih => exact Routes.promote q ih
  | derelict q ih => exact Routes.derelict q ih
  | weaken q ih => exact Routes.weaken q ih
  | contract q ih => exact Routes.contract q ih
  | allR q ih => exact Routes.allR q ih
  | allL t q ih => exact Routes.allL t q ih
  | exR t q ih =>
    intro g a rest p f hp hq fp fq
    exact congrArg Skeleton.exR (ih p f hp hq fp fq)
  | exL q ih => exact Routes.exL q ih
  | allPredR q ih => exact Routes.allPredR q ih
  | allPredL t q ih => exact Routes.allPredL t q ih
  | exPredR t q ih =>
    intro g a rest p f hp hq fp fq
    exact congrArg Skeleton.exPredR (ih p f hp hq fp fq)
  | exPredL q ih => exact Routes.exPredL q ih
  | blockR q ih => exact Routes.blockR q ih
  | blockL q ih => exact Routes.blockL q ih
  | factL e q ih => exact Routes.factL e q ih
  | contractFact e q ih => exact Routes.contractFact e q ih
  | facts e => exact Routes.facts e
  | absurdFacts e => exact Routes.absurdFacts e
  | rewrite e q ih => exact Routes.rewrite e q ih

theorem Tree.shape_consumerCut {P G} {h : History S N P G} {g ds rest a c}
    (p : Tree .full h g a) (q : Tree .full h ds c) (f : Focus a ds rest)
    (hp : p.check = true) (hq : q.check = true) (fp : p.hasCut = false) (fq : q.hasCut = false) :
    (p.consumerCut q f).tree.shape = Skeleton.consume p.shape q.shape f.index :=
  q.routes p f hp hq fp fq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
