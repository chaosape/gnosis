import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericExamples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactExamples
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
open Lucifer.Nominal (Bag)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem equality {s} (t : Term S G s) : CutFree h [] (.fact (.equal t t)) :=
  .factR (.refl t) .oneR

theorem conversion {s} {t u : Term S G s} (p : Convert t u) : CutFree h [] (.fact (.equal t u)) :=
  .factR (.convert p) .oneR

theorem freshEarlier {s t} (allowed : List.Mem s N) (value : Term S G t) :
    CutFree (.fresh s allowed h) [] (.fact (.fresh allowed (.var .here) (weaken s value))) :=
  .factR (.history (.newest allowed h.terms value)) .oneR

theorem allThenNabla (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree h [] (.all s (.nabla s allowed (.fact (.fresh allowed (.var .here) (.var (.there .here)))))) :=
  .allR (Derives.nablaR (freshEarlier allowed (.var .here)))

theorem nablaThenAllFails (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable h [] (.nabla s allowed (.all s (.fact (.fresh allowed (.var (.there .here)) (.var .here)))))) := by
  intro p
  let M := scopedBagModel S N
  let .intro rho (.intro env legal) := historyInhabited h
  have value := soundness p M rho env legal Bag.empty rfl
  change Lucifer.Nominal.Cofinite (fun a => forall x : (M.types.interp s).Carrier,
    interp M rho (.fact (.fresh allowed (.var (.there .here)) (.var .here)))
      (x,(M.domain s allowed).atom a,env) Bag.empty) at value
  let .intro E he := value
  let .intro a outside := Lucifer.Nominal.existsFresh E
  have self := ((factMeaning M rho _ _ Bag.empty).mp (he a outside ((M.domain s allowed).atom a))).2
  change Exists (fun b => (M.domain s allowed).atom a = (M.domain s allowed).atom b /\
    Lucifer.Nominal.Sets.Fresh (M.types.interp s) b ((M.domain s allowed).atom a)) at self
  let .intro b (.intro eq fresh) := self
  rw [eq] at fresh
  exact ((M.domain s allowed).atomFresh b b).mp fresh rfl

theorem noSelfFreshness {s} (allowed : List.Mem s N) (t : Term S G s) :
    Not (Provable h [] (.fact (.fresh allowed t t))) := by
  intro p
  let M := scopedBagModel S N
  let .intro rho (.intro env legal) := historyInhabited h
  have self := ((factMeaning M rho env _ Bag.empty).mp (soundness p M rho env legal Bag.empty rfl)).2
  let .intro a (.intro eq fresh) := self
  rw [eq] at fresh
  exact ((M.domain s allowed).atomFresh a a).mp fresh rfl

/-- A later ordinary witness may be the earlier generic name. -/
theorem laterAlias (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree h [] (.nabla s allowed (.ex s (.fact (.equal (.var .here) (.var (.there .here)))))) :=
  Derives.nablaR (.exR (.var .here) (equality (.var .here)))

theorem factCut (f : Equational.Fact S N G) (pf : HistoryProves h f)
    {g d : Context S N P G} {c : Formula S N P G}
    (p : CutFree h g (.fixed .one)) (q : CutFree h d c) : CutFree h (g ++ d) c :=
  cutElimination (.cut rfl (.factR pf (p.ofCutFree .full)) (.factL f (q.ofCutFree .full)))

theorem quantifiedFactInstance {s} (t : Term S G s) :
    CutFree h [.allPred [] (Binding.Examples.nullary .here)] (.fact (.equal t t)) := by
  have p := Examples.universalElimination h (Binding.Examples.nullary .here) (.fact (.equal t t))
  rwa [Examples.nullaryInstantiation] at p

/-- Equality is a pure test; it cannot duplicate the accompanying linear
    predicate resource. -/
theorem noDuplicationFromEquality (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := by
  intro p
  have dropped := Derives.cut rfl ((equality (.var .here)).ofCutFree .full) p
  let M := scopedBagModel S N
  apply Binding.Examples.duplicatedNullaryFails (S := S) (N := N) 0
  intro r member
  apply soundness dropped M (cons (ownedPredicate S N 0) (emptyValuation _))
    (nameValue 0 s,PUnit.unit) True.intro r
  change interpContext (scopedBagModel S N) _ [_] _ r
  rw [interpContextSingleton]
  exact member

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactExamples
