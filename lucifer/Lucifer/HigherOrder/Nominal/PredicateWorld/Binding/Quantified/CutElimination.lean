import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateGenericJudgment
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateBindingJudgment
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateRewrite

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N : List (Ty S.arity)}

/-- The fundamental lemma quantifies over arbitrary represented, equality-respecting candidate
    assignments whose labels preserve the source history. In particular, the predicate-binder cases are impredicative;
    they do not induct on the size of an instantiated formula. -/
theorem candidateFundamental {mode : Mode} {P G} {h : History S N P G} {g : Context S N P G}
    {c : Formula S N P G} (p : Derives mode h g c) : Candidates.Realizes h g c := by
  induction p with
  | id => exact Candidates.Realizes.identity _
  | exchange perm _ ih => exact ih.exchange perm
  | oneR => exact Candidates.Realizes.oneRight
  | oneL _ ih => exact ih.oneLeft
  | factR fact _ ih => exact ih.factRight fact
  | factL fact _ ih => exact ih.factLeft fact
  | rewrite eq _ ih => exact Candidates.Realizes.rewrite eq ih
  | facts pf => exact Candidates.Realizes.facts pf
  | contractFact fact _ ih => exact ih.contractFact fact
  | absurdFacts pf => exact Candidates.Realizes.absurdFacts pf _ _
  | tensorR _ _ ih jh => exact ih.tensorRight jh
  | tensorL _ ih => exact ih.tensorLeft
  | lolliR _ ih => exact ih.lolliRight
  | lolliL _ _ ih jh => exact ih.lolliLeft jh
  | withR _ _ ih jh => exact ih.withRight jh
  | withL1 _ ih => exact ih.withLeftOne
  | withL2 _ ih => exact ih.withLeftTwo
  | plusR1 _ ih => exact ih.plusRightOne
  | plusR2 _ ih => exact ih.plusRightTwo
  | plusL _ _ ih jh => exact ih.plusLeft jh
  | topR => exact Candidates.Realizes.topRight _
  | zeroL => exact Candidates.Realizes.zeroLeft _ _
  | promote reuse _ ih => exact ih.promote reuse
  | derelict _ ih => exact ih.derelict
  | weaken _ ih => exact ih.weaken
  | contract _ ih => exact ih.contract
  | allR _ ih => exact ih.allRight
  | allL t _ ih => exact ih.allLeft t
  | exR t _ ih => exact ih.exRight t
  | exL _ ih => exact ih.exLeft
  | allPredR _ ih => exact ih.allPredicateRight
  | allPredL value _ ih => exact ih.allPredicateLeft value
  | exPredR value _ ih => exact ih.exPredicateRight value
  | exPredL _ ih => exact ih.exPredicateLeft
  | blockR _ ih => exact ih.blockRight _ _
  | blockL _ ih => exact ih.blockLeft _ _
  | cut _ _ _ ih jh => exact ih.cut jh

namespace Candidates

def Assignment.identity {P G} (h : History S N P G) : Assignment h P G where
  terms := Lucifer.HigherOrder.Quantified.identitySubstitution G
  predicates := Replacement.identity P G
  values := proofValuation h (Replacement.identity P G)
  respectful := fun _ => proofRespectsArguments _

theorem Assignment.identityAdmissible {P G} (h : History S N P G) : (Assignment.identity h).Admissible h :=
  .intro (Action.identity h) (.intro rfl rfl)

theorem Assignment.identityRepresented {P G} (h : History S N P G) : (Assignment.identity h).Represented :=
  proofValuationRepresents h (Replacement.identity P G)

theorem Assignment.applyIdentity {P G} (h : History S N P G) (a : Formula S N P G) : (Assignment.identity h).apply a = a := by
  change (a.substitute (Lucifer.HigherOrder.Quantified.identitySubstitution G)).replace (Replacement.identity P G) = a
  rw [Formula.substituteIdentity, Formula.replaceIdentity]

/-- Reflection consumes the exact assumption context. It uses no cut theorem,
    model validity or completeness assumption. -/
theorem Realizes.reflects {P G} (h : History S N P G) {g : Context S N P G} {c : Formula S N P G}
    (proof : Realizes h g c) : CutFree h g c := by
  let e := Assignment.identity h
  have he : e.Represented := Assignment.identityRepresented h
  have member := contextMember e he g h (Action.identity h)
  have eq : (fun a => (Action.identity h).apply (e.apply a)) = (fun a => a) := by
    funext a
    rw [Action.applyIdentity, Assignment.applyIdentity]
  rw [eq] at member
  change context e g h (Action.identity h) (List.map id g) at member
  rw [List.map_id] at member
  have result := (interpretationRepresents c e he).reflects h (Action.identity h) g
    (proof e (Assignment.identityAdmissible h) he h (Action.identity h) g member)
  change CutFree h g ((Action.identity h).apply (e.apply c)) at result
  rwa [Action.applyIdentity, Assignment.applyIdentity] at result
end Candidates

/-- Cut elimination for the complete development judgment: multiplicatives,
    additives, exponentials, typed terms and impredicative predicate binders.
    Shared-name generic blocks, finite assumed equality/freshness theories,
    contradiction and pure-test contraction/promotion are included. Other
    fixed leaves remain opaque except the units. -/
theorem cutElimination {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G}
    (p : Provable h g c) : CutFree h g c := Candidates.Realizes.reflects h (candidateFundamental p)

/-- Admissible linear cut preserves both contexts and their multiplicities. -/
theorem cutAdmissible {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G}
    (producer : CutFree h g a) (consumer : CutFree h (a :: d) c) : CutFree h (g ++ d) c :=
  cutElimination (.cut rfl (producer.ofCutFree .full) (consumer.ofCutFree .full))

theorem provableIffCutFree {P G} {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} :
    Provable h g c <-> CutFree h g c := .intro cutElimination (fun p => p.ofCutFree .full)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
