import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionScope
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateOperations

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem Saturated.ext {x y : Saturated h} (eq : @Eq (Predicate h) x.predicate y.predicate) : x = y := by
  cases x
  cases y
  congr 1

theorem Saturated.reindexIdentity (x : Saturated h) : x.reindex (Action.identity h) = x := by
  apply Saturated.ext
  funext Q H k m g
  simp only [Saturated.reindex, Candidates.reindex, Action.leftIdentity]

theorem Saturated.reindexComposition {Q R H J} {k : History S N Q H} {l : History S N R J}
    (x : Saturated h) (m : Action h k) (n : Action k l) : (x.reindex m).reindex n = x.reindex (m.compose n) := by
  apply Saturated.ext
  funext T L v u g
  simp only [Saturated.reindex, Candidates.reindex, Action.associative]

theorem closeReindex {Q H} {k : History S N Q H} (m : Action h k) (x : Predicate h) :
    @Eq (Predicate k) (close (reindex m x)) (reindex m (close x)) := by
  funext R J l n g
  simp only [close, reindex, Tests, Action.associative]

def Valuation.transport {Q R H J} {k : History S N Q H} {l : History S N R J}
    (m : Action k l) (x : Valuation k P) : Valuation l P := fun i => (x i).reindex (m.liftArguments _)

theorem Valuation.transportIdentity {Q H} {k : History S N Q H} (x : Valuation k P) :
    @Eq (Valuation k P) (Valuation.transport (Action.identity k) x) x := by
  funext K i
  simp only [Valuation.transport, Action.liftArgumentsIdentity, Saturated.reindexIdentity]

theorem Valuation.transportComposition {Q R T H J L} {k : History S N Q H} {l : History S N R J} {v : History S N T L}
    (m : Action k l) (n : Action l v) (x : Valuation k P) :
    @Eq (Valuation v P) (Valuation.transport n (Valuation.transport m x)) (Valuation.transport (m.compose n) x) := by
  funext K i
  simp only [Valuation.transport, Saturated.reindexComposition, Action.liftArgumentsComposition]

theorem RepresentsReplacement.transport {Q R H J T} {k : History S N Q H} {l : History S N R J}
    {r : Replacement S N T Q H} {x : Valuation k T} (represents : RepresentsReplacement r x) (m : Action k l) :
    RepresentsReplacement (Replacement.compose r m.terms m.predicates) (Valuation.transport m x) := by
  intro K i
  exact (represents i).reindex (m.liftArguments K)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
