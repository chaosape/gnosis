import Lucifer.Nominal.Constraints.Soundness
import Lucifer.Nominal.Constraints.Embedding
import Lucifer.Nominal.Scoped.TestBoundary

namespace Lucifer.Nominal.Constraints
open FirstOrder
variable {N : List Ty}

theorem consistency {G} (hist : Scoped.History N G) : Not (Provable hist [] .zero) := by
  intro proof
  let .intro env legal := legalEnvironment hist
  exact soundness proof sideModel env legal Bag.empty rfl

theorem noSelfFresh {G s} (hist : Scoped.History N G) (allowed : List.Mem s N) (t : Term G s) :
    Not (Provable hist [] (.fresh s allowed t t)) := by
  intro proof
  let .intro env legal := legalEnvironment hist
  exact (Conflict.selfFresh allowed t).sound sideModel env legal Bag.empty
    (soundness proof sideModel env legal Bag.empty rfl)

theorem noDiscardAtEquality {G s} (hist : Scoped.History N G) (t : Term G s) :
    Not (Provable hist [Scoped.token] (.equal t t)) := by
  intro proof
  let .intro env legal := legalEnvironment hist
  have input : Scoped.interpContext sideModel [Scoped.token (N := N)] env (Bag.single 0) := by
    rw [Scoped.interpContextSingleton]
    rfl
  have drop := (soundness proof sideModel env legal (Bag.single 0) input).1
  have counts := congrArg (fun r : Bag => r.count 0) drop
  simp [Bag.model, Bag.single, Bag.empty] at counts

theorem noDuplication {G} (hist : Scoped.History N G) :
    Not (Provable hist [Scoped.token] (.tensor Scoped.token Scoped.token)) := by
  intro proof
  exact Synchronized.noDuplication ((conservative hist [Linear.token] (.tensor Linear.token Linear.token)).mp proof)

theorem noDiscard {G} (hist : Scoped.History N G) : Not (Provable hist [Scoped.token] .one) := by
  intro proof
  exact Synchronized.noDiscard ((conservative hist [Linear.token] .one).mp proof)

theorem selfFreshElimination {G s} (hist : Scoped.History N G) (allowed : List.Mem s N)
    (t : Term G s) (Gamma : Scoped.Context N G) (C : Scoped.Formula N G) :
    CutFree hist (.fresh s allowed t t :: Gamma) C := .conflictL (.selfFresh allowed t)

theorem equalityFreshnessElimination {G s} (hist : Scoped.History N G) (allowed : List.Mem s N)
    (n v : Term G s) (Gamma : Scoped.Context N G) (C : Scoped.Formula N G) :
    CutFree hist (.equal n v :: .fresh s allowed n v :: Gamma) C := .equalFreshL

theorem freshNamesDistinct {G s} (hist : Scoped.History N G) (allowed : List.Mem s N) (t : Term G s) :
    CutFree hist [] (.nabla s allowed (.lolli (.equal (freshTerm s) (weaken s t)) .zero)) :=
  .nablaR (.lolliR (.conflictL (.equalApart (.newest allowed hist t))))

theorem freshNamesDistinctReverse {G s} (hist : Scoped.History N G) (allowed : List.Mem s N) (t : Term G s) :
    CutFree hist [] (.nabla s allowed (.lolli (.equal (weaken s t) (freshTerm s)) .zero)) :=
  .nablaR (.lolliR (.conflictL (.equalApartRev (.newest allowed hist t))))

theorem selfFreshStrict {G s} (hist : Scoped.History N G) (allowed : List.Mem s N) (t : Term G s) :
    CutFree hist [.fresh s allowed t t] .zero /\
      Not (Scoped.Provable hist [.fresh s allowed t t] .zero) :=
  .intro (selfFreshElimination hist allowed t [] .zero) (Scoped.noSelfFreshElimination hist allowed t)

theorem applyTheorem {G} {hist : Scoped.History N G} {V D : Scoped.Context N G} {A B : Scoped.Formula N G}
    (lemma : Provable hist V (.lolli A B)) (argument : Provable hist D A) : CutFree hist (V ++ D) B := by
  apply cutElimination
  apply Derives.cut rfl lemma
  simpa only [List.append_nil] using Derives.lolliL (Delta := []) argument (.id (A := B))

end Lucifer.Nominal.Constraints
