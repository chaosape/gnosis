import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityRules
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFactExamples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityExamples
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

def unaryArgs {s} (t : Term S G s) : Substitution S [s] G := fun v => match v with
  | .here => t
  | .there no => nomatch no

theorem predicateRewrite {s} (i : Inductive.Kernel.Predicate.Slot P [s]) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), .pred i (unaryArgs t)] (.pred i (unaryArgs u)) :=
  Derives.predicateCongruence i _ _ (fs := [.equal t u]) (by
    intro v z
    cases z with
    | here => exact .hyp (.head _)
    | there no => cases no)

/-- Repeated arguments remain the same identity on both occurrences. -/
theorem repeatedArguments {s} (i : Inductive.Kernel.Predicate.Slot P [s,s]) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), .pred i (Binding.appendSubstitution (unaryArgs t) (unaryArgs t))]
      (.pred i (Binding.appendSubstitution (unaryArgs u) (unaryArgs u))) := by
  apply Derives.predicateCongruence (fs := [.equal t u])
  intro v z
  cases z with
  | here => exact .hyp (.head _)
  | there z => cases z with
    | here => exact .hyp (.head _)
    | there no => cases no

theorem arbitraryContext {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), body.instantiateTerm t] (body.instantiateTerm u) :=
  Derives.rewriteTerm body (fs := [.equal t u]) (.hyp (.head _)) .id

theorem reverseContext {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), body.instantiateTerm u] (body.instantiateTerm t) :=
  Derives.rewriteTerm body (fs := [.equal t u]) (.symm (.hyp (.head _))) .id

theorem conversion {s} (body : Formula S N P (s :: G)) {t u : Term S G s} (eq : Convert t u) :
    CutFree h [body.instantiateTerm t] (body.instantiateTerm u) :=
  Derives.rewriteTerm body (fs := []) (.convert eq) .id

theorem underPredicateBinder {s K} (body : Formula S N (K :: P) (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), (Formula.allPred K body).instantiateTerm t]
      ((Formula.allPred K body).instantiateTerm u) := arbitraryContext _ t u

theorem underTermBinder {s v} (body : Formula S N P (v :: s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), (Formula.all v body).instantiateTerm t]
      ((Formula.all v body).instantiateTerm u) := arbitraryContext _ t u

theorem underGenericBinder {s v} (allowed : List.Mem v N) (body : Formula S N P (v :: s :: G))
    (t u : Term S G s) :
    CutFree h [.fact (.equal t u), (Formula.nabla v allowed body).instantiateTerm t]
      ((Formula.nabla v allowed body).instantiateTerm u) := arbitraryContext _ t u

theorem normalizeRewriteCut {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal t u), body.instantiateTerm t]
      (.tensor (body.instantiateTerm u) (.fixed .one)) := by
  apply cutElimination
  have producer := (arbitraryContext (h := h) body t u).ofCutFree .full
  have consumer : Provable h [body.instantiateTerm u] (.tensor (body.instantiateTerm u) (.fixed .one)) :=
    .tensorR .id .oneR
  exact .cut rfl producer consumer

theorem normalizeFactCutIntoRewrite {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    CutFree h [.fact (.equal u t), body.instantiateTerm t] (body.instantiateTerm u) :=
  cutElimination (.cut rfl ((AssumedFactExamples.symmetry u t).ofCutFree .full)
    ((arbitraryContext body t u).ofCutFree .full))

theorem sideWorldRewrite {s} (body : Formula S N P (s :: G)) (t u : Term S G s) :
    AssumedFacts.CutFree (.mk h [.equal t u]) [body.instantiateTerm t] (body.instantiateTerm u) :=
  AssumedFacts.Derives.rewriteTerm body (.hyp (.head _)) (AssumedFacts.identity _)

theorem transportedRewrite {s} (body : Formula S N P (s :: G)) (t u : Term S G s)
    {Q H} {k : History S N Q H} (m : WorldMap h k) :
    CutFree k (mapContext m [.fact (.equal t u), body.instantiateTerm t]) (m.apply (body.instantiateTerm u)) :=
  (arbitraryContext body t u).substitute m

theorem noResourceCopy (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) :=
  AssumedFactExamples.noResourceCopy s

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.EqualityExamples
