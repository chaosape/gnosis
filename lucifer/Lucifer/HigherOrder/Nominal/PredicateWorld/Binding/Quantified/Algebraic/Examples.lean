import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Induction
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Facts
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckExamples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Examples
open Inductive.Kernel.Predicate (Slot)
open Quantified.Induction
open Induction.Examples (noArgs)
variable {S : Signature} {N : List (Ty S.arity)} {R P G K}

theorem arbitrarySequent (h : History S N P G) (g : Context S N P G) (c : Formula S N P G)
    (valid : forall M : Model S N, M.toBase.Valid h g c) : CutFree h g c := valid_iff_cutFree.mp valid

theorem canonicalReflection (h : History S N P G) (g : Context S N P G) (c : Formula S N P G)
    (valid : (Canonical.model S N).toBase.Valid h g c) : Provable h g c := Canonical.reflects valid

theorem polymorphicIdentity (h : History S N P G) (a : Formula S N (K :: P) G) :
    Valid h [] (.allPred K (.lolli a a)) := soundness (Derives.allPredR (m := .free) (.lolliR .id))

theorem impredicativeInstance : Valid (S := S) (N := N) .empty [Quantified.Examples.polyIdentity S N]
    (.lolli (Quantified.Examples.polyIdentity S N) (Quantified.Examples.polyIdentity S N)) :=
  soundness Quantified.Examples.impredicativeSelfInstance

theorem sharedGeneric (h : History S N P G) s (allowed : List.Mem s N) (a b : Formula S N P (s :: G)) :
    Valid h [.nabla s allowed a, .nabla s allowed b] (.nabla s allowed (.tensor a b)) :=
  soundness (Derives.blockR (m := .free) (bodies := [a,b]) (g := []) (.tensorR (Gamma := [a]) (Delta := [b]) .id .id))

theorem multiplicity (h : History S N P G) (a b : Formula S N P G) :
    Valid h [a,b,b] (.tensor a (.tensor b b)) :=
  soundness (Derives.tensorR (m := .free) (Gamma := [a]) (Delta := [b,b]) .id (.tensorR (Gamma := [b]) (Delta := [b]) .id .id))

theorem rewritingUnderBinders (h : History S N P G) {s t} (allowed : List.Mem t N)
    (a : Formula S N (K :: P) (t :: s :: G)) (x y : Term S G s) :
    Valid h [.fact (.equal x y), (Formula.allPred K (.nabla t allowed a)).instantiateTerm x]
      ((Formula.allPred K (.nabla t allowed a)).instantiateTerm y) :=
  soundness (EqualityExamples.arbitraryContext (h := h) (.allPred K (.nabla t allowed a)) x y)

theorem betaEtaReindexing (M : Model S N) {Q H} {h : History S N P G} {k : History S N Q H} (m n : Action h k)
    (same : @Eq (Replacement S N P Q H) m.predicates n.predicates)
    (eq : forall {s} (v : Var G s), Convert (m.terms v) (n.terms v)) (x : (M.fiber h).Carrier) :
    (M.reindex m).map x = (M.reindex n).map x := M.conversion m n same eq x

theorem sideWorld (w : AssumedFacts.World S N P G) (g : Context S N P G) (c : Formula S N P G)
    (valid : SideValid w g c) : AssumedFacts.CutFree w g c := (sideCompleteness w g c).mp valid

theorem familyEquation (M : Model S N) (h : History S N P G) (b : Family.Bodies S N R P G)
    (positive : Family.Positive b) (i : Slot R K) (args : Substitution S K G) :
    M.toBase.interp h (Family.leastAt b i args) = M.toBase.interp h ((Family.fill b (Family.least b) i).openArguments args) :=
  M.familyFixed h b positive i args

theorem localSemanticInduction (M : Model S N) (h : History S N P G) (b : Family.Bodies S N R P G)
    (v : Replacement S N R P G) (closed : M.FamilyClosed h b v) (i : Slot R K) (args : Substitution S K G) :
    (M.fiber h).le (M.toBase.interp h (Family.leastAt b i args)) (M.toBase.interp h ((v i).openArguments args)) :=
  M.familyLeast h b v closed i args

theorem signedSourceTower (n : Nat) (h : History S N P G) :
    Valid h [] (Source.call (Source.Examples.towerFamily (K := []) n) .here noArgs) :=
  soundness (Source.Examples.towerConstructor n h)

theorem bottomCountermodel : Not ((Canonical.model S N).toBase.Valid .empty [] (.fixed .zero)) :=
  countermodel Quantified.Examples.consistency

theorem universalCountermodel : Not ((Canonical.model S N).toBase.Valid .empty []
    (.allPred [] (Binding.Examples.nullary .here))) := countermodel Quantified.Examples.noUniversalResource

theorem duplicationCountermodel : Not ((Canonical.model S N).toBase.Valid (.predicate [] .empty)
    [Binding.Examples.nullary .here] (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) :=
  countermodel Quantified.Examples.noDuplication

theorem discardCountermodel : Not ((Canonical.model S N).toBase.Valid (.predicate [] .empty)
    [Binding.Examples.nullary .here] (.fixed .one)) := countermodel Quantified.Examples.noDiscard

theorem pureFactCannotPromote (s : Ty S.arity) : Not ((Canonical.model S N).toBase.Valid (.ordinary s (.predicate [] .empty))
    [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here] (.bang (Binding.Examples.nullary .here))) :=
  countermodel (AssumedFactExamples.noResourcePromotion s)

theorem inductiveResourceCountermodel : Not ((Canonical.model S N).toBase.Valid .empty
    [Source.call Source.Examples.owned .here noArgs]
    (.tensor (Source.call Source.Examples.owned .here noArgs) (Source.call Source.Examples.owned .here noArgs))) :=
  countermodel Source.Examples.ownedNoDuplication

theorem canonicalNontrivial : Not ((Canonical.fiber (History.empty (S := S) (N := N))).unit =
    (Canonical.fiber (History.empty (S := S) (N := N))).least) := by
  intro eq
  apply bottomCountermodel (S := S) (N := N)
  change (Canonical.fiber (History.empty (S := S) (N := N))).le _ _
  change (Canonical.fiber (History.empty (S := S) (N := N))).le
    (Canonical.fiber (History.empty (S := S) (N := N))).unit
    (Canonical.fiber (History.empty (S := S) (N := N))).least
  rw [eq]
  exact (Canonical.fiber _).refl _

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Examples
