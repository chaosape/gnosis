import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldCorrectness
import Lucifer.HigherOrder.Nominal.PredicateWorld.SignatureModels

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Examples
open Lucifer.Nominal (Name Outside Bag)
open Lucifer.Nominal.Sets
open Inductive.Kernel.Predicate (Valuation Slot)
variable {S : Signature} {N : List (Ty S.arity)}

def noArguments (G : List (Ty S.arity)) : Substitution S [] G := fun v => nomatch v

def nullary {P G} (i : Slot P []) : Formula S N P G := .pred i (noArguments G)

def captureName (S : Signature) (N : List (Ty S.arity)) : Formula S N [] [.base 0] :=
  .fixed (.atom (.mk 0 1 (fun _ => .base 0)) (fun _ => .var .here))

theorem capturedNameMeaning (a : Name) :
    (captureName S N).interp (scopedBagModel S N) (emptyValuation _) (nameValue a (.base 0),PUnit.unit) =
      (BagModel.owns a).predicate.toFun := rfl

/-- A substituted formula keeps its old variable free beneath a new binder. -/
theorem termCaptureAvoided (s : Ty S.arity) :
    (Formula.all s (nullary .here : Formula S N [[]] [s,.base 0])).instantiatePredicate (captureName S N) =
      .all s (.fixed (.atom (.mk 0 1 (fun _ => .base 0)) (fun _ => .var (.there .here)))) := rfl

/-- The inner predicate binder retains its own slot; only the outer one is
    instantiated. This also exercises replacement at positive positions. -/
theorem predicateCaptureAvoided (value : Formula S N [] []) :
    (Formula.allPred [] (.tensor (nullary .here) (nullary (.there .here))) : Formula S N [[]] []).instantiatePredicate value =
      .allPred [] (.tensor (nullary .here) (value.rename (fun i => .there i))) := by
  simp only [Formula.instantiatePredicate, Formula.replace, Replacement.single, Replacement.lift, nullary,
    Formula.openArguments, appendSubstitution, Formula.substituteIdentity]
  congr 3
  funext s v
  nomatch v

def captureMap (allowed : List.Mem (TypeExpr.base 0) N) :
    WorldMap (.predicate [] (.fresh (.base 0) allowed (.empty : History S N [] [])))
      (.fresh (.base 0) allowed .empty) := .assignPredicate (captureName S N) (.identity _)

theorem captureMapLegal (allowed : List.Mem (TypeExpr.base 0) N) :
    Preserves (scopedBagModel S N) (.predicate [] (.fresh (.base 0) allowed .empty))
      (.fresh (.base 0) allowed .empty) ((captureMap (S := S) allowed).meaning (scopedBagModel S N)) :=
  (captureMap allowed).preserves _ (bagPredicateParameters S N)

theorem captureThenFreshLegal (allowed : List.Mem (TypeExpr.base 0) N) :
    Preserves (scopedBagModel S N) (.fresh (.base 0) allowed (.predicate [] (.fresh (.base 0) allowed .empty)))
      (.fresh (.base 0) allowed (.fresh (.base 0) allowed .empty))
      ((WorldMap.liftFresh (.base 0) allowed (captureMap (S := S) allowed)).meaning (scopedBagModel S N)) :=
  (WorldMap.liftFresh (.base 0) allowed (captureMap allowed)).preserves _ (bagPredicateParameters S N)

def hiddenMap (S : Signature) (N : List (Ty S.arity)) :
    WorldMap (.predicate [] (.empty : History S N [] [])) .empty :=
  .assignPredicate (.fixed (closedObservation S N)) (.identity .empty)

/-- Removing the signature hypothesis breaks preservation even for a
    syntactically constructed map and a closed atomic replacement. -/
theorem hiddenMapFreshFails (s : Ty S.arity) (allowed : List.Mem s N) (a : Name) (outside : Outside a [0]) :
    Not (Preserves (hiddenNameModel S N a) (.fresh s allowed (.predicate [] .empty)) (.fresh s allowed .empty)
      ((WorldMap.liftFresh s allowed (hiddenMap S N)).meaning (hiddenNameModel S N a))) := by
  intro h
  have legal := h _ _ (emptyFreshLegal (hiddenNameModel S N a) s allowed a outside)
  have fresh := earlierPredicate (hiddenNameModel S N a) allowed .empty
    (((Formula.fixed (closedObservation S N) : Formula S N [] []).abstract (K := []) (G := []) (hiddenNameModel S N a)).toFun (emptyValuation _,PUnit.unit))
    (emptyValuation _) PUnit.unit a legal
  apply ownershipNotFresh a
  exact freshApplication (x := PUnit.unit) fresh (.intro [] (.intro (fun _ _ => rfl) (fun h => nomatch h)))

theorem allPredicateFalse (M : Scoped.SupportedModel S N) (r : M.resources.pcm.Resource) :
    Not ((Formula.allPred [] (nullary .here) : Formula S N [] []).interp M (emptyValuation _) PUnit.unit r) := by
  intro h
  exact h (Map.constant _ M.action.zero)

theorem existentialOwnership (a : Name) :
    (Formula.exPred [] (nullary .here) : Formula S N [] []).interp (scopedBagModel S N) (emptyValuation _) PUnit.unit (Bag.single a) :=
  .intro (ownedPredicate S N a) rfl

theorem duplicatedNullaryFails (a : Name) :
    Not (forall r, (nullary .here : Formula S N [[]] []).interp (scopedBagModel S N)
      (cons (ownedPredicate S N a) (emptyValuation _)) PUnit.unit r ->
      (Formula.tensor (nullary .here) (nullary .here) : Formula S N [[]] []).interp (scopedBagModel S N)
        (cons (ownedPredicate S N a) (emptyValuation _)) PUnit.unit r) := BagModel.noDuplication a

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Examples
