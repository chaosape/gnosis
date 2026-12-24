import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Space
import Lucifer.Nominal.Sets.RelationFixedPointLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

def Below (M : Scoped.SupportedModel S N) (p q : Valuation M P) : Prop :=
  forall {K} (i : Slot P K), M.action.RelationBelow (M.toModel.envSpace K) (p i) (q i)

def Monotone (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P)) : Prop :=
  forall p q, Below M p q -> Below M (F.toFun p) (F.toFun q)

def PreFixed (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P)) (p : Valuation M P) : Prop :=
  Below M (F.toFun p) p

theorem belowAntisymm (M : Scoped.SupportedModel S N) {p q : Valuation M P}
    (h : Below M p q) (k : Below M q p) : @Eq (Valuation M P) p q := by
  funext K i
  exact M.action.relationBelowAntisymm _ (h i) (k i)

theorem packBelow (M : Scoped.SupportedModel S N) {p q : Valuation M P} (h : Below M p q) :
    M.action.RelationBelow (argumentSpace M P) ((packValuation M P).toFun p) ((packValuation M P).toFun q) :=
  fun x r hr => h x.2.1 x.2.2 r hr

theorem unpackBelow (M : Scoped.SupportedModel S N) {p q : (M.action.relations (argumentSpace M P)).Carrier}
    (h : M.action.RelationBelow (argumentSpace M P) p q) :
    Below M ((unpackValuation M P).toFun p) ((unpackValuation M P).toFun q) :=
  fun i x r hr => h (.mk _ (i,x)) r hr

def packedOperator (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P)) :
    Map (M.action.relations (argumentSpace M P)) (M.action.relations (argumentSpace M P)) :=
  (packValuation M P).compose (F.compose (unpackValuation M P))

theorem packedMonotone (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    (mono : Monotone M F) : M.action.RelationMonotone (argumentSpace M P) (packedOperator M F) :=
  fun _ _ h => packBelow M (mono _ _ (unpackBelow M h))

def least (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P)) : Valuation M P :=
  (unpackValuation M P).toFun (M.action.relationLeast (argumentSpace M P) (packedOperator M F))

theorem leastInduction (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    {p : Valuation M P} (closed : PreFixed M F p) : Below M (least M F) p := by
  have prefixed : M.action.RelationPreFixed (argumentSpace M P) (packedOperator M F) ((packValuation M P).toFun p) := by
    change M.action.RelationBelow _ ((packValuation M P).toFun (F.toFun ((unpackValuation M P).toFun ((packValuation M P).toFun p)))) _
    rw [unpackPackValuation]
    exact packBelow M closed
  have result : Below M (least M F) ((unpackValuation M P).toFun ((packValuation M P).toFun p)) :=
    unpackBelow M (M.action.relationLeastInduction _ _ prefixed)
  rw [unpackPackValuation] at result
  exact @result

theorem leastFixed (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    (mono : Monotone M F) : @Eq (Valuation M P) (F.toFun (least M F)) (least M F) := by
  have eq := congrArg (unpackValuation M P).toFun
    (M.action.relationLeastFixed _ (packedOperator M F) (packedMonotone M F mono))
  change @Eq (Valuation M P) ((unpackValuation M P).toFun ((packValuation M P).toFun (F.toFun (least M F)))) _ at eq
  rw [unpackPackValuation] at eq
  exact eq

theorem leastFold (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    (mono : Monotone M F) : PreFixed M F (least M F) := by
  unfold PreFixed
  rw [leastFixed M F mono]
  exact fun _ _ _ h => h

theorem leastUnfold (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    (mono : Monotone M F) : Below M (least M F) (F.toFun (least M F)) := by
  rw [leastFixed M F mono]
  exact fun _ _ _ h => h

theorem leastMonotone (M : Scoped.SupportedModel S N) (F H : Map (valuationSpace M P) (valuationSpace M P))
    (mh : Monotone M H) (below : forall p, Below M (F.toFun p) (H.toFun p)) : Below M (least M F) (least M H) := by
  apply leastInduction M F
  intro K i env r h
  exact leastFold M H mh i env r (below _ i env r h)

theorem packedRename (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    (p : Permutation) : packedOperator M (Map.rename p F) = Map.rename p (packedOperator M F) := by
  apply Map.ext
  funext q
  apply Map.ext
  funext x
  cases x
  rfl

theorem unpackRename (M : Scoped.SupportedModel S N) (q : (M.action.relations (argumentSpace M P)).Carrier)
    (p : Permutation) : @Eq (Valuation M P)
    ((unpackValuation M P).toFun ((M.action.relations _).action.act p q))
    ((valuationSpace M P).action.act p ((unpackValuation M P).toFun q)) := by
  funext K i
  apply Map.ext
  rfl

theorem leastRename (M : Scoped.SupportedModel S N) (F : Map (valuationSpace M P) (valuationSpace M P))
    (p : Permutation) : @Eq (Valuation M P) (least M (Map.rename p F)) ((valuationSpace M P).action.act p (least M F)) := by
  unfold least
  rw [packedRename, M.action.relationLeastRename, unpackRename]

def leastOperation (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) :
    Map ((valuationSpace M P).arrow (valuationSpace M P)) (valuationSpace M P) where
  toFun := least M
  finite := .intro [] (functionSupport.mpr (fun p _ F => leastRename M F p))

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
