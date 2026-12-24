import Lucifer.HigherOrder.Nominal.Inductive.Phase.FixedPoint
import Lucifer.HigherOrder.Nominal.Inductive.Phase.EqualitySubstitution

namespace Lucifer.HigherOrder.Nominal.Inductive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

def EqualityEligible (x : Predicate S N K) : Prop := Exists fun i => EqualityCandidate i x

def EqualityPreFixed (b : Body S N K K) (x : Predicate S N K) : Prop := Included (equalityInterpret x b) x

def equalityLeast (b : Body S N K K) : Predicate S N K :=
  fun w a g => forall x, EqualityEligible x -> EqualityPreFixed b x -> x w a g

theorem equalityLeastInduction (b : Body S N K K) {x : Predicate S N K}
    (hx : EqualityEligible x) (pre : EqualityPreFixed b x) : Included (equalityLeast b) x := fun _ _ _ h => h x hx pre

theorem equalityLeastNatural (b : Body S N K K) : Natural (equalityLeast b) := by
  intro G H w v a sigma legal g h x hx pre
  let .intro i hi := hx
  exact hi.natural a sigma legal g (h x (.intro i hi) pre)

theorem equalityLeastClosed (b : Body S N K K) : Closed (equalityLeast b) := by
  intro G w a g h x hx pre
  let .intro i hi := hx
  exact hi.closed w a g (closeMono (equalityLeastInduction b (.intro i hi) pre) w a g h)

theorem equalityLeastRespectful (b : Body S N K K) : Respectful (equalityLeast b) := by
  intro G w a a' related g h x hx pre
  let .intro i hi := hx
  exact hi.respectful w a a' related g (h x (.intro i hi) pre)

theorem equalityLeastFold (b : Body S N K K) : EqualityPreFixed b (equalityLeast b) :=
  fun w a g h _x hx pre => pre w a g (equalityInterpretMonotone b (equalityLeastInduction b hx pre) w a g h)

/-- The principal fixed-point candidate argument with typed arguments and
    arbitrary shared nominal worlds. The rule interface is explicit; this
    theorem alone does not provide new object syntax or cut elimination. -/
theorem equalityLeastCandidate (b : Body S N K K) (m : Scoped.Formula S N K)
    (rules : InductionRules b m) : EqualityCandidate m (equalityLeast b) where
  natural := equalityLeastNatural b
  closed := equalityLeastClosed b
  respectful := equalityLeastRespectful b
  identity := by
    intro G w args x hx pre
    let .intro i hi := hx
    have bi := equalityFundamental b hi
    have identity := bi.identity (parameterWorld K) (identitySubstitution K)
    simp only [Scoped.substituteFormulaIdentity] at identity
    have step := hi.reflects (parameterWorld K) (identitySubstitution K) _
      (pre (parameterWorld K) (identitySubstitution K) _ identity)
    simp only [proof, Scoped.substituteFormulaIdentity] at step
    have mapped := b.mapProof step (parameterWorld K)
    apply hi.closed
    intro H v sigma legal d c test
    have member := pre v (composeSubstitution args sigma) _ (bi.identity v _)
    have consumer := test.here member
    have result := rules.induction (b.fill i) mapped v (composeSubstitution args sigma) d c consumer
    simpa only [substituteContext, List.map_cons, List.map_nil,
      Scoped.substituteFormulaComposition, List.singleton_append] using result
  reflects := by
    have bp := equalityFundamental b (EqualityCandidate.proof m)
    have sub : Included (equalityInterpret (equalProof m) b) (equalProof m) :=
      reflectsEqualProof (fun w args g h => rules.fold w args g (bp.reflects w args g h))
    have pre : EqualityPreFixed b (equalityInterpret (equalProof m) b) := equalityInterpretMonotone b sub
    intro G w args g h
    exact equalProofToProof m w args g (sub w args g (h _ (.intro (b.fill m) bp) pre))

theorem equalityLeastUnfold (b : Body S N K K) (m : Scoped.Formula S N K)
    (rules : InductionRules b m) : Included (equalityLeast b) (equalityInterpret (equalityLeast b) b) :=
  equalityLeastInduction b (.intro (b.fill m) (equalityFundamental b (equalityLeastCandidate b m rules)))
    (equalityInterpretMonotone b (equalityLeastFold b))

theorem emptyEqualityCandidate : EqualityCandidate (.zero : Scoped.Formula S N K)
    (equalityLeast (.recur (identitySubstitution K))) := equalityLeastCandidate _ _ emptyRules

/-- No resource context satisfies this least relation
    unless it can derive additive falsity. -/
theorem emptyEqualityReflects {G} (w : World S N G) (args : Substitution S K G) (g : Scoped.Context S N G)
    (h : equalityLeast (.recur (identitySubstitution K)) w args g) : Equational.CutFree w g .zero :=
  emptyEqualityCandidate.reflects w args g h

end Lucifer.HigherOrder.Nominal.Inductive.Phase
