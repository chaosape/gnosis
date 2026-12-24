import Lucifer.HigherOrder.Nominal.Inductive.Phase.Substitution
import Lucifer.HigherOrder.Nominal.Inductive.Functor

namespace Lucifer.HigherOrder.Nominal.Inductive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

def Eligible (x : Predicate S N K) : Prop := Exists fun i => Candidate i x

def PreFixed (b : Body S N K K) (x : Predicate S N K) : Prop := Included (interpret x b) x

def least (b : Body S N K K) : Predicate S N K :=
  fun w a g => forall x, Eligible x -> PreFixed b x -> x w a g

theorem leastInduction (b : Body S N K K) {x : Predicate S N K}
    (hx : Eligible x) (pre : PreFixed b x) : Included (least b) x := fun _ _ _ h => h x hx pre

theorem leastNatural (b : Body S N K K) : Natural (least b) := by
  intro G H w v a sigma legal g h x hx pre
  let .intro i hi := hx
  exact hi.natural a sigma legal g (h x (.intro i hi) pre)

theorem leastClosed (b : Body S N K K) : Closed (least b) := by
  intro G w a g h x hx pre
  let .intro i hi := hx
  exact hi.closed w a g (closeMono (leastInduction b (.intro i hi) pre) w a g h)

theorem leastFold (b : Body S N K K) : PreFixed b (least b) :=
  fun w a g h _x hx pre => pre w a g (interpretMonotone b (leastInduction b hx pre) w a g h)

/-- The exact proof interface required to interpret one inductive formula.
    These are fold and induction rules, not cut or semantic-validity premises.
    This structure does not add either rule to Equational.Derives. -/
structure InductionRules (b : Body S N K K) (m : Scoped.Formula S N K) : Prop where
  fold : forall {G} (w : World S N G) (args : Substitution S K G) (g : Scoped.Context S N G),
    Equational.CutFree w g (Scoped.substituteFormula args (b.fill m)) ->
      Equational.CutFree w g (Scoped.substituteFormula args m)
  induction : forall i : Scoped.Formula S N K,
    Equational.CutFree (parameterWorld K) [b.fill i] i ->
    forall {G} (w : World S N G) (args : Substitution S K G) (g : Scoped.Context S N G) c,
      Equational.CutFree w (Scoped.substituteFormula args i :: g) c ->
      Equational.CutFree w (Scoped.substituteFormula args m :: g) c

/-- The principal fixed-point candidate argument with typed arguments and
    arbitrary shared nominal worlds. The rule interface is explicit; this
    theorem alone does not provide new object syntax or cut elimination. -/
theorem leastCandidate (b : Body S N K K) (m : Scoped.Formula S N K)
    (rules : InductionRules b m) : Candidate m (least b) where
  natural := leastNatural b
  closed := leastClosed b
  identity := by
    intro G w args x hx pre
    let .intro i hi := hx
    have bi := fundamental b hi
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
    have bp := fundamental b (Candidate.proof m)
    have sub : Included (interpret (proof m) b) (proof m) :=
      fun w args g h => rules.fold w args g (bp.reflects w args g h)
    have pre : PreFixed b (interpret (proof m) b) := interpretMonotone b sub
    intro G w args g h
    exact sub w args g (h _ (.intro (b.fill m) bp) pre)

theorem leastUnfold (b : Body S N K K) (m : Scoped.Formula S N K)
    (rules : InductionRules b m) : Included (least b) (interpret (least b) b) :=
  leastInduction b (.intro (b.fill m) (fundamental b (leastCandidate b m rules)))
    (interpretMonotone b (leastFold b))

/-- Concrete rule evidence: recursion with no seed has additive falsity as
    its least formula. This uses zero-left, not cut admissibility. -/
theorem emptyRules : InductionRules (.recur (identitySubstitution K) : Body S N K K) .zero where
  fold := by
    intro G w args g h
    simpa only [Body.fill, Scoped.substituteFormula] using h
  induction := by
    intro i step G w args g c h
    exact .zeroL

theorem emptyCandidate : Candidate (.zero : Scoped.Formula S N K)
    (least (.recur (identitySubstitution K))) := leastCandidate _ _ emptyRules

/-- No resource context in a consistent world satisfies this least relation
    unless it can derive additive falsity. -/
theorem emptyReflects {G} (w : World S N G) (args : Substitution S K G) (g : Scoped.Context S N G)
    (h : least (.recur (identitySubstitution K)) w args g) : Equational.CutFree w g .zero :=
  emptyCandidate.reflects w args g h

end Lucifer.HigherOrder.Nominal.Inductive.Phase
