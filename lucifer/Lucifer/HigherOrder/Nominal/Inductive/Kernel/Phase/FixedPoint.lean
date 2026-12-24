import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase.EqualityOperator
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase.Substitution
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Functor

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

def Eligible (x : Predicate S N K) : Prop := Exists fun i => EqualityCandidate i x

def PreFixed (f : Predicate S N K -> Predicate S N K) (x : Predicate S N K) : Prop := Included (f x) x

def least (f : Predicate S N K -> Predicate S N K) : Predicate S N K :=
  fun w a g => forall x, Eligible x -> PreFixed f x -> x w a g

theorem leastInduction (f : Predicate S N K -> Predicate S N K) {x : Predicate S N K}
    (hx : Eligible x) (pre : PreFixed f x) : Included (least f) x := fun _ _ _ h => h x hx pre

theorem leastNatural (f : Predicate S N K -> Predicate S N K) : Natural (least f) := by
  intro G H w v a sigma legal g h x hx pre
  let .intro i hi := hx
  exact hi.natural a sigma legal g (h x (.intro i hi) pre)

theorem leastClosed (f : Predicate S N K -> Predicate S N K) : Closed (least f) := by
  intro G w a g h x hx pre
  let .intro i hi := hx
  exact hi.closed w a g (closeMono (leastInduction f (.intro i hi) pre) w a g h)

theorem leastRespectful (f : Predicate S N K -> Predicate S N K) : Respectful (least f) := by
  intro G w a a' related g h x hx pre
  let .intro i hi := hx
  exact hi.respectful w a a' related g (h x (.intro i hi) pre)

def Monotone (f : Predicate S N K -> Predicate S N K) : Prop :=
  forall {x y}, Included x y -> Included (f x) (f y)

theorem leastFold (f : Predicate S N K -> Predicate S N K) (mono : Monotone f) : PreFixed f (least f) :=
  fun w a g h _x hx pre => pre w a g (mono (leastInduction f hx pre) w a g h)

/-- Candidate reflection for the actual inductive formula. Fold and
    induction are constructors of Kernel.Derives, not assumed rule fields. -/
theorem muCandidate (b : Body S N K K) (f : Predicate S N K -> Predicate S N K) (mono : Monotone f)
    (preserves : forall {i x}, EqualityCandidate i x -> EqualityCandidate (b.fill i) (f x)) :
    EqualityCandidate (definition b) (least f) where
  natural := leastNatural f
  closed := leastClosed f
  respectful := leastRespectful f
  identity := by
    intro G w args x hx pre
    let .intro i hi := hx
    have bi := preserves hi
    have identity := bi.identity (parameterWorld K) (identitySubstitution K)
    simp only [Kernel.substituteFormulaIdentity] at identity
    have step := hi.reflects (parameterWorld K) (identitySubstitution K) _
      (pre (parameterWorld K) (identitySubstitution K) _ identity)
    simp only [proof, Kernel.substituteFormulaIdentity] at step
    have mapped := b.mapProof step (parameterWorld K)
    apply hi.closed
    intro H v sigma legal d c test
    have member := pre v (composeSubstitution args sigma) _ (bi.identity v _)
    have consumer := test.here member
    have result : Kernel.CutFree v (.mu b (composeSubstitution args sigma) :: d) c :=
      .muL mapped (fun _ => .refl _) consumer
    simpa only [substituteContext, List.map_cons, List.map_nil, Kernel.substituteFormulaComposition, Kernel.definitionInstance, Kernel.substituteFormula, List.singleton_append] using result
  reflects := by
    have bp := preserves (EqualityCandidate.proof (definition b))
    have sub : Included (f (equalProof (definition b))) (equalProof (definition b)) :=
      reflectsEqualProof (i := definition b) (fun w args g h => Kernel.Derives.muR (bp.reflects w args g h))
    have pre : PreFixed f (f (equalProof (definition b))) := mono sub
    intro G w args g h
    exact equalProofToProof (definition b) w args g (sub w args g (h _ (.intro (b.fill (definition b)) bp) pre))

theorem leastUnfold (b : Body S N K K) (f : Predicate S N K -> Predicate S N K) (mono : Monotone f)
    (preserves : forall {i x}, EqualityCandidate i x -> EqualityCandidate (b.fill i) (f x)) :
    Included (least f) (f (least f)) :=
  leastInduction f (.intro (b.fill (definition b)) (preserves (muCandidate b f mono preserves))) (mono (leastFold f mono))

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase
