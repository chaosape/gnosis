import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.EqualityOperator
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Substitution
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Functor

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

abbrev Valuation (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Predicate S N K

def Represents (i : Assignment S N P) (x : Valuation S N P) : Prop :=
  forall {K} (k : Slot P K), EqualityCandidate (i k) (x k)
def Below (x y : Valuation S N P) : Prop := forall {K} (i : Slot P K), Included (x i) (y i)
def Eligible (x : Valuation S N P) : Prop := Exists fun i => Represents i x
def PreFixed (f : Valuation S N P -> Valuation S N P) (x : Valuation S N P) : Prop := Below (f x) x

def least (f : Valuation S N P -> Valuation S N P) : Valuation S N P :=
  fun {_K} i {_G} w a g => forall x, Eligible x -> PreFixed f x -> x i w a g

theorem leastInduction (f : Valuation S N P -> Valuation S N P) {x : Valuation S N P}
    (hx : Eligible x) (pre : PreFixed f x) : Below (least f) x := fun {_K} _ {_G} _ _ _ h => h x hx pre

theorem leastNatural (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) : Natural (least f i) := by
  intro G H w v a sigma legal g h x hx pre
  let .intro rho represented := hx
  exact (represented i).natural a sigma legal g (h x (.intro rho represented) pre)

theorem leastClosed (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) : Closed (least f i) := by
  intro G w a g h x hx pre
  let .intro rho represented := hx
  exact (represented i).closed w a g (closeMono (leastInduction f (.intro rho represented) pre i) w a g h)

theorem leastRespectful (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) : Respectful (least f i) := by
  intro G w a a' related g h x hx pre
  let .intro rho represented := hx
  exact (represented i).respectful w a a' related g (h x (.intro rho represented) pre)

def Monotone (f : Valuation S N P -> Valuation S N P) : Prop :=
  forall {x y}, Below x y -> Below (f x) (f y)

theorem leastFold (f : Valuation S N P -> Valuation S N P) (mono : Monotone f) : PreFixed f (least f) :=
  fun {_K} i {_G} w a g h _x hx pre => pre i w a g (mono (leastInduction f hx pre) i w a g h)

/-- The simultaneous identity and reflection argument uses actual family-call
    constructors. Induction checks every coordinate before selecting one. -/
theorem muCandidate (b : Family S N P) (f : Valuation S N P -> Valuation S N P) (mono : Monotone f)
    (preserves : forall {i x}, Represents i x -> Represents (fun j => (b j).fill i) (f x)) :
    Represents (definition b) (least f) := by
  intro K selected
  refine {
    natural := leastNatural f selected
    closed := leastClosed f selected
    respectful := leastRespectful f selected
    identity := ?_
    reflects := ?_ }
  . intro G w args x hx pre
    let .intro i hi := hx
    have bi : Represents (fun j => (b j).fill i) (f x) := preserves hi
    have step : forall {J} (j : Slot P J), Positive.CutFree (parameterWorld J) [(b j).fill i] (i j) := by
      intro J j
      have identity := (bi j).identity (parameterWorld J) (identitySubstitution J)
      have result := (hi j).reflects (parameterWorld J) (identitySubstitution J) _
        (pre j (parameterWorld J) (identitySubstitution J) _ identity)
      simpa only [proof, Positive.substituteFormulaIdentity] using result
    have mapped : forall {J} (j : Slot P J), Positive.CutFree (parameterWorld J)
        [(b j).fill (fun k => (b k).fill i)] ((b j).fill i) := fun j => (b j).mapProof step (parameterWorld _)
    apply (hi selected).closed
    intro H v sigma legal d c test
    have member := pre selected v (composeSubstitution args sigma) _ ((bi selected).identity v _)
    have consumer := test.here member
    have result : Positive.CutFree v (.mu b selected (composeSubstitution args sigma) :: d) c :=
      .muL mapped (fun _ => .refl _) consumer
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormulaComposition,
      Positive.definitionInstance, Positive.substituteFormula, List.singleton_append] using result
  . have bp : Represents (fun j => (b j).fill (definition b)) (f (fun j => equalProof (definition b j))) :=
      preserves (i := definition b) (x := fun j => equalProof (definition b j))
      (fun j => EqualityCandidate.proof (definition b j))
    have sub : Below (f (fun j => equalProof (definition b j))) (fun j => equalProof (definition b j)) := by
      intro J j
      exact reflectsEqualProof (i := definition b j) (fun w args g h => Positive.Derives.muR ((bp j).reflects w args g h))
    have pre : PreFixed f (f (fun j => equalProof (definition b j))) := mono sub
    intro G w args g h
    exact equalProofToProof (definition b selected) w args g
      (sub selected w args g (h _ (.intro (fun j => (b j).fill (definition b)) bp) pre))

/-- Unfolding is now unconditional: the family-call candidate theorem supplies
    the represented intersection needed by least-family induction. -/
theorem leastUnfold (b : Family S N P) (f : Valuation S N P -> Valuation S N P) (mono : Monotone f)
    (preserves : forall {i x}, Represents i x -> Represents (fun j => (b j).fill i) (f x)) :
    Below (least f) (f (least f)) :=
  leastInduction f (.intro (fun j => (b j).fill (definition b))
    (preserves (muCandidate b f mono preserves))) (mono (leastFold f mono))

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
