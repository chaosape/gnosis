import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase.FixedPoint
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase.Base

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase
variable {S : Signature} {N : List (Ty S.arity)}

mutual
  def interpretFormula {G} (a : Formula S N G) : Predicate S N G :=
    match a with
    | .atom _ _ => equalProof a
    | .equal t u => test (.equal t u)
    | .fresh _ allowed n v => test (.fresh allowed n v)
    | .one => unit
    | .top => greatest
    | .zero => bottom
    | .tensor a b => tensor (interpretFormula a) (interpretFormula b)
    | .lolli a b => lolli (interpretFormula a) (interpretFormula b)
    | .conj a b => meet (interpretFormula a) (interpretFormula b)
    | .plus a b => plus (interpretFormula a) (interpretFormula b)
    | .bang a => bang (interpretFormula a)
    | .all _ a => all (interpretFormula a)
    | .ex _ a => ex (interpretFormula a)
    | .nabla _ allowed a => nabla allowed (interpretFormula a)
    | .mu b args => reindex args (least (interpretBody b))
  def interpretBody {K G} (b : Body S N K G) (x : Predicate S N K) : Predicate S N G :=
    match b with
    | .recur args => reindex args x
    | .fixed a => interpretFormula a
    | .tensor a b => tensor (interpretBody a x) (interpretBody b x)
    | .lolli a b => lolli (interpretFormula a) (interpretBody b x)
    | .conj a b => meet (interpretBody a x) (interpretBody b x)
    | .plus a b => plus (interpretBody a x) (interpretBody b x)
    | .bang a => bang (interpretBody a x)
    | .all _ a => all (interpretBody a x)
    | .ex _ a => ex (interpretBody a x)
    | .nabla _ allowed a => nabla allowed (interpretBody a x)
end

theorem interpretBodyMonotone {K G} (b : Body S N K G) {x y : Predicate S N K} (h : Included x y) :
    Included (interpretBody b x) (interpretBody b y) := by
  match b with
  | .recur args =>
    simp only [interpretBody]
    intro H w a g hg
    exact h w _ g hg
  | .fixed a =>
    simp only [interpretBody]
    intro H w args g hg
    exact hg
  | .tensor a b =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg
    let .intro d (.intro e (.intro eq (.intro hd he))) := hg
    exact .intro d (.intro e (.intro eq (.intro (interpretBodyMonotone a h w args d hd) (interpretBodyMonotone b h w args e he))))
  | .conj a b =>
    simp only [interpretBody]
    intro H w args g hg
    exact .intro (interpretBodyMonotone a h w args g hg.left) (interpretBodyMonotone b h w args g hg.right)
  | .plus a b =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg
    exact hg.elim (fun hd => .inl (interpretBodyMonotone a h w args g hd)) (fun he => .inr (interpretBodyMonotone b h w args g he))
  | .lolli a b =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg J v sigma legal d hd
    exact interpretBodyMonotone b h v _ _ (hg v sigma legal d hd)
  | .bang a =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg
    exact .intro hg.left (interpretBodyMonotone a h w args g hg.right)
  | .all s a =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg J v sigma legal t
    exact interpretBodyMonotone a h v _ _ (hg v sigma legal t)
  | .ex s a =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg
    let .intro t ht := hg
    exact .intro t (interpretBodyMonotone a h w _ g ht)
  | .nabla s allowed a =>
    simp only [interpretBody]
    apply closeMono
    intro H w args g hg
    let .intro bodies (.intro d (.intro eq hd)) := hg
    exact .intro bodies (.intro d (.intro eq (interpretBodyMonotone a h _ _ _ hd)))
termination_by structural b

mutual
  /-- Every actual formula, including inductive calls, has a natural, closed,
      equality-respecting candidate with identity membership and reflection.
      This alone is not interpretation soundness for arbitrary derivations. -/
  theorem formulaCandidate {G} (a : Formula S N G) : EqualityCandidate a (interpretFormula a) := by
    match a with
    | .atom _ _ => exact EqualityCandidate.proof _
    | .equal t u => exact testCandidate (.equal t u)
    | .fresh _ allowed n v => exact testCandidate (.fresh allowed n v)
    | .one => exact unitCandidate
    | .top => exact greatestCandidate
    | .zero => exact bottomCandidate
    | .tensor a b => exact (formulaCandidate a).tensor (formulaCandidate b)
    | .lolli a b => exact (formulaCandidate a).lolli (formulaCandidate b)
    | .conj a b => exact (formulaCandidate a).conj (formulaCandidate b)
    | .plus a b => exact (formulaCandidate a).plus (formulaCandidate b)
    | .bang a => exact (formulaCandidate a).bang
    | .all _ a => exact (formulaCandidate a).all
    | .ex _ a => exact (formulaCandidate a).ex
    | .nabla _ allowed a => exact (formulaCandidate a).nabla allowed
    | .mu b args =>
      exact (muCandidate b (interpretBody b) (interpretBodyMonotone b) (fun h => bodyCandidate b h)).reindex args
  theorem bodyCandidate {K G} (b : Body S N K G) {i : Formula S N K} {x : Predicate S N K}
      (h : EqualityCandidate i x) : EqualityCandidate (b.fill i) (interpretBody b x) := by
    match b with
    | .recur args => exact h.reindex args
    | .fixed a => exact formulaCandidate a
    | .tensor a b => exact (bodyCandidate a h).tensor (bodyCandidate b h)
    | .lolli a b => exact (formulaCandidate a).lolli (bodyCandidate b h)
    | .conj a b => exact (bodyCandidate a h).conj (bodyCandidate b h)
    | .plus a b => exact (bodyCandidate a h).plus (bodyCandidate b h)
    | .bang a => exact (bodyCandidate a h).bang
    | .all _ a => exact (bodyCandidate a h).all
    | .ex _ a => exact (bodyCandidate a h).ex
    | .nabla _ allowed a => exact (bodyCandidate a h).nabla allowed
end

open Lucifer.HigherOrder.Quantified (composeSubstitution liftSubstitution)

theorem equalProofSubstitution {K L} (sigma : Substitution S K L) (i : Formula S N K) :
    @Eq (Predicate S N L) (equalProof (substituteFormula sigma i)) (reindex sigma (equalProof i)) := by
  funext G w a g
  simp only [equalProof, reindex, substituteFormulaComposition, argsAssociative]

theorem interpretFormulaSubstitution {G H} (a : Formula S N G) (sigma : Substitution S G H) :
    @Eq (Predicate S N H) (interpretFormula (substituteFormula sigma a)) (reindex sigma (interpretFormula a)) := by
  match a with
  | .atom _ _ => exact equalProofSubstitution sigma _
  | .equal t u => exact testSubstitution sigma (.equal t u)
  | .fresh _ allowed n v => exact testSubstitution sigma (.fresh allowed n v)
  | .one => exact (unitReindex sigma).symm
  | .top => rfl
  | .zero => exact (bottomReindex sigma).symm
  | .tensor a b => simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a sigma,
      interpretFormulaSubstitution b sigma, tensorReindex]
  | .lolli a b => simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a sigma,
      interpretFormulaSubstitution b sigma, lolliReindex]
  | .conj a b =>
    simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a sigma, interpretFormulaSubstitution b sigma]
    rfl
  | .plus a b => simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a sigma,
      interpretFormulaSubstitution b sigma, plusReindex]
  | .bang a => simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a sigma, bangReindex]
  | .all s a => simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a (liftSubstitution s sigma), allReindex]
  | .ex s a => simp only [substituteFormula, interpretFormula, interpretFormulaSubstitution a (liftSubstitution s sigma), exReindex]
  | .nabla s allowed a => simp only [substituteFormula, interpretFormula,
      interpretFormulaSubstitution a (liftSubstitution s sigma), nablaReindex]
  | .mu b args => exact (reindexComposition args sigma (least (interpretBody b))).symm
termination_by structural a

theorem interpretBodyFill {K G} (b : Body S N K G) (i : Formula S N K) :
    @Eq (Predicate S N G) (interpretFormula (b.fill i)) (interpretBody b (interpretFormula i)) := by
  match b with
  | .recur args => exact interpretFormulaSubstitution i args
  | .fixed a => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Body.fill, interpretFormula, interpretBody]
    first
    | rw [interpretBodyFill a i, interpretBodyFill b i]
    | rw [interpretBodyFill b i]
  | .bang a => simp only [Body.fill, interpretFormula, interpretBody, interpretBodyFill a i]
  | .all s a | .ex s a | .nabla s allowed a => simp only [Body.fill, interpretFormula, interpretBody, interpretBodyFill a i]
termination_by structural b

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase
