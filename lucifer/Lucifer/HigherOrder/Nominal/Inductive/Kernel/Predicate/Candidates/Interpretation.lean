import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase.Interpretation

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

abbrev Valuation (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Phase.Predicate S N K

def Represents (rho : Assignment S N P) (v : Valuation S N P) : Prop :=
  forall {K} (i : Slot P K), EqualityCandidate (rho i) (v i)

mutual
  def interpret (v : Valuation S N P) {G} (a : Template S N P G) : Phase.Predicate S N G :=
    match a with
    | .hole i args => reindex args (v i)
    | .fixed a => interpretFormula a
    | .tensor a b => tensor (interpret v a) (interpret v b)
    | .lolli a b => lolli (interpret v a) (interpret v b)
    | .conj a b => meet (interpret v a) (interpret v b)
    | .plus a b => plus (interpret v a) (interpret v b)
    | .bang a => bang (interpret v a)
    | .all _ a => all (interpret v a)
    | .ex _ a => ex (interpret v a)
    | .nabla _ allowed a => nabla allowed (interpret v a)
    | .mu b args => reindex args (least (interpretDefinition v b))
  def interpretDefinition (v : Valuation S N P) {K G} (b : Definition S N P K G) (x : Phase.Predicate S N K) : Phase.Predicate S N G :=
    match b with
    | .recur args => reindex args x
    | .fixed a => interpret v a
    | .tensor a b => tensor (interpretDefinition v a x) (interpretDefinition v b x)
    | .lolli a b => lolli (interpret v a) (interpretDefinition v b x)
    | .conj a b => meet (interpretDefinition v a x) (interpretDefinition v b x)
    | .plus a b => plus (interpretDefinition v a x) (interpretDefinition v b x)
    | .bang a => bang (interpretDefinition v a x)
    | .all _ a => all (interpretDefinition v a x)
    | .ex _ a => ex (interpretDefinition v a x)
    | .nabla _ allowed a => nabla allowed (interpretDefinition v a x)
end

theorem recursiveMonotone {K G} (v : Valuation S N P) (b : Definition S N P K G) {x y : Phase.Predicate S N K} (h : Included x y) :
    Included (interpretDefinition v b x) (interpretDefinition v b y) := by
  match b with
  | .recur args =>
    simp only [interpretDefinition]
    intro H w a g hg
    exact h w _ g hg
  | .fixed a =>
    simp only [interpretDefinition]
    intro H w args g hg
    exact hg
  | .tensor a b =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg
    let .intro d (.intro e (.intro eq (.intro hd he))) := hg
    exact .intro d (.intro e (.intro eq (.intro (recursiveMonotone v a h w args d hd) (recursiveMonotone v b h w args e he))))
  | .conj a b =>
    simp only [interpretDefinition]
    intro H w args g hg
    exact .intro (recursiveMonotone v a h w args g hg.left) (recursiveMonotone v b h w args g hg.right)
  | .plus a b =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg
    exact hg.elim (fun hd => .inl (recursiveMonotone v a h w args g hd)) (fun he => .inr (recursiveMonotone v b h w args g he))
  | .lolli a b =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg J future sigma legal d hd
    exact recursiveMonotone v b h future _ _ (hg future sigma legal d hd)
  | .bang a =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg
    exact .intro hg.left (recursiveMonotone v a h w args g hg.right)
  | .all s a =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg J future sigma legal t
    exact recursiveMonotone v a h future _ _ (hg future sigma legal t)
  | .ex s a =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg
    let .intro t ht := hg
    exact .intro t (recursiveMonotone v a h w _ g ht)
  | .nabla s allowed a =>
    simp only [interpretDefinition]
    apply closeMono
    intro H w args g hg
    let .intro bodies (.intro d (.intro eq hd)) := hg
    exact .intro bodies (.intro d (.intro eq (recursiveMonotone v a h _ _ _ hd)))
termination_by structural b


end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
