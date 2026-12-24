import Lucifer.HigherOrder.Nominal.Inductive.Phase.Generic
import Lucifer.HigherOrder.Nominal.Inductive.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N K L G : List (Ty S.arity)}

def reindex (sigma : Substitution S K L) (x : Predicate S N K) : Predicate S N L :=
  fun w args g => x w (composeSubstitution sigma args) g

theorem reindexNatural (sigma : Substitution S K L) {x : Predicate S N K}
    (hx : Natural x) : Natural (reindex sigma x) := by
  intro G H w v a tau legal g h
  have result := hx (composeSubstitution sigma a) tau legal g h
  simpa only [reindex, argsAssociative] using result

theorem reindexClosed (sigma : Substitution S K L) {x : Predicate S N K}
    (hx : Closed x) : Closed (reindex sigma x) := by
  intro G w args g h
  apply hx
  intro H v tau legal d c test
  apply h v tau legal d c
  intro J u rho permitted e he
  apply test u rho permitted e
  simpa only [reindex, argsAssociative] using he

theorem Candidate.reindex {i : Scoped.Formula S N K} {x : Predicate S N K}
    (hx : Candidate i x) (sigma : Substitution S K L) :
    Candidate (Scoped.substituteFormula sigma i) (reindex sigma x) where
  natural := reindexNatural sigma hx.natural
  closed := reindexClosed sigma hx.closed
  identity := by
    intro G w a
    simpa only [Phase.reindex, Scoped.substituteFormulaComposition] using hx.identity w (composeSubstitution sigma a)
  reflects := by
    intro G w a g h
    have result := hx.reflects w (composeSubstitution sigma a) g h
    simpa only [Phase.proof, Scoped.substituteFormulaComposition] using result

/-- Interpret a typed positive body as an operator on world-indexed candidates.
    Fixed formulas retain the existing calculus; recursive calls reindex the
    candidate using their full typed argument substitution. -/
def interpret (x : Predicate S N K) : {G : List (Ty S.arity)} -> Body S N K G -> Predicate S N G
  | _, .recur args => reindex args x
  | _, .fixed a => proof a
  | _, .tensor a b => tensor (interpret x a) (interpret x b)
  | _, .conj a b => meet (interpret x a) (interpret x b)
  | _, .plus a b => plus (interpret x a) (interpret x b)
  | _, .lolli a b => lolli (proof a) (interpret x b)
  | _, .bang a => bang (interpret x a)
  | _, .all _ a => all (interpret x a)
  | _, .ex _ a => ex (interpret x a)
  | _, .nabla _ allowed a => nabla allowed (interpret x a)

theorem fundamental (b : Body S N K G) {i : Scoped.Formula S N K} {x : Predicate S N K}
    (hx : Candidate i x) : Candidate (b.fill i) (interpret x b) := by
  induction b with
  | recur args => exact hx.reindex args
  | fixed a => exact Candidate.proof a
  | tensor a b ha hb => exact ha.tensor hb
  | conj a b ha hb => exact ha.conj hb
  | plus a b ha hb => exact ha.plus hb
  | lolli a b hb => exact (Candidate.proof a).lolli hb
  | bang a ha => exact ha.bang
  | all s a ha => exact ha.all
  | ex s a ha => exact ha.ex
  | nabla s allowed a ha => exact ha.nabla allowed

theorem interpretNatural {x : Predicate S N K} (hx : Natural x) (b : Body S N K G) :
    Natural (interpret x b) := by
  induction b with
  | recur args => exact reindexNatural args hx
  | fixed a => exact proofNatural a
  | conj a b ha hb => exact meetNatural ha hb
  | tensor | plus | lolli | bang | all | ex | nabla => exact closeNatural _

theorem interpretClosed {x : Predicate S N K} (hx : Closed x) (b : Body S N K G) :
    Closed (interpret x b) := by
  induction b with
  | recur args => exact reindexClosed args hx
  | fixed a => exact proofClosed a
  | conj a b ha hb => exact meetClosed ha hb
  | tensor | plus | lolli | bang | all | ex | nabla => exact closeClosed _

theorem interpretMonotone (b : Body S N K G) {x y : Predicate S N K} (h : Included x y) :
    Included (interpret x b) (interpret y b) := by
  induction b with
  | recur args => exact fun w a g hg => h w _ g hg
  | fixed a => exact fun _ _ _ hg => hg
  | tensor a b ha hb =>
    apply closeMono
    intro H w args g hg
    let .intro d (.intro e (.intro eq (.intro hd he))) := hg
    exact .intro d (.intro e (.intro eq (.intro (ha w args d hd) (hb w args e he))))
  | conj a b ha hb => exact fun w args g hg => .intro (ha w args g hg.left) (hb w args g hg.right)
  | plus a b ha hb => exact closeMono (fun w args g hg => hg.elim
      (fun hd => .inl (ha w args g hd)) (fun he => .inr (hb w args g he)))
  | lolli a b hb =>
    apply closeMono
    intro H w args g hg J v sigma legal d hd
    exact hb v _ _ (hg v sigma legal d hd)
  | bang a ha => exact closeMono (fun w args g hg => .intro hg.left (ha w args g hg.right))
  | all s a ha =>
    apply closeMono
    intro H w args g hg J v sigma legal t
    exact ha v _ _ (hg v sigma legal t)
  | ex s a ha =>
    apply closeMono
    intro H w args g hg
    let .intro t ht := hg
    exact .intro t (ha w _ g ht)
  | nabla s allowed a ha =>
    apply closeMono
    intro H w args g hg
    let .intro bodies (.intro d (.intro eq hd)) := hg
    exact .intro bodies (.intro d (.intro eq (ha _ _ _ hd)))

end Lucifer.HigherOrder.Nominal.Inductive.Phase
