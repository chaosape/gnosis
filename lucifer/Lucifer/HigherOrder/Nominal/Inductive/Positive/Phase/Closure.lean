import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Transport

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)}

def close (x : Predicate S N K) : Predicate S N K := fun {G} w a g =>
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall d c, Tests x v (composeSubstitution a sigma) d c ->
      Positive.CutFree v (substituteContext sigma g ++ d) c

def Closed (x : Predicate S N K) : Prop := Included (close x) x

theorem enter {x : Predicate S N K} (natural : Natural x) : Included x (close x) := by
  intro G w a g h H v sigma legal d c test
  exact test.here (natural a sigma legal g h)

theorem closeNatural (x : Predicate S N K) : Natural (close x) := by
  intro G H w v a sigma legal g h J u tau permitted d c test
  rw [contextComposition]
  apply h u (composeSubstitution sigma tau) (legal.compose permitted) d c
  intro L z rho admitted e he
  apply test z rho admitted e
  simpa only [argsAssociative] using he

theorem closeMono {x y : Predicate S N K} (h : Included x y) : Included (close x) (close y) := by
  intro G w a g hg H v sigma legal d c test
  apply hg v sigma legal d c
  intro J u tau permitted e he
  exact test u tau permitted e (h u _ e he)

theorem closeClosed (x : Predicate S N K) : Closed (close x) := by
  intro G w a g h H v sigma legal d c test
  apply h v sigma legal d c
  intro J u tau permitted e he
  have result := he u (identitySubstitution J) (Admissible.identity u)
    (substituteContext tau d) (Positive.substituteFormula tau c)
  simp only [argsIdentity, contextIdentity] at result
  exact result (test.transport tau permitted)

theorem closeLeast {x y : Predicate S N K} (closed : Closed y) (h : Included x y) :
    Included (close x) y := fun _ _ _ hg => closed _ _ _ (closeMono h _ _ _ hg)

theorem closedPerm {x : Predicate S N K} (closed : Closed x) (natural : Natural x)
    {w : World S N G} {a : Substitution S K G} {g d : Positive.Context S N G}
    (p : g.Perm d) (h : x w a g) : x w a d := by
  apply closed
  intro H v sigma legal e c test
  exact .exchange ((p.map _).append_right e) (test.here (natural a sigma legal g h))

/-- The proof predicate is closed without invoking cut. -/
def proof (i : Positive.Formula S N K) : Predicate S N K :=
  fun w a g => Positive.CutFree w g (Positive.substituteFormula a i)

theorem proofNatural (i : Positive.Formula S N K) : Natural (proof i) := by
  intro G H w v a sigma legal g h
  have result := substituteWith h sigma legal
  simpa only [proof, Positive.substituteFormulaComposition] using result

theorem proofClosed (i : Positive.Formula S N K) : Closed (proof i) := by
  intro G w a g h
  have result := h w (identitySubstitution G) (Admissible.identity w) [] (Positive.substituteFormula a i)
  simp only [argsIdentity, contextIdentity, List.append_nil] at result
  apply result
  intro H v sigma _ d hd
  simpa only [proof, substituteContext, List.map_nil, List.append_nil, Positive.substituteFormulaComposition] using hd

structure Candidate (i : Positive.Formula S N K) (x : Predicate S N K) : Prop where
  natural : Natural x
  closed : Closed x
  identity : forall {G} (w : World S N G) (a : Substitution S K G), x w a [Positive.substituteFormula a i]
  reflects : Included x (proof i)

theorem Candidate.proof (i : Positive.Formula S N K) : Candidate i (proof i) :=
  .mk (proofNatural i) (proofClosed i) (fun _ _ => .id) (fun _ _ _ h => h)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
