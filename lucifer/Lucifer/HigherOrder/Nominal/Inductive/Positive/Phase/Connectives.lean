import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Closure

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

def product (x y : Predicate S N K) : Predicate S N K := fun w a g =>
  Exists fun d => Exists fun e => g = d ++ e /\ x w a d /\ y w a e

def union (x y : Predicate S N K) : Predicate S N K := fun w a g => x w a g \/ y w a g
def meet (x y : Predicate S N K) : Predicate S N K := fun w a g => x w a g /\ y w a g
def reusable (x : Predicate S N K) : Predicate S N K := fun w a g => Positive.Reusable g /\ x w a g

def tensor (x y : Predicate S N K) : Predicate S N K := close (product x y)
def plus (x y : Predicate S N K) : Predicate S N K := close (union x y)
def bang (x : Predicate S N K) : Predicate S N K := close (reusable x)

/-- Implication tests its argument in every legally substituted world. -/
def arrow (x y : Predicate S N K) : Predicate S N K := fun {G} w a g =>
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall d, x v (composeSubstitution a sigma) d ->
      y v (composeSubstitution a sigma) (d ++ substituteContext sigma g)

def lolli (x y : Predicate S N K) : Predicate S N K := close (arrow x y)

theorem productNatural {x y : Predicate S N K} (hx : Natural x) (hy : Natural y) : Natural (product x y) := by
  intro G H w v a sigma legal g h
  let .intro d (.intro e (.intro eq (.intro hd he))) := h
  subst g
  exact .intro (substituteContext sigma d) (.intro (substituteContext sigma e)
    (.intro (List.map_append ..) (.intro (hx a sigma legal d hd) (hy a sigma legal e he))))

theorem unionNatural {x y : Predicate S N K} (hx : Natural x) (hy : Natural y) : Natural (union x y) :=
  fun a sigma legal g h => h.elim (fun h => .inl (hx a sigma legal g h))
    (fun h => .inr (hy a sigma legal g h))

theorem meetNatural {x y : Predicate S N K} (hx : Natural x) (hy : Natural y) : Natural (meet x y) :=
  fun a sigma legal g h => .intro (hx a sigma legal g h.left) (hy a sigma legal g h.right)

theorem meetClosed {x y : Predicate S N K} (hx : Closed x) (hy : Closed y) : Closed (meet x y) :=
  fun w a g h => .intro (hx w a g (closeMono (fun _ _ _ => And.left) w a g h))
    (hy w a g (closeMono (fun _ _ _ => And.right) w a g h))

theorem reusableNatural {x : Predicate S N K} (hx : Natural x) : Natural (reusable x) :=
  fun a sigma legal g h => .intro (reusableSubstitute sigma h.left) (hx a sigma legal g h.right)

theorem arrowNatural (x y : Predicate S N K) : Natural (arrow x y) := by
  intro G H w v a sigma legal g h J u tau permitted d hd
  rw [contextComposition, argsAssociative] at *
  exact h u (composeSubstitution sigma tau) (legal.compose permitted) d hd

theorem arrowHere {x y : Predicate S N K} {G} {w : World S N G} {a : Substitution S K G} {g}
    (h : arrow x y w a g) {d} (hd : x w a d) : y w a (d ++ g) := by
  have result := h w (identitySubstitution G) (Admissible.identity w) d
  simp only [argsIdentity, contextIdentity] at result
  exact result hd

namespace Candidate
variable {a b : Positive.Formula S N K} {x y : Predicate S N K}

theorem tensor (hx : Candidate a x) (hy : Candidate b y) : Candidate (.tensor a b) (Phase.tensor x y) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w args H v sigma legal d c test
    have h := test.here (.intro [Positive.substituteFormula (composeSubstitution args sigma) a]
      (.intro [Positive.substituteFormula (composeSubstitution args sigma) b]
        (.intro rfl (.intro (hx.identity v _) (hy.identity v _)))))
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormula,
      Positive.substituteFormulaComposition, List.singleton_append] using Positive.Derives.tensorL (Gamma := d) h
  reflects := closeLeast (proofClosed _) (by
    intro G w args g h
    let .intro d (.intro e (.intro eq (.intro hd he))) := h
    subst g
    exact .tensorR (hx.reflects w args d hd) (hy.reflects w args e he))

theorem conj (hx : Candidate a x) (hy : Candidate b y) : Candidate (.conj a b) (meet x y) where
  natural := meetNatural hx.natural hy.natural
  closed := meetClosed hx.closed hy.closed
  identity := by
    intro G w args
    constructor
    . apply hx.closed
      intro H v sigma legal d c test
      have h := test.here (hx.identity v (composeSubstitution args sigma))
      simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormula,
        Positive.substituteFormulaComposition, List.singleton_append] using
        Positive.Derives.withL1 (Gamma := d) (B := Positive.substituteFormula (composeSubstitution args sigma) b) h
    . apply hy.closed
      intro H v sigma legal d c test
      have h := test.here (hy.identity v (composeSubstitution args sigma))
      simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormula,
        Positive.substituteFormulaComposition, List.singleton_append] using
        Positive.Derives.withL2 (Gamma := d) (A := Positive.substituteFormula (composeSubstitution args sigma) a) h
  reflects := fun w args g h => .withR (hx.reflects w args g h.left) (hy.reflects w args g h.right)

theorem plus (hx : Candidate a x) (hy : Candidate b y) : Candidate (.plus a b) (Phase.plus x y) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w args H v sigma legal d c test
    have h := Positive.Derives.plusL (Gamma := d)
      (test.here (.inl (hx.identity v (composeSubstitution args sigma))))
      (test.here (.inr (hy.identity v (composeSubstitution args sigma))))
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormula,
      Positive.substituteFormulaComposition, List.singleton_append] using h
  reflects := closeLeast (proofClosed _) (fun w args g h => h.elim
    (fun h => .plusR1 (hx.reflects w args g h)) (fun h => .plusR2 (hy.reflects w args g h)))

theorem bang (hx : Candidate a x) : Candidate (.bang a) (Phase.bang x) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w args
    apply enter (reusableNatural hx.natural)
    constructor
    . intro b hb
      cases hb with
      | head => exact .intro _ rfl
      | tail _ no => cases no
    . apply hx.closed
      intro H v sigma legal d c test
      have h := Positive.Derives.derelict (Gamma := d) (test.here (hx.identity v (composeSubstitution args sigma)))
      simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormula,
        Positive.substituteFormulaComposition, List.singleton_append] using h
  reflects := closeLeast (proofClosed (.bang a)) (fun w args g h => .promote h.left (hx.reflects w args g h.right))

theorem lolli (hx : Candidate a x) (hy : Candidate b y) : Candidate (.lolli a b) (Phase.lolli x y) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w args
    apply enter (arrowNatural x y)
    intro H v sigma legal g hg
    apply hy.closed
    intro J u tau permitted d c test
    have producer := hx.reflects u _ _ (hx.natural _ tau permitted g hg)
    have consumer := test.here (hy.identity u _)
    have h := Positive.Derives.lolliL producer consumer
    apply Positive.Derives.exchange _ h
    simp only [substituteContext, List.map_append, List.map_cons, List.map_nil,
      Positive.substituteFormula, Positive.substituteFormulaComposition, argsAssociative, List.append_assoc, List.singleton_append]
    exact List.perm_middle.symm
  reflects := closeLeast (proofClosed (.lolli a b)) (fun w args g h =>
    .lolliR (hy.reflects w args _ (arrowHere h (hx.identity w args))))

end Candidate
end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
