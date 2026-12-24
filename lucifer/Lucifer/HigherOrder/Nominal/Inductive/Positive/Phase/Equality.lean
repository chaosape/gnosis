import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Generic
import Lucifer.HigherOrder.Nominal.Inductive.Positive.FormulaConversion

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)}

abbrev ArgsEqual (w : World S N G) (a b : Substitution S K G) := SubstitutionsEqual w a b

namespace ArgsEqual

theorem refl (w : World S N G) (a : Substitution S K G) : ArgsEqual w a a := fun _ => .refl _

theorem symm {w : World S N G} {a b : Substitution S K G} (h : ArgsEqual w a b) : ArgsEqual w b a :=
  fun v => .symm (h v)

theorem trans {w : World S N G} {a b c : Substitution S K G} (h : ArgsEqual w a b) (k : ArgsEqual w b c) :
    ArgsEqual w a c := fun v => .trans (h v) (k v)

theorem transport {w : World S N G} {v : World S N H} {a b : Substitution S K G}
    (h : ArgsEqual w a b) (sigma : Substitution S G H) (legal : Admissible w v sigma) :
    ArgsEqual v (composeSubstitution a sigma) (composeSubstitution b sigma) := by
  let .intro map eq := legal
  rw [<- eq]
  intro r z
  exact map.transport (h z)

theorem precompose {L} {w : World S N G} {a b : Substitution S K G} (h : ArgsEqual w a b)
    (sigma : Substitution S L K) : ArgsEqual w (composeSubstitution sigma a) (composeSubstitution sigma b) :=
  fun z => termCongruence h (sigma z)

theorem extend {s} {w : World S N G} {a b : Substitution S K G} (h : ArgsEqual w a b)
    (t : Term S G s) : ArgsEqual w (Phase.extend a t) (Phase.extend b t) := by
  intro r z
  cases z with
  | here => exact .refl _
  | there z => exact h z

theorem ordinary {w : World S N G} {a b : Substitution S K G} (h : ArgsEqual w a b) (s : Ty S.arity) :
    ArgsEqual (w.ordinary s) (liftSubstitution s a) (liftSubstitution s b) :=
  liftEquality h s _ (fun _ p => (World.Map.dropOrdinary s w).transport p)

theorem fresh {w : World S N G} {a b : Substitution S K G} (h : ArgsEqual w a b)
    (s : Ty S.arity) (allowed : List.Mem s N) :
    ArgsEqual (w.fresh s allowed) (liftSubstitution s a) (liftSubstitution s b) :=
  liftEquality h s _ (fun _ p => (World.Map.dropFresh s allowed w).transport p)

end ArgsEqual

/-- Equality changes predicate arguments, while the world and entire linear
    context stay fixed. This is stronger than legal-world naturality. -/
def Respectful (x : Predicate S N K) : Prop :=
  forall {G} (w : World S N G) (a b : Substitution S K G), ArgsEqual w a b ->
    forall g, x w a g -> x w b g

/-- The proof predicate includes every same-shape congruent conclusion in
    every future legal world. Quantifying over formulas, rather than only
    argument lists, makes reindexing along arbitrary substitutions coherent.
    No cut is used to convert an arbitrary producer. -/
def equalProof (i : Positive.Formula S N K) : Predicate S N K := fun {G} w a g =>
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall c, FormulaEqual v (Positive.substituteFormula (composeSubstitution a sigma) i) c ->
      Positive.CutFree v (substituteContext sigma g) c

theorem equalProofHere {i : Positive.Formula S N K} {w : World S N G} {a : Substitution S K G} {g c}
    (h : equalProof i w a g) (related : FormulaEqual w (Positive.substituteFormula a i) c) :
    Positive.CutFree w g c := by
  have result := h w (identitySubstitution G) (Admissible.identity w) c
  simp only [argsIdentity, contextIdentity] at result
  exact result related

theorem equalProofNatural (i : Positive.Formula S N K) : Natural (equalProof i) := by
  intro G H w v a sigma legal g h J u tau permitted c related
  rw [argsAssociative] at related
  rw [contextComposition]
  exact h u (composeSubstitution sigma tau) (legal.compose permitted) c related

theorem equalProofRespectful (i : Positive.Formula S N K) : Respectful (equalProof i) := by
  intro G w a b related g h H v sigma legal c after
  exact h v sigma legal c
    ((FormulaEqual.instances i v _ _ (ArgsEqual.transport related sigma legal)).trans after)

theorem equalProofClosed (i : Positive.Formula S N K) : Closed (equalProof i) := by
  intro G w a g h H v sigma legal c related
  have result := h v sigma legal [] c
  simp only [List.append_nil] at result
  apply result
  intro J u tau permitted d hd
  have relation := related.transportWith tau permitted
  rw [Positive.substituteFormulaComposition] at relation
  have producer := equalProofHere hd relation
  simpa only [substituteContext, List.map_nil, List.append_nil] using producer

theorem equalProofCandidate (i : Positive.Formula S N K) : Candidate i (equalProof i) where
  natural := equalProofNatural i
  closed := equalProofClosed i
  identity := by
    intro G w a H v sigma legal c related
    have result := related.derives
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormulaComposition] using result
  reflects := fun w a _ h => equalProofHere h (FormulaEqual.refl w _)

/-- The structural conversion theorem upgrades arbitrary producers; no cut
    theorem occurs in this implication or in its transitive dependencies. -/
theorem proofToEqualProof (i : Positive.Formula S N K) : Included (proof i) (equalProof i) := by
  intro G w a g h H v sigma legal c related
  have producer := substituteWith h sigma legal
  rw [Positive.substituteFormulaComposition] at producer
  exact convertCutFree producer (ContextEqual.refl v _) related

theorem equalProofToProof (i : Positive.Formula S N K) : Included (equalProof i) (proof i) :=
  (equalProofCandidate i).reflects

theorem proofEqualsEqualProof (i : Positive.Formula S N K) :
    @Eq (Predicate S N K) (proof i) (equalProof i) := by
  funext G w a g
  exact propext (.intro (proofToEqualProof i w a g) (equalProofToProof i w a g))

theorem proofRespectful (i : Positive.Formula S N K) : Respectful (proof i) := by
  intro G w a b related g h
  exact convertCutFree h (ContextEqual.refl w g) (FormulaEqual.instances i w a b related)

/-- Ordinary proof reflection now supplies all congruent future conclusions,
    using structural conversion rather than composition by cut. -/
theorem reflectsEqualProof {i : Positive.Formula S N K} {x : Predicate S N K}
    (reflects : Included x (proof i)) : Included x (equalProof i) :=
  fun w a g h => proofToEqualProof i w a g (reflects w a g h)

theorem closeRespectful {x : Predicate S N K} (respect : Respectful x) : Respectful (close x) := by
  intro G w a b related g h H v sigma legal d c test
  apply h v sigma legal d c
  intro J u tau permitted e he
  exact test u tau permitted e
    (respect u _ _ (ArgsEqual.transport (ArgsEqual.transport related sigma legal) tau permitted) e he)

structure EqualityCandidate (i : Positive.Formula S N K) (x : Predicate S N K) : Prop extends Candidate i x where
  respectful : Respectful x

theorem EqualityCandidate.proof (i : Positive.Formula S N K) : EqualityCandidate i (equalProof i) :=
  .mk (equalProofCandidate i) (equalProofRespectful i)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
