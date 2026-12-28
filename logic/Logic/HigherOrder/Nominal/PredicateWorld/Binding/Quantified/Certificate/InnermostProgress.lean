import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost
open Witness (CutFreeTree full Ready)
variable {S : Signature} {N : List (Ty S.arity)} {ready : Ready S N}
  {P G} {h : History S N P G} {g c} {p q : Tree .full h g c}

def asCutFree (p : Tree .full h g c) (ok : p.check = true) (no : p.hasCut = false) :
    CutFreeTree h g c :=
  .mk (p.reclassify .free) (.intro ((p.reclassifyCheckOfNoCut .free no).trans ok)
    ((p.reclassifyHasCut .free).trans no))

theorem full_asCutFree (p : Tree .full h g c) (ok : p.check = true) (no : p.hasCut = false) :
    (full (asCutFree p ok no)).val = p := p.reclassify_back .free

/-- Under a binder the step takes place in the premise's extended world.
    At a cut with active children, either child is eligible. The proof
    of existence needs to exhibit only one successor. -/
theorem progress (ready : Ready S N) (p : Tree .full h g c) (ok : p.check = true)
    (active : p.hasCut = true) : Exists fun q => Step ready q p := by
  induction p with
  | id | oneR | topR | zeroL | facts | absurdFacts => cases active
  | exchange _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.exchange step)
  | oneL _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.oneL step)
  | tensorL _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.tensorL step)
  | lolliR _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.lolliR step)
  | withL1 _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.withL1 step)
  | withL2 _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.withL2 step)
  | plusR1 _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.plusR1 step)
  | plusR2 _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.plusR2 step)
  | promote _ ih =>
    let .intro _ step := ih (Bool.and_eq_true_iff.mp ok).2 active
    exact .intro _ (.promote step)
  | derelict _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.derelict step)
  | weaken _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.weaken step)
  | contract _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.contract step)
  | allR _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.allR step)
  | allL _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.allL step)
  | exR _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.exR step)
  | exL _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.exL step)
  | allPredR _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.allPredR step)
  | allPredL _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.allPredL step)
  | exPredR _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.exPredR step)
  | exPredL _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.exPredL step)
  | blockR _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.blockR step)
  | blockL _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.blockL step)
  | factR _ _ ih =>
    let .intro _ step := ih (Bool.and_eq_true_iff.mp ok).2 active
    exact .intro _ (.factR step)
  | factL _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.factL step)
  | contractFact _ _ ih =>
    let .intro _ step := ih ok active
    exact .intro _ (.contractFact step)
  | rewrite _ _ ih =>
    let .intro _ step := ih (Bool.and_eq_true_iff.mp ok).2 active
    exact .intro _ (.rewrite step)
  | tensorR _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_true] at active
    cases active with
    | inl hp =>
      let .intro _ step := ih ok.1 hp
      exact .intro _ (.tensorRLeft step)
    | inr hq =>
      let .intro _ step := jh ok.2 hq
      exact .intro _ (.tensorRRight step)
  | lolliL _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_true] at active
    cases active with
    | inl hp =>
      let .intro _ step := ih ok.1 hp
      exact .intro _ (.lolliLLeft step)
    | inr hq =>
      let .intro _ step := jh ok.2 hq
      exact .intro _ (.lolliLRight step)
  | withR _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_true] at active
    cases active with
    | inl hp =>
      let .intro _ step := ih ok.1 hp
      exact .intro _ (.withRLeft step)
    | inr hq =>
      let .intro _ step := jh ok.2 hq
      exact .intro _ (.withRRight step)
  | plusL _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_true] at active
    cases active with
    | inl hp =>
      let .intro _ step := ih ok.1 hp
      exact .intro _ (.plusLLeft step)
    | inr hq =>
      let .intro _ step := jh ok.2 hq
      exact .intro _ (.plusLRight step)
  | cut p q ih jh =>
    simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] at ok
    cases ap : p.hasCut with
    | true =>
      let .intro _ step := ih ok.1 ap
      exact .intro _ (.cutLeft step)
    | false =>
      cases aq : q.hasCut with
      | true =>
        let .intro _ step := jh ok.2 aq
        exact .intro _ (.cutRight step)
      | false =>
        have step := Step.root (ready := ready) (asCutFree p ok.1 ap) (asCutFree q ok.2 aq)
        rw [full_asCutFree, full_asCutFree] at step
        exact .intro _ step

def Terminal (ready : Ready S N) (p : Tree .full h g c) :=
  forall q, Not (Step ready q p)

theorem terminal_iff (ready : Ready S N) (p : Tree .full h g c) (ok : p.check = true) :
    Terminal ready p <-> p.hasCut = false := by
  constructor
  . intro stop
    cases active : p.hasCut with
    | false => rfl
    | true =>
      let .intro q step := progress ready p ok active
      exact (stop q step).elim
  . intro no q step
    have zero := (Tree.cutCount_zero_iff p).mpr no
    have := step.count
    omega

/-- Run n q p records n successive innermost eliminations from p to q.
    The direction agrees with Step and Acc. -/
inductive Run (ready : Ready S N) {P G} {h : History S N P G} {g c} :
    Nat -> Tree .full h g c -> Tree .full h g c -> Prop where
  | nil (p : Tree .full h g c) : Run ready 0 p p
  | cons {n : Nat} {p q r : Tree .full h g c} :
      Step ready q p -> Run ready n r q -> Run ready (n + 1) r p

variable {n : Nat}

theorem Run.count (run : Run ready n q p) : p.cutCount = q.cutCount + n := by
  induction run with
  | nil => rfl
  | cons step _ ih => rw [step.count, ih, Nat.add_assoc]

theorem Run.check (run : Run ready n q p) : q.check = p.check := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact ih.trans step.check

theorem Run.terminal_iff (run : Run ready n q p) (ok : p.check = true) :
    Terminal ready q <-> n = p.cutCount := by
  rw [Innermost.terminal_iff ready q (run.check.trans ok), <- Tree.cutCount_zero_iff]
  have := run.count
  omega

theorem completeRun (ready : Ready S N) (p : Tree .full h g c) (ok : p.check = true) :
    Exists fun q => Run ready p.cutCount q p := by
  induction accessible ready p with
  | intro p _ ih =>
    cases active : p.hasCut with
    | false =>
      rw [(Tree.cutCount_zero_iff p).mpr active]
      exact .intro _ (.nil p)
    | true =>
      let .intro q step := progress ready p ok active
      let .intro r rest := ih q step (step.check.trans ok)
      rw [step.count]
      exact .intro r (.cons step rest)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost
