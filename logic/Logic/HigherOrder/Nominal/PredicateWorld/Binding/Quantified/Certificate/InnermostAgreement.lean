import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InnermostProgress
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessElimination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost
open Witness (CutFreeTree full join Ready eliminate)
variable {S : Signature} {N : List (Ty S.arity)} {ready : Ready S N}
  {P G} {h : History S N P G} {g c} {p q r : Tree .full h g c}

private theorem congrBoth {A B C : Type} (f : A -> B -> C) {x y : A} {u v : B}
    (left : x = y) (right : u = v) : f x u = f y v :=
  congr (congrArg f left) right

/-- Postorder elimination leaves a cut-free premise unchanged, including
    the exact exchange, substitution and equality certificates. -/
theorem eliminate_free (ready : Ready S N) (p : Tree .full h g c)
    (ok : p.check = true) (no : p.hasCut = false) :
    (eliminate ready p ok).val = p.reclassify .free := by
  induction p with
  | id | oneR | topR | zeroL | facts | absurdFacts => rfl
  | cut => cases no
  | @exchange _ _ _ _ _ _ e _ ih =>
    exact congrArg (Tree.exchange e) (ih ok no)
  | oneL _ ih =>
    exact congrArg Tree.oneL (ih ok no)
  | tensorR _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at no
    exact congrBoth Tree.tensorR (ih ok.1 no.1) (jh ok.2 no.2)
  | tensorL _ ih =>
    exact congrArg Tree.tensorL (ih ok no)
  | lolliR _ ih =>
    exact congrArg Tree.lolliR (ih ok no)
  | lolliL _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at no
    exact congrBoth Tree.lolliL (ih ok.1 no.1) (jh ok.2 no.2)
  | withR _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at no
    exact congrBoth Tree.withR (ih ok.1 no.1) (jh ok.2 no.2)
  | @withL1 _ _ _ _ _ B _ _ ih =>
    exact congrArg (Tree.withL1 (B := B)) (ih ok no)
  | @withL2 _ _ _ _ A _ _ _ ih =>
    exact congrArg (Tree.withL2 (A := A)) (ih ok no)
  | @plusR1 _ _ _ _ _ B _ ih =>
    exact congrArg (Tree.plusR1 (B := B)) (ih ok no)
  | @plusR2 _ _ _ _ A _ _ ih =>
    exact congrArg (Tree.plusR2 (A := A)) (ih ok no)
  | plusL _ _ ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at no
    exact congrBoth Tree.plusL (ih ok.1 no.1) (jh ok.2 no.2)
  | promote _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact congrArg Tree.promote (ih ok.2 no)
  | derelict _ ih =>
    exact congrArg Tree.derelict (ih ok no)
  | @weaken _ _ _ _ A _ _ ih =>
    exact congrArg (Tree.weaken (A := A)) (ih ok no)
  | contract _ ih =>
    exact congrArg Tree.contract (ih ok no)
  | @allR _ _ _ _ g _ _ ih =>
    exact congrArg (Tree.allR (g := g)) (ih ok no)
  | @allL _ _ _ _ _ a _ t _ ih =>
    exact congrArg (Tree.allL (a := a) t) (ih ok no)
  | @exR _ _ _ _ _ a t _ ih =>
    exact congrArg (Tree.exR (a := a) t) (ih ok no)
  | @exL _ _ _ _ g _ c _ ih =>
    exact congrArg (Tree.exL (g := g) (c := c)) (ih ok no)
  | @allPredR _ _ _ _ g _ _ ih =>
    exact congrArg (Tree.allPredR (g := g)) (ih ok no)
  | @allPredL _ _ _ _ _ a _ value _ ih =>
    exact congrArg (Tree.allPredL (a := a) value) (ih ok no)
  | @exPredR _ _ _ _ _ a value _ ih =>
    exact congrArg (Tree.exPredR (a := a) value) (ih ok no)
  | @exPredL _ _ _ _ g _ c _ ih =>
    exact congrArg (Tree.exPredL (g := g) (c := c)) (ih ok no)
  | @blockR _ _ _ _ _ bodies g _ _ ih =>
    exact congrArg (Tree.blockR (bodies := bodies) (g := g)) (ih ok no)
  | @blockL _ _ _ _ _ bodies g c _ ih =>
    exact congrArg (Tree.blockL (bodies := bodies) (g := g) (c := c)) (ih ok no)
  | @factR _ _ _ _ _ e _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact congrArg (Tree.factR e) (ih ok.2 no)
  | @factL _ _ _ _ _ f _ ih =>
    exact congrArg (Tree.factL f) (ih ok no)
  | @contractFact _ _ _ _ _ f _ ih =>
    exact congrArg (Tree.contractFact f) (ih ok no)
  | @rewrite _ _ _ _ _ _ _ e _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact congrArg (Tree.rewrite e) (ih ok.2 no)

theorem eliminate_full (ready : Ready S N) (x : CutFreeTree h g c) :
    eliminate ready (full x).val (full x).property = x := by
  apply Subtype.ext
  exact (eliminate_free ready (full x).val (full x).property
    ((x.val.reclassifyHasCut .full).trans x.property.2)).trans (x.val.reclassify_back .full)

/-- One arbitrary step leaves the value of postorder elimination unchanged.
    For the root this is the very same join operation. For a surrounding
    rule use congruence in the selected premise only. -/
theorem Step.agreement (step : Step ready q p) (ok : p.check = true) :
    eliminate ready q (step.check.trans ok) = eliminate ready p ok := by
  induction step with
  | root x y =>
    exact (eliminate_full ready (join ready x y)).trans
      (congrBoth (join ready) (eliminate_full ready x).symm (eliminate_full ready y).symm)
  | @exchange _ _ _ _ _ _ e _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.exchange e) (congrArg Subtype.val (ih ok)))
  | oneL _ ih =>
    exact Subtype.ext (congrArg Tree.oneL (congrArg Subtype.val (ih ok)))
  | @tensorRLeft _ _ _ _ _ _ _ _ _ other _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.tensorR t (eliminate ready other ok.2).val)
      (congrArg Subtype.val (ih ok.1)))
  | @tensorRRight _ _ _ _ _ _ _ other _ _ _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.tensorR (eliminate ready other ok.1).val t)
      (congrArg Subtype.val (ih ok.2)))
  | tensorL _ ih =>
    exact Subtype.ext (congrArg Tree.tensorL (congrArg Subtype.val (ih ok)))
  | lolliR _ ih =>
    exact Subtype.ext (congrArg Tree.lolliR (congrArg Subtype.val (ih ok)))
  | @lolliLLeft _ _ _ _ _ _ _ _ _ _ other _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.lolliL t (eliminate ready other ok.2).val)
      (congrArg Subtype.val (ih ok.1)))
  | @lolliLRight _ _ _ _ _ _ _ _ other _ _ _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.lolliL (eliminate ready other ok.1).val t)
      (congrArg Subtype.val (ih ok.2)))
  | @withRLeft _ _ _ _ _ _ _ _ other _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.withR t (eliminate ready other ok.2).val)
      (congrArg Subtype.val (ih ok.1)))
  | @withRRight _ _ _ _ _ _ other _ _ _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.withR (eliminate ready other ok.1).val t)
      (congrArg Subtype.val (ih ok.2)))
  | @withL1 _ _ _ _ _ B _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.withL1 (B := B)) (congrArg Subtype.val (ih ok)))
  | @withL2 _ _ _ _ A _ _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.withL2 (A := A)) (congrArg Subtype.val (ih ok)))
  | @plusR1 _ _ _ _ _ B _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.plusR1 (B := B)) (congrArg Subtype.val (ih ok)))
  | @plusR2 _ _ _ _ A _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.plusR2 (A := A)) (congrArg Subtype.val (ih ok)))
  | @plusLLeft _ _ _ _ _ _ _ _ _ other _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.plusL t (eliminate ready other ok.2).val)
      (congrArg Subtype.val (ih ok.1)))
  | @plusLRight _ _ _ _ _ _ _ other _ _ _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (fun t => Tree.plusL (eliminate ready other ok.1).val t)
      (congrArg Subtype.val (ih ok.2)))
  | promote _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg Tree.promote (congrArg Subtype.val (ih ok.2)))
  | derelict _ ih =>
    exact Subtype.ext (congrArg Tree.derelict (congrArg Subtype.val (ih ok)))
  | @weaken _ _ _ _ A _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.weaken (A := A)) (congrArg Subtype.val (ih ok)))
  | contract _ ih =>
    exact Subtype.ext (congrArg Tree.contract (congrArg Subtype.val (ih ok)))
  | @allR _ _ _ _ g _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.allR (g := g)) (congrArg Subtype.val (ih ok)))
  | @allL _ _ _ _ _ a _ t _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.allL (a := a) t) (congrArg Subtype.val (ih ok)))
  | @exR _ _ _ _ _ a t _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.exR (a := a) t) (congrArg Subtype.val (ih ok)))
  | @exL _ _ _ _ g _ c _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.exL (g := g) (c := c)) (congrArg Subtype.val (ih ok)))
  | @allPredR _ _ _ _ g _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.allPredR (g := g)) (congrArg Subtype.val (ih ok)))
  | @allPredL _ _ _ _ _ a _ value _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.allPredL (a := a) value) (congrArg Subtype.val (ih ok)))
  | @exPredR _ _ _ _ _ a value _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.exPredR (a := a) value) (congrArg Subtype.val (ih ok)))
  | @exPredL _ _ _ _ g _ c _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.exPredL (g := g) (c := c)) (congrArg Subtype.val (ih ok)))
  | @blockR _ _ _ _ _ bodies g _ _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.blockR (bodies := bodies) (g := g)) (congrArg Subtype.val (ih ok)))
  | @blockL _ _ _ _ _ bodies g c _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.blockL (bodies := bodies) (g := g) (c := c)) (congrArg Subtype.val (ih ok)))
  | @cutLeft _ _ _ _ _ _ _ _ _ other _ ih =>
    simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] at ok
    exact congrArg (fun t => join ready t (eliminate ready other ok.2))
      (ih ok.1)
  | @cutRight _ _ _ _ _ _ _ other _ _ _ ih =>
    simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] at ok
    exact congrArg (fun t => join ready (eliminate ready other ok.1) t)
      (ih ok.2)
  | @factR _ _ _ _ _ e _ _ _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (Tree.factR e) (congrArg Subtype.val (ih ok.2)))
  | @factL _ _ _ _ _ f _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.factL f) (congrArg Subtype.val (ih ok)))
  | @contractFact _ _ _ _ _ f _ _ _ ih =>
    exact Subtype.ext (congrArg (Tree.contractFact f) (congrArg Subtype.val (ih ok)))
  | @rewrite _ _ _ _ _ _ _ e _ _ _ ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Subtype.ext (congrArg (Tree.rewrite e) (congrArg Subtype.val (ih ok.2)))

variable {n m : Nat}

theorem Run.agreement (run : Run ready n q p) (ok : p.check = true) :
    eliminate ready q (run.check.trans ok) = eliminate ready p ok := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact (ih (step.check.trans ok)).trans (step.agreement ok)

/-- Equality of trees, including their evidence, at the end of any schedule. -/
theorem Run.result (run : Run ready n q p) (ok : p.check = true) (no : q.hasCut = false) :
    q = (full (eliminate ready p ok)).val := by
  rw [<- run.agreement ok]
  change q = ((eliminate ready q (run.check.trans ok)).val.reclassify .full)
  rw [eliminate_free _ _ _ no, Tree.reclassify_back]

/-- Every prefix extends to the same cut-free certificate. -/
theorem Run.finish (run : Run ready n q p) (ok : p.check = true) :
    Run ready q.cutCount (full (eliminate ready p ok)).val q := by
  have accepted := run.check.trans ok
  let .intro s suffix := completeRun ready q accepted
  have no := (Innermost.terminal_iff ready s (suffix.check.trans accepted)).mp
    ((suffix.terminal_iff accepted).mpr rfl)
  rw [<- run.agreement ok, <- suffix.result accepted no]
  exact suffix

theorem Run.confluent (left : Run ready n q p) (right : Run ready m r p)
    (ok : p.check = true) :
    Exists fun s => Run ready q.cutCount s q /\ Run ready r.cutCount s r :=
  .intro _ (.intro (left.finish ok) (right.finish ok))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost
