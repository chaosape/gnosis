import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private theorem sweepWithLeft {g d a b c} (p : Tree .full h g a) (q : Tree .full h g b)
    (r : Tree .full h (a :: d) c) (hp : p.hasCut = false) (hq : q.hasCut = false)
    (hr : r.hasCut = false) :
    (Tree.cut (.withR p q) (.withL1 r)).sweep.val = .cut p r := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, hr, Bool.or_self, Bool.false_eq_true, dite_false]
  rfl

/-- The unused conjunct must terminate because the actual strategy evaluates
    both producer premises before eliminating the conjunction. -/
theorem withLeftTerminates {g d a b c} (p : Tree .full h g a) (q : Tree .full h g b)
    (r : Tree .full h (a :: d) c) (other : Terminates q) (selected : Terminates (.cut p r)) :
    Terminates (.cut (.withR p q) (.withL1 r)) := by
  have hp := cutProducerTerminates p r selected
  have hr := cutConsumerTerminates p r selected
  let .intro n producerDone := BinarySweep.withR.terminates p q hp other
  let .intro m consumerDone := hr
  rw [BinarySweep.withR.reduce, BinarySweep.withR.hasCut] at producerDone
  have pieces := Bool.or_eq_false_iff.mp producerDone
  have reduced := (cutReduceLeftTerminates_iff p r n).mpr selected
  have reduct := (cutReduceRightTerminates_iff (p.reduce n).val r m
    (terminatesOfCutFree _ pieces.1)).mpr reduced
  apply (cutReduceLeftTerminates_iff (.withR p q) (.withL1 r) n).mp
  rw [show ((Tree.withR p q).reduce n).val = .withR (p.reduce n).val (q.reduce n).val from
    BinarySweep.withR.reduce p q n]
  apply (cutReduceRightTerminates_iff _ (.withL1 r) m
    (terminatesOfCutFree (.withR (p.reduce n).val (q.reduce n).val) producerDone)).mp
  rw [show ((Tree.withL1 (B := b) r).reduce m).val = .withL1 (r.reduce m).val from
    UnarySweep.withL1.reduce r m]
  apply (nextTerminates_iff (p := .cut (.withR (p.reduce n).val (q.reduce n).val)
    (.withL1 (r.reduce m).val)) (.intro rfl rfl)).mp
  rw [sweepWithLeft _ _ _ pieces.1 pieces.2 consumerDone]
  exact reduct

private theorem sweepWithRight {g d a b c} (p : Tree .full h g a) (q : Tree .full h g b)
    (r : Tree .full h (b :: d) c) (hp : p.hasCut = false) (hq : q.hasCut = false)
    (hr : r.hasCut = false) :
    (Tree.cut (.withR p q) (.withL2 r)).sweep.val = .cut q r := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, hr, Bool.or_self, Bool.false_eq_true, dite_false]
  rfl

/-- The unused conjunct must terminate because the actual strategy evaluates
    both producer premises before eliminating the conjunction. -/
theorem withRightTerminates {g d a b c} (p : Tree .full h g a) (q : Tree .full h g b)
    (r : Tree .full h (b :: d) c) (other : Terminates p) (selected : Terminates (.cut q r)) :
    Terminates (.cut (.withR p q) (.withL2 r)) := by
  have hp := cutProducerTerminates q r selected
  have hr := cutConsumerTerminates q r selected
  let .intro n producerDone := BinarySweep.withR.terminates p q other hp
  let .intro m consumerDone := hr
  rw [BinarySweep.withR.reduce, BinarySweep.withR.hasCut] at producerDone
  have pieces := Bool.or_eq_false_iff.mp producerDone
  have reduced := (cutReduceLeftTerminates_iff q r n).mpr selected
  have reduct := (cutReduceRightTerminates_iff (q.reduce n).val r m
    (terminatesOfCutFree _ pieces.2)).mpr reduced
  apply (cutReduceLeftTerminates_iff (.withR p q) (.withL2 r) n).mp
  rw [show ((Tree.withR p q).reduce n).val = .withR (p.reduce n).val (q.reduce n).val from
    BinarySweep.withR.reduce p q n]
  apply (cutReduceRightTerminates_iff _ (.withL2 r) m
    (terminatesOfCutFree (.withR (p.reduce n).val (q.reduce n).val) producerDone)).mp
  rw [show ((Tree.withL2 (A := a) r).reduce m).val = .withL2 (r.reduce m).val from
    UnarySweep.withL2.reduce r m]
  apply (nextTerminates_iff (p := .cut (.withR (p.reduce n).val (q.reduce n).val)
    (.withL2 (r.reduce m).val)) (.intro rfl rfl)).mp
  rw [sweepWithRight _ _ _ pieces.1 pieces.2 consumerDone]
  exact reduct

private theorem sweepPlusLeft {g d a b c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (r : Tree .full h (b :: d) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) (hr : r.hasCut = false) :
    (Tree.cut (.plusR1 p) (.plusL q r)).sweep.val = .cut p q := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, hr, Bool.or_self, Bool.false_eq_true, dite_false]
  rfl

/-- Both case branches are evaluated before a disjunction's principal cut. -/
theorem plusLeftTerminates {g d a b c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (r : Tree .full h (b :: d) c)
    (other : Terminates r) (selected : Terminates (.cut p q)) :
    Terminates (.cut (.plusR1 p) (.plusL q r)) := by
  have hp := cutProducerTerminates p q selected
  have hq := cutConsumerTerminates p q selected
  let .intro n producerDone := hp
  let .intro m consumerDone := BinarySweep.plusL.terminates q r hq other
  rw [BinarySweep.plusL.reduce, BinarySweep.plusL.hasCut] at consumerDone
  have pieces := Bool.or_eq_false_iff.mp consumerDone
  have reduced := (cutReduceLeftTerminates_iff p q n).mpr selected
  have reduct := (cutReduceRightTerminates_iff (p.reduce n).val q m
    (terminatesOfCutFree _ producerDone)).mpr reduced
  apply (cutReduceLeftTerminates_iff (.plusR1 p) (.plusL q r) n).mp
  rw [show ((Tree.plusR1 (B := b) p).reduce n).val = .plusR1 (p.reduce n).val from
    UnarySweep.plusR1.reduce p n]
  apply (cutReduceRightTerminates_iff _ (.plusL q r) m
    (terminatesOfCutFree (.plusR1 (B := b) (p.reduce n).val) producerDone)).mp
  rw [show ((Tree.plusL q r).reduce m).val = .plusL (q.reduce m).val (r.reduce m).val from
    BinarySweep.plusL.reduce q r m]
  apply (nextTerminates_iff (p := .cut (.plusR1 (p.reduce n).val)
    (.plusL (q.reduce m).val (r.reduce m).val)) (.intro rfl rfl)).mp
  rw [sweepPlusLeft _ _ _ producerDone pieces.1 pieces.2]
  exact reduct

private theorem sweepPlusRight {g d a b c} (p : Tree .full h g b)
    (q : Tree .full h (a :: d) c) (r : Tree .full h (b :: d) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) (hr : r.hasCut = false) :
    (Tree.cut (.plusR2 p) (.plusL q r)).sweep.val = .cut p r := by
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, hr, Bool.or_self, Bool.false_eq_true, dite_false]
  rfl

/-- Both case branches are evaluated before a disjunction's principal cut. -/
theorem plusRightTerminates {g d a b c} (p : Tree .full h g b)
    (q : Tree .full h (a :: d) c) (r : Tree .full h (b :: d) c)
    (other : Terminates q) (selected : Terminates (.cut p r)) :
    Terminates (.cut (.plusR2 p) (.plusL q r)) := by
  have hp := cutProducerTerminates p r selected
  have hq := cutConsumerTerminates p r selected
  let .intro n producerDone := hp
  let .intro m consumerDone := BinarySweep.plusL.terminates q r other hq
  rw [BinarySweep.plusL.reduce, BinarySweep.plusL.hasCut] at consumerDone
  have pieces := Bool.or_eq_false_iff.mp consumerDone
  have reduced := (cutReduceLeftTerminates_iff p r n).mpr selected
  have reduct := (cutReduceRightTerminates_iff (p.reduce n).val r m
    (terminatesOfCutFree _ producerDone)).mpr reduced
  apply (cutReduceLeftTerminates_iff (.plusR2 p) (.plusL q r) n).mp
  rw [show ((Tree.plusR2 (A := a) p).reduce n).val = .plusR2 (p.reduce n).val from
    UnarySweep.plusR2.reduce p n]
  apply (cutReduceRightTerminates_iff _ (.plusL q r) m
    (terminatesOfCutFree (.plusR2 (A := a) (p.reduce n).val) producerDone)).mp
  rw [show ((Tree.plusL q r).reduce m).val = .plusL (q.reduce m).val (r.reduce m).val from
    BinarySweep.plusL.reduce q r m]
  apply (nextTerminates_iff (p := .cut (.plusR2 (p.reduce n).val)
    (.plusL (q.reduce m).val (r.reduce m).val)) (.intro rfl rfl)).mp
  rw [sweepPlusRight _ _ _ producerDone pieces.1 pieces.2]
  exact reduct

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
