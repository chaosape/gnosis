import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CutEvaluation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Identity elimination follows evaluation of the premise. -/
theorem Tree.sweepCutRightIdentity {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (no : p.hasCut = false) :
    (Tree.cut p .id).sweep.val = (List.append_nil g).symm.rec p := by
  have inactive : Not (p.hasCut = true) := by rw [no]; exact Bool.noConfusion
  rw [Tree.sweep, dite_eq_right inactive]
  cases p <;> first | rfl | exact Tree.consumerIdentity _

theorem Tree.sweepCutLeftIdentity {P G} {h : History S N P G} {g a c}
    (p : Tree .full h (a :: g) c) (no : p.hasCut = false) :
    (Tree.cut .id p).sweep.val = p := by
  simp only [Tree.sweep, Tree.hasCut, no, Bool.false_eq_true, dite_false]

private theorem terminatesCast {P G} {h : History S N P G} {g d c}
    (eq : g = d) (p : Tree .full h g c) :
    Terminates (Eq.ndrec (motive := fun ctx => Tree .full h ctx c) p eq) <-> Terminates p := by
  cases eq
  rfl

/-- Identity testing reflects termination of the input data, not just
    existence of some unrelated cut-free proof of its sequent. -/
theorem terminatesCutRightIdentity_iff {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) : Terminates (Tree.cut p .id) <-> Terminates p := by
  refine .intro (cutProducerTerminates p .id) ?_
  intro finite
  have acc := terminatesAccessible p finite
  clear finite
  induction acc with
  | intro p next ih =>
    cases active : p.hasCut with
    | true =>
      exact (cutLeftTerminates_iff p .id).mp (ih p.sweep.val (.intro active rfl))
    | false =>
      apply (nextTerminates_iff (p := Tree.cut p .id) (.intro rfl rfl)).mp
      rw [p.sweepCutRightIdentity active]
      exact (terminatesCast (List.append_nil _).symm p).mpr (terminatesOfCutFree p active)

theorem terminatesCutLeftIdentity_iff {P G} {h : History S N P G} {g a c}
    (p : Tree .full h (a :: g) c) : Terminates (Tree.cut .id p) <-> Terminates p := by
  refine .intro (cutConsumerTerminates .id p) ?_
  intro finite
  have acc := terminatesAccessible p finite
  clear finite
  induction acc with
  | intro p next ih =>
    cases active : p.hasCut with
    | true =>
      exact (nextTerminates_iff (Tree.cutRightStep .id p rfl active)).mp
        (ih p.sweep.val (.intro active rfl))
    | false =>
      exact (nextTerminates_iff (p := Tree.cut .id p)
        (.intro rfl (p.sweepCutLeftIdentity active).symm)).mp (terminatesOfCutFree p active)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
