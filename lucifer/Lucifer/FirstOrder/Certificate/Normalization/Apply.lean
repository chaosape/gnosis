import Lucifer.FirstOrder.Certificate.Normalization.Normalize

namespace Lucifer.FirstOrder.Certificate.Normalization

/-- Apply a saved theorem to a displayed linear assumption and immediately
    eliminate the composition cut. Both input claims are checked explicitly. -/
def applyNormalized {H} (producer consumer : Tree) (G D : Context H) (A C : Formula H) : Option Tree :=
  normalize (.node (.cut G D A C) [producer,consumer]) (.mk _ (G ++ D) C)

theorem applyNormalizedCorrect {H} {G D : Context H} {A C p q result}
    (h : applyNormalized p q G D A C = some result) :
    accepts result (.mk _ (G ++ D) C) = true /\ result.hasCut = false :=
  normalizeCorrect h

theorem applyNormalizedSucceeds_iff {H} (p q : Tree) (G D : Context H) (A C : Formula H) :
    (applyNormalized p q G D A C).isSome = true <->
      accepts p (.mk _ G A) = true /\ accepts q (.mk _ (A :: D) C) = true := by
  rw [applyNormalized, normalizeSucceeds_iff]
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Tree.conclusion, Tree.check, Rule.conclusion, Rule.allowed,
    Rule.premises, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true, true_and]
  constructor
  . intro h
    exact .intro (.intro h.1.1 h.2.1) (.intro h.1.2 h.2.2)
  . intro h
    exact .intro (.intro h.1.1 h.2.1) (.intro h.1.2 h.2.2)

end Lucifer.FirstOrder.Certificate.Normalization
