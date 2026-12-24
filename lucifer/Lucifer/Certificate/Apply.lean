import Lucifer.Certificate.Complete

namespace Lucifer.Certificate

/-- Compose checked certificates on the displayed assumption. The new root
    retains both premise contexts and can itself be saved for later use. -/
def applyTheorem (producer consumer : Tree) : Option Tree :=
  match producer.conclusion, consumer.conclusion with
  | (G, A), (B :: D, C) =>
    if producer.check && consumer.check && decide (A = B) then
      some (.node (.cut G D A C) [producer,consumer])
    else none
  | _, _ => none

theorem applyTheoremAccepted {p q result} (h : applyTheorem p q = some result) :
    result.check = true := by
  unfold applyTheorem at h
  split at h
  . rename_i G A B D C pe qe
    split at h
    . rename_i ok
      have good : (p.check = true /\ q.check = true) /\ A = B := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using ok
      cases h
      simp only [Tree.check, Rule.allowed, List.map_cons, List.map_nil, pe, qe,
        good.2, Rule.premises, decide_true, List.all_cons, List.all_nil,
        good.1.1, good.1.2, Bool.true_and]
    . cases h
  . cases h

theorem applyTheoremSound {p q result} (h : applyTheorem p q = some result) :
    Provable result.conclusion.1 result.conclusion.2 :=
  result.sound (applyTheoremAccepted h)

end Lucifer.Certificate
