import Lucifer.FirstOrder.Certificate.Complete

namespace Lucifer.FirstOrder.Certificate

/-- Both claims include their variable contexts. A proof from a different
    eigenvariable scope must first be instantiated or raised explicitly. -/
def applyTheorem {H} (G D : Context H) (A C : Formula H) (producer consumer : Tree) : Option Tree :=
  if accepts producer (.mk H G A) && accepts consumer (.mk H (A :: D) C) then
    some (.node (.cut G D A C) [producer, consumer])
  else none

theorem applyTheoremAccepted {H} {G D : Context H} {A C p q result}
    (h : applyTheorem G D A C p q = some result) :
    accepts result (.mk H (G ++ D) C) = true := by
  unfold applyTheorem at h
  split at h
  . rename_i checks
    have both : accepts p (.mk H G A) = true /\ accepts q (.mk H (A :: D) C) = true := by
      simpa only [Bool.and_eq_true] using checks
    cases h
    exact nodeAccepted (.cut G D A C) [p,q] rfl (.cons both.1 (.cons both.2 .nil))
  . cases h

end Lucifer.FirstOrder.Certificate
