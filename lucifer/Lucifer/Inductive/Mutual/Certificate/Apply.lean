import Lucifer.Inductive.Mutual.Certificate.Complete

namespace Lucifer.Mutual.Certificate

def applyTheorem {G d} {f : Family (G := G) d} {s}
    (V D : Context) (A C : Formula) (producer consumer : Tree f s) : Option (Tree f s) :=
  if accepts producer (V,A) && accepts consumer (A :: D,C) then
    some (.cut V D A C producer consumer)
  else none

theorem applyTheoremAccepted {G d} {f : Family (G := G) d} {s V D A C p q result}
    (h : applyTheorem (f := f) (s := s) V D A C p q = some result) :
    accepts result (V ++ D,C) = true := by
  unfold applyTheorem at h
  split at h
  . rename_i checks
    have both : accepts p (V,A) = true /\ accepts q (A :: D,C) = true := by
      simpa only [Bool.and_eq_true] using checks
    cases h
    exact cutAccepted both.1 both.2
  . cases h

end Lucifer.Mutual.Certificate
