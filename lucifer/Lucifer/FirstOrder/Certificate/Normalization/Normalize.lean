import Lucifer.FirstOrder.Certificate.Normalization.Cut
import Lucifer.FirstOrder.Certificate.Normalization.Export
import Lucifer.FirstOrder.Certificate.Normalization.Reconstruct
import Lucifer.FirstOrder.Certificate.Linearize

namespace Lucifer.FirstOrder.Certificate.Normalization

/-- Preserve already cut-free input verbatim. Otherwise execute Gentzen
    reduction on reconstructed evidence and export its cut-free result. -/
def normalizeChecked (t : Tree) (claim : Sequent) (h : accepts t claim = true) : Tree :=
  if t.hasCut then (cutElimination (reconstructAccepted t claim h)).toTree else t

theorem normalizeCheckedAccepted (t : Tree) (claim : Sequent) (h : accepts t claim = true) :
    accepts (normalizeChecked t claim h) claim = true := by
  unfold normalizeChecked
  split
  . exact Proof.toTreeAccepted _
  . exact h

theorem normalizeCheckedCutFree (t : Tree) (claim : Sequent) (h : accepts t claim = true) :
    (normalizeChecked t claim h).hasCut = false := by
  unfold normalizeChecked
  split
  . exact Proof.toTreeCutFree _
  . rename_i no
    exact Bool.eq_false_iff.mpr no

/-- Total on untrusted finite input. Invalid input rejects before reduction;
    every accepted certificate produces a cut-free certificate of the claim. -/
def normalize (t : Tree) (claim : Sequent) : Option Tree :=
  if h : accepts t claim = true then some (normalizeChecked t claim h) else none

theorem normalizeCorrect {t claim u} (h : normalize t claim = some u) :
    accepts u claim = true /\ u.hasCut = false := by
  unfold normalize at h
  split at h
  . cases h
    exact .intro (normalizeCheckedAccepted _ _ _) (normalizeCheckedCutFree _ _ _)
  . cases h

theorem normalizeSucceeds_iff (t : Tree) (claim : Sequent) :
    (normalize t claim).isSome = true <-> accepts t claim = true := by
  unfold normalize
  split <;> simp_all

theorem normalizeRejects_iff (t : Tree) (claim : Sequent) :
    normalize t claim = none <-> accepts t claim = false := by
  unfold normalize
  split <;> simp_all

theorem normalizeComplete {t claim} (h : accepts t claim = true) :
    Exists fun u => normalize t claim = some u /\ accepts u claim = true /\ u.hasCut = false := by
  refine .intro (normalizeChecked t claim h) (.intro ?_ ?_)
  . simp only [normalize, h, dite_true]
  . exact .intro (normalizeCheckedAccepted _ _ _) (normalizeCheckedCutFree _ _ _)

theorem normalizeOfCutFree {t claim} (h : accepts t claim = true) (free : t.hasCut = false) :
    normalize t claim = some t := by
  simp only [normalize, h, dite_true, normalizeChecked, free, Bool.false_eq_true, ite_false]

theorem normalizeIdempotent {t claim u} (h : normalize t claim = some u) :
    normalize u claim = some u :=
  normalizeOfCutFree (normalizeCorrect h).1 (normalizeCorrect h).2

/-- The output can be checked using the existing backward-reference interface. -/
theorem normalizedReferences {t claim u} (h : normalize t claim = some u) :
    checkReferences u.entries claim = true /\ u.entries.any (fun e => e.rule.isCut) = false :=
  .intro (linearizeAccepted (normalizeCorrect h).1) (u.entriesHasCut.trans (normalizeCorrect h).2)

/-- Executable evidence proves exactly the original judgment, not a stronger
    replacement calculus. This equivalence is in Prop, not proof extraction. -/
theorem fullEvidence_iff {H} {G : Context H} {A : Formula H} : Nonempty (Full G A) <-> FirstOrder.Provable G A := by
  constructor
  . intro h
    exact h.elim Proof.derivation
  . intro h
    let .intro t accepted := Certificate.complete h
    exact .intro (reconstructAccepted t (.mk _ G A) accepted)

theorem freeEvidence_iff {H} {G : Context H} {A : Formula H} : Nonempty (Free G A) <-> FirstOrder.Provable G A := by
  constructor
  . intro h
    exact h.elim (fun p => Certificate.sound p.toTreeAccepted)
  . intro h
    exact ((fullEvidence_iff).mpr h).elim (fun p => .intro (cutElimination p))

end Lucifer.FirstOrder.Certificate.Normalization
