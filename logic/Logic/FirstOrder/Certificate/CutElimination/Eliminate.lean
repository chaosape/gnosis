import Logic.FirstOrder.Certificate.CutElimination.Cut
import Logic.FirstOrder.Certificate.CutElimination.Export
import Logic.FirstOrder.Certificate.CutElimination.Reconstruct
import Logic.FirstOrder.Certificate.Linearize

namespace Logic.FirstOrder.Certificate.CutElimination

/-- Preserve already cut-free input verbatim. Otherwise execute Gentzen
    reduction on reconstructed evidence and export its cut-free result. -/
def eliminateCuts (t : Tree) (claim : Sequent) (h : accepts t claim = true) : Tree :=
  if t.hasCut then (cutElimination (reconstructAccepted t claim h)).toTree else t

theorem eliminateCutsAccepted (t : Tree) (claim : Sequent) (h : accepts t claim = true) :
    accepts (eliminateCuts t claim h) claim = true := by
  unfold eliminateCuts
  split
  . exact Proof.toTreeAccepted _
  . exact h

theorem eliminateCutsCutFree (t : Tree) (claim : Sequent) (h : accepts t claim = true) :
    (eliminateCuts t claim h).hasCut = false := by
  unfold eliminateCuts
  split
  . exact Proof.toTreeCutFree _
  . rename_i no
    exact Bool.eq_false_iff.mpr no

/-- Total on untrusted finite input. Invalid input rejects before reduction;
    every accepted certificate produces a cut-free certificate of the claim. -/
def tryEliminateCuts (t : Tree) (claim : Sequent) : Option Tree :=
  if h : accepts t claim = true then some (eliminateCuts t claim h) else none

theorem tryEliminateCutsCorrect {t claim u} (h : tryEliminateCuts t claim = some u) :
    accepts u claim = true /\ u.hasCut = false := by
  unfold tryEliminateCuts at h
  split at h
  . cases h
    exact .intro (eliminateCutsAccepted _ _ _) (eliminateCutsCutFree _ _ _)
  . cases h

theorem tryEliminateCutsSucceeds_iff (t : Tree) (claim : Sequent) :
    (tryEliminateCuts t claim).isSome = true <-> accepts t claim = true := by
  unfold tryEliminateCuts
  split <;> simp_all

theorem tryEliminateCutsRejects_iff (t : Tree) (claim : Sequent) :
    tryEliminateCuts t claim = none <-> accepts t claim = false := by
  unfold tryEliminateCuts
  split <;> simp_all

theorem tryEliminateCutsComplete {t claim} (h : accepts t claim = true) :
    Exists fun u => tryEliminateCuts t claim = some u /\ accepts u claim = true /\ u.hasCut = false := by
  refine .intro (eliminateCuts t claim h) (.intro ?_ ?_)
  . simp only [tryEliminateCuts, h, dite_true]
  . exact .intro (eliminateCutsAccepted _ _ _) (eliminateCutsCutFree _ _ _)

theorem tryEliminateCutsOfCutFree {t claim} (h : accepts t claim = true) (free : t.hasCut = false) :
    tryEliminateCuts t claim = some t := by
  simp only [tryEliminateCuts, h, dite_true, eliminateCuts, free, Bool.false_eq_true, ite_false]

theorem tryEliminateCutsIdempotent {t claim u} (h : tryEliminateCuts t claim = some u) :
    tryEliminateCuts u claim = some u :=
  tryEliminateCutsOfCutFree (tryEliminateCutsCorrect h).1 (tryEliminateCutsCorrect h).2

/-- The output can be checked using the existing backward-reference interface. -/
theorem cutFreeReferences {t claim u} (h : tryEliminateCuts t claim = some u) :
    checkReferences u.entries claim = true /\ u.entries.any (fun e => e.rule.isCut) = false :=
  .intro (linearizeAccepted (tryEliminateCutsCorrect h).1) (u.entriesHasCut.trans (tryEliminateCutsCorrect h).2)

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

end Logic.FirstOrder.Certificate.CutElimination
