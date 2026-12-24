import Lucifer.FirstOrder.Certificate.Normalization.Normalize

namespace Lucifer.FirstOrder.Certificate.Normalization

/-- Fetch executable evidence at exactly the index used by the checker. -/
def Premises.lookup {table} (ps : Premises table) (i : Nat) {s}
    (h : table[i]? = some s) : Full s.assumptions s.conclusion :=
  match ps, i with
  | .nil, _ => by cases h
  | .cons p _, 0 => by cases h; exact p
  | .cons _ ps, i + 1 => ps.lookup i h

def resolveProofs {table} (ps : Premises table) (indices : List Nat) {ss}
    (h : resolve table indices = some ss) : Premises ss :=
  match indices with
  | [] => by cases h; exact .nil
  | i :: rest => by
    cases lookup : table[i]? with
    | none => simp only [resolve, lookup] at h; cases h
    | some s =>
      cases tail : resolve table rest with
      | none => simp only [resolve, lookup, tail] at h; cases h
      | some ss =>
        simp only [resolve, lookup, tail] at h
        change some (s :: ss) = some _ at h
        cases h
        exact .cons (ps.lookup i lookup) (resolveProofs ps rest tail)
termination_by structural indices

/-- Reconstruct every entry, preserving sharing of earlier checked evidence. -/
def runProofs (es : List Entry) {table result} (ps : Premises table)
    (h : run es table = some result) : Premises result :=
  match es with
  | [] => by cases h; exact ps
  | e :: es => by
    simp only [run] at h
    split at h
    . rename_i yes
      have checks : e.rule.allowed = true /\ resolve table e.premises = some e.rule.premises := by
        simpa only [Entry.check, Bool.and_eq_true, decide_eq_true_eq] using yes
      exact runProofs es (.cons (assemble e.rule checks.1 (resolveProofs ps _ checks.2)) ps) h
    . cases h
termination_by structural es

def reconstructReferences (es : List Entry) (claim : Sequent)
    (h : checkReferences es claim = true) : Full claim.assumptions claim.conclusion := by
  unfold checkReferences at h
  cases result : run es [] with
  | none => simp only [result] at h; cases h
  | some table =>
    cases table with
    | nil => simp only [result] at h; cases h
    | cons s ss =>
      simp only [result, decide_eq_true_eq] at h
      subst claim
      exact (runProofs es .nil result).lookup 0 rfl

/-- Normalize a reference certificate directly, without treating shared proof
    evidence as a license to share linear assumptions. Output is a finite tree. -/
def normalizeReferences (es : List Entry) (claim : Sequent) : Option Tree :=
  if h : checkReferences es claim = true then
    some (cutElimination (reconstructReferences es claim h)).toTree
  else none

theorem normalizeReferencesCorrect {es claim t} (h : normalizeReferences es claim = some t) :
    accepts t claim = true /\ t.hasCut = false := by
  unfold normalizeReferences at h
  split at h
  . cases h
    exact .intro (Proof.toTreeAccepted _) (Proof.toTreeCutFree _)
  . cases h

theorem normalizeReferencesSucceeds_iff (es : List Entry) (claim : Sequent) :
    (normalizeReferences es claim).isSome = true <-> checkReferences es claim = true := by
  unfold normalizeReferences
  split <;> simp_all

theorem normalizeReferencesRejects_iff (es : List Entry) (claim : Sequent) :
    normalizeReferences es claim = none <-> checkReferences es claim = false := by
  unfold normalizeReferences
  split <;> simp_all

theorem normalizeReferencesComplete {es claim} (h : checkReferences es claim = true) :
    Exists fun t => normalizeReferences es claim = some t /\
      accepts t claim = true /\ t.hasCut = false := by
  refine .intro (cutElimination (reconstructReferences es claim h)).toTree (.intro ?_ ?_)
  . simp only [normalizeReferences, h, dite_true]
  . exact .intro (Proof.toTreeAccepted _) (Proof.toTreeCutFree _)

theorem normalizeReferencesExport {es claim t} (h : normalizeReferences es claim = some t) :
    checkReferences t.entries claim = true /\ t.entries.any (fun e => e.rule.isCut) = false :=
  .intro (linearizeAccepted (normalizeReferencesCorrect h).1)
    (t.entriesHasCut.trans (normalizeReferencesCorrect h).2)

end Lucifer.FirstOrder.Certificate.Normalization
