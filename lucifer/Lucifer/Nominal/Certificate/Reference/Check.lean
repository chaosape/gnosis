import Lucifer.Nominal.Certificate.Reference.Tree

namespace Lucifer.Nominal.Prefix.Certificate.Reference

/-- References are indices into the previously checked conclusions, newest
    first. A proof can mention an earlier theorem more than once. -/
structure Entry where
  rule : Rule
  premises : List Nat

def resolve (table : List Judgment) : List Nat -> Option (List Judgment)
  | [] => some []
  | i :: rest => do
    let premise <- table[i]?
    let tail <- resolve table rest
    pure (premise :: tail)

def Entry.check (e : Entry) (table : List Judgment) : Bool :=
  e.rule.allowed && decide (resolve table e.premises = some e.rule.premises)

/-- Checking starts with an empty table. Failed references or rule checks
    reject the whole certificate. The final entry states the claimed theorem. -/
def run : List Entry -> List Judgment -> Option (List Judgment)
  | [], table => some table
  | e :: es, table => if e.check table then run es (e.rule.conclusion :: table) else none

def checkReferences (es : List Entry) (claim : Judgment) : Bool :=
  match run es [] with
  | some (last :: _) => decide (last = claim)
  | _ => false

private theorem resolveSound {table : List Judgment}
    (known : forall s, List.Mem s table -> s.Provable)
    (indices : List Nat) {premises} (h : resolve table indices = some premises) :
    forall s, List.Mem s premises -> s.Provable := by
  induction indices generalizing premises with
  | nil => cases h; intro s hs; cases hs
  | cons i rest ih =>
    simp only [resolve] at h
    cases lookup : table[i]? with
    | none => simp only [lookup] at h; cases h
    | some s =>
      cases tail : resolve table rest with
      | none => simp only [lookup, tail] at h; cases h
      | some ss =>
        simp only [lookup, tail] at h
        change some (s :: ss) = some premises at h
        cases h
        intro t ht
        cases ht with
        | head => exact known _ (List.mem_of_getElem? lookup)
        | tail _ ht => exact ih tail _ ht

theorem runSound (es : List Entry) {table result}
    (known : forall s, List.Mem s table -> s.Provable)
    (h : run es table = some result) : forall s, List.Mem s result -> s.Provable := by
  induction es generalizing table with
  | nil => cases h; exact known
  | cons e es ih =>
    simp only [run] at h
    split at h
    . rename_i yes
      have checks : e.rule.allowed = true /\ resolve table e.premises = some e.rule.premises := by
        simpa only [Entry.check, Bool.and_eq_true, decide_eq_true_eq] using yes
      apply ih _ h
      intro s hs
      cases hs with
      | head => exact e.rule.sound checks.1 (resolveSound known _ checks.2)
      | tail _ hs => exact known _ hs
    . cases h

theorem referencesSound {es claim} (h : checkReferences es claim = true) :
    claim.Provable := by
  unfold checkReferences at h
  cases result : run es [] with
  | none => simp only [result, Bool.false_eq_true] at h
  | some table =>
    cases table with
    | nil => simp only [result, Bool.false_eq_true] at h
    | cons last rest =>
      simp only [result, decide_eq_true_eq] at h
      subst claim
      exact runSound es (table := []) (fun _ ht => nomatch ht) result _ (.head _)

/-- Soundness rejects every reference sequence for an underivable judgment,
    including sequences that try to hide the failure behind shared entries. -/
theorem rejectUnprovable (j : Judgment) (h : Not j.Provable) (es : List Entry) :
    checkReferences es j = false := by
  cases yes : checkReferences es j with
  | false => rfl
  | true => exact False.elim (h (referencesSound yes))

end Lucifer.Nominal.Prefix.Certificate.Reference
