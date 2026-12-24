import Lucifer.FirstOrder.Certificate.References
import Lucifer.FirstOrder.Certificate.Complete

namespace Lucifer.FirstOrder.Certificate

/-- A child's root is followed by all entries emitted for its later siblings.
    Indices address the final table newest first, so that suffix is its offset. -/
def offsets : List Nat -> List Nat
  | [] => []
  | _ :: ns => ns.sum :: offsets ns

/-- Postorder emission keeps each premise before the rule that uses it.
    This exports a tree without attempting to merge repeated subproofs. -/
def Tree.entries : Tree -> List Entry
  | @Tree.node H r cs => cs.flatMap (fun c => c.entries) ++
      [.mk H r (offsets (cs.map (fun c => c.entries.length)))]

def outputs (es : List Entry) : List Sequent :=
  (es.map (fun e => e.rule.conclusion)).reverse

private theorem outputsAppend (xs ys : List Entry) :
    outputs (xs ++ ys) = outputs ys ++ outputs xs := by
  simp only [outputs, List.map_append, List.reverse_append]

private theorem outputsLength (es : List Entry) : (outputs es).length = es.length := by
  simp only [outputs, List.length_reverse, List.length_map]

private theorem outputsHead (t : Tree) (table : List Sequent) :
    (outputs t.entries ++ table)[0]? = some t.conclusion := by
  cases t with
  | @node H r cs => simp [Tree.entries, outputs, Tree.conclusion]

private theorem runAppend (xs ys : List Entry) (table : List Sequent) :
    run (xs ++ ys) table = (run xs table).bind (run ys) := by
  induction xs generalizing table with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, run]
    split <;> simp_all

/-- Emission is valid in any older table. The compiler never depends on an
    earlier table entry; every index addresses a subtree it just emitted. -/
theorem Tree.entriesRun (t : Tree) (table : List Sequent) (h : t.check = true) :
    run t.entries table = some (outputs t.entries ++ table) := by
  induction t using Tree.rec
    (motive_2 := fun cs => forall table, cs.all Tree.check = true ->
      run (cs.flatMap Tree.entries) table = some (outputs (cs.flatMap Tree.entries) ++ table) /\
      resolve (outputs (cs.flatMap Tree.entries) ++ table)
        (offsets (cs.map (fun c => c.entries.length))) = some (cs.map Tree.conclusion))
    generalizing table with
  | @node H r cs ih =>
    have checks : (r.allowed = true /\ cs.map Tree.conclusion = r.premises) /\
        cs.all Tree.check = true := by
      simpa only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] using h
    have children := ih table checks.2
    have allowed : (Entry.mk H r (offsets (cs.map (fun c => c.entries.length)))).check
        (outputs (cs.flatMap Tree.entries) ++ table) = true := by
      simp only [Entry.check, checks.1.1, children.2, checks.1.2, decide_true, Bool.true_and]
    rw [Tree.entries, runAppend, children.1]
    simp only [Option.bind_some, run, allowed, ite_true]
    rw [outputsAppend]
    rfl
  | nil =>
    exact .intro rfl rfl
  | cons c cs ih jh =>
    rename_i table h
    have checks : c.check = true /\ cs.all Tree.check = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using h
    have first := ih table checks.1
    have rest := jh (outputs c.entries ++ table) checks.2
    constructor
    . simp only [List.flatMap_cons, runAppend, first, Option.bind_some, rest.1,
        outputsAppend, List.append_assoc]
    . have lookup : (outputs (cs.flatMap Tree.entries) ++ (outputs c.entries ++ table))[(cs.map (fun c => c.entries.length)).sum]? = some c.conclusion := by
        rw [<- List.length_flatMap, <- outputsLength (cs.flatMap Tree.entries)]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        exact outputsHead c table
      simp only [List.flatMap_cons, outputsAppend, List.append_assoc, List.map_cons,
        offsets, resolve, lookup, rest.2]
      rfl

/-- Export introduces no cut rules and removes none. -/
theorem Tree.entriesHasCut (t : Tree) :
    t.entries.any (fun e => e.rule.isCut) = t.hasCut := by
  induction t using Tree.rec
    (motive_2 := fun cs => (cs.flatMap Tree.entries).any (fun e => e.rule.isCut) =
      cs.any Tree.hasCut) with
  | @node H r cs ih =>
    simp only [Tree.entries, List.any_append, ih, List.any_cons, List.any_nil,
      Bool.false_or, Tree.hasCut, Bool.or_comm]
  | nil => rfl
  | cons c cs ih jh =>
    simp only [List.flatMap_cons, List.any_append, List.any_cons, ih, jh]

/-- Every accepted tree can be exported to an accepted reference sequence. -/
theorem linearizeAccepted {t claim} (h : accepts t claim = true) :
    checkReferences t.entries claim = true := by
  have checks : t.conclusion = claim /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have execution := t.entriesRun [] checks.2
  have head := outputsHead t []
  unfold checkReferences
  rw [execution]
  cases eq : outputs t.entries ++ [] with
  | nil => simp only [eq, List.getElem?_nil] at head; contradiction
  | cons s ss =>
    simp only [eq, List.getElem?_cons_zero, Option.some.injEq] at head
    simp only [head, checks.1, decide_true]

theorem referencesComplete {m H G A} (p : Derives m (G := H) G A) :
    Exists fun es => checkReferences es (.mk H G A) = true :=
  (complete p).elim (fun t h => .intro t.entries (linearizeAccepted h))

theorem existsCutFreeReferences {H G A} (p : Provable (G := H) G A) :
    Exists fun es => checkReferences es (.mk H G A) = true /\
      es.any (fun e => e.rule.isCut) = false := by
  let .intro t ht := existsCutFreeCertificate p
  exact .intro t.entries (.intro (linearizeAccepted ht.1) (t.entriesHasCut.trans ht.2))

theorem existsReferences_iff {H G A} :
    (Exists fun es => checkReferences es (.mk H G A) = true) <-> Provable G A :=
  .intro (fun h => h.elim (fun _ yes => referencesSound yes)) referencesComplete

end Lucifer.FirstOrder.Certificate
