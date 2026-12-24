import Lucifer.Nominal.Certificate.Reference.Linearize

namespace Lucifer.Nominal.Prefix.Certificate.Reference
open FirstOrder

private theorem resolveExtend {table premises} (extra : List Judgment) (indices : List Nat)
    (h : resolve table indices = some premises) : resolve (table ++ extra) indices = some premises := by
  induction indices generalizing premises with
  | nil => exact h
  | cons i rest ih =>
    simp only [resolve] at h
    cases lookup : table[i]? with
    | none => simp only [lookup] at h; cases h
    | some j =>
      have bound := (List.getElem?_eq_some_iff.mp lookup).1
      cases tail : resolve table rest with
      | none => simp only [lookup, tail] at h; cases h
      | some js =>
        simp only [lookup, tail] at h
        change some (j :: js) = some premises at h
        cases h
        simp only [resolve, List.getElem?_append_left bound, lookup, ih tail]
        rfl

theorem Entry.checkExtend (e : Entry) (table extra : List Judgment) (h : e.check table = true) :
    e.check (table ++ extra) = true := by
  simp only [Entry.check, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Entry.check, h.1, resolveExtend extra e.premises h.2, decide_true, Bool.and_self]

/-- Appending older evidence does not change any successful backward lookup. -/
theorem runExtend (es : List Entry) {table result} (extra : List Judgment)
    (h : run es table = some result) : run es (table ++ extra) = some (result ++ extra) := by
  induction es generalizing table with
  | nil => cases h; rfl
  | cons e es ih =>
    simp only [run] at h
    split at h
    . rename_i yes
      simp only [run, e.checkExtend table extra yes, ite_true]
      exact ih h
    . cases h

theorem runAppendEq (xs ys : List Entry) (table : List Judgment) :
    run (xs ++ ys) table = (run xs table).bind (run ys) := by
  induction xs generalizing table with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, run]
    split <;> simp_all

theorem runOutputs (es : List Entry) {table result} (h : run es table = some result) :
    result = outputs es ++ table := by
  induction es generalizing table with
  | nil => cases h; rfl
  | cons e es ih =>
    simp only [run] at h
    split at h
    . simpa [outputs, List.append_assoc] using ih h
    . cases h

private theorem outputsSize (es : List Entry) : (outputs es).length = es.length := by
  simp [outputs]

theorem acceptedRun {es j} (h : checkReferences es j = true) :
    run es [] = some (outputs es) /\ (outputs es)[0]? = some j := by
  unfold checkReferences at h
  cases eq : run es [] with
  | none => simp only [eq] at h; cases h
  | some table =>
    have result : table = outputs es := by simpa only [List.append_nil] using runOutputs es eq
    cases table with
    | nil => simp only [eq] at h; cases h
    | cons last rest =>
      simp only [eq, decide_eq_true_eq] at h
      subst j
      exact .intro (by simp only [<- result]) (by rw [<- result]; rfl)

/-- Two independently checked tables retain their relative addresses. The
    final rule refers to their roots, not to reconstructed proof trees. -/
def link (r : Rule) (left right : List Entry) : List Entry :=
  left ++ right ++ [.mk r [right.length,0]]

theorem linkAccepted {left right L R} (r : Rule)
    (hl : checkReferences left L = true) (hr : checkReferences right R = true)
    (allowed : r.allowed = true) (premises : r.premises = [L,R]) :
    checkReferences (link r left right) r.conclusion = true := by
  have lp := acceptedRun hl
  have rp := acceptedRun hr
  have rightRun := runExtend right (outputs left) rp.1
  simp only [List.nil_append] at rightRun
  have lookupL : (outputs right ++ outputs left)[right.length]? = some L := by
    rw [<- outputsSize right, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact lp.2
  have lookupR : (outputs right ++ outputs left)[0]? = some R := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp rp.2).1]
    exact rp.2
  have finalCheck : (Entry.mk r [right.length,0]).check (outputs right ++ outputs left) = true := by
    simp [Entry.check, allowed, resolve, lookupL, lookupR, premises]
  unfold checkReferences link
  rw [runAppendEq, runAppendEq, lp.1]
  simp only [Option.bind_some, rightRun, run, finalCheck, ite_true, decide_true]

def application {k G} (g : History k G) (V D : FirstOrder.Context G) (A B : Goal k G)
    (producer consumer : List Entry) : List Entry := link (.apply g V D A B) producer consumer

theorem applicationAccepted {k G} (g : History k G) (V D : FirstOrder.Context G) (A B : Goal k G)
    {producer consumer} (hp : checkReferences producer (.goal g (V,A)) = true)
    (hq : checkReferences consumer (.use g (A,D,B)) = true) :
    checkReferences (application g V D A B producer consumer) (.goal g (V ++ D,B)) = true :=
  linkAccepted _ hp hq rfl rfl

def composition {k G} (g : History k G) (A B C : Goal k G) (V D : FirstOrder.Context G)
    (producer consumer : List Entry) : List Entry := link (.useCut g A B C V D) producer consumer

theorem compositionAccepted {k G} (g : History k G) (A B C : Goal k G) (V D : FirstOrder.Context G)
    {producer consumer} (hp : checkReferences producer (.use g (A,V,B)) = true)
    (hq : checkReferences consumer (.use g (B,D,C)) = true) :
    checkReferences (composition g A B C V D producer consumer) (.use g (A,V ++ D,C)) = true :=
  linkAccepted _ hp hq rfl rfl

def instantiation {k G H} {g : History k G} {h : History k H}
    (m : History.Map g h) (c : Claim k G) (proof : List Entry) : List Entry :=
  proof ++ [.mk (.instantiate m c) [0]]

theorem instantiationAccepted {k G H} {g : History k G} {h : History k H}
    (m : History.Map g h) (c : Claim k G) {proof}
    (hp : checkReferences proof (.goal g c) = true) :
    checkReferences (instantiation m c proof) (.goal h (substituteClaim m.terms c)) = true := by
  have checked := acceptedRun hp
  have finalCheck : (Entry.mk (.instantiate m c) [0]).check (outputs proof) = true := by
    simp [Entry.check, Rule.allowed, Rule.premises, resolve, checked.2]
  unfold checkReferences instantiation
  rw [runAppendEq, checked.1]
  simp only [Option.bind_some, run, finalCheck, ite_true, Rule.conclusion, decide_true]

end Lucifer.Nominal.Prefix.Certificate.Reference
