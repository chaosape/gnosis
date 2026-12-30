import Verifier.Obligations

/-! Finite loop annotation tables for the original control tree.
Scope is structural, so a repeated subprogram need not share a loop
invariant with another occurrence. Checking the domain of the table
never certifies the predicates stored in it. -/
namespace Gnosis.Verifier.Flow.Obligations
open Gnosis.Libraries.Control (Script)
variable {A X B : Type}

def sites : Script A -> List Address
  | .atom _ => []
  | .seq s t | .alt s t =>
    (sites s).map (List.cons .left) ++ (sites t).map (List.cons .right)
  | .loop s => [] :: (sites s).map (List.cons .body)

def bodyAt : Script A -> Address -> Option (Script A)
  | .loop b, [] => some b
  | .loop b, .body :: rest => bodyAt b rest
  | .seq l _, .left :: rest | .alt l _, .left :: rest => bodyAt l rest
  | .seq _ r, .right :: rest | .alt _ r, .right :: rest => bodyAt r rest
  | _, _ => none

theorem sites_iff (s : Script A) (addr : Address) :
    List.Mem addr (sites s) <-> exists b, bodyAt s addr = some b := by
  change Membership.mem (sites s) addr <-> _
  induction s generalizing addr with
  | atom => simp [sites, bodyAt]
  | seq _ _ l r | alt _ _ l r =>
    cases addr with
    | nil => simp [sites, bodyAt]
    | cons d rest => cases d <;> simp [sites, bodyAt, l, r]
  | loop _ ih =>
    cases addr with
    | nil => simp [sites, bodyAt]
    | cons d rest => cases d <;> simp [sites, bodyAt, ih]

private theorem uniqueUnder (d : Direction) {xs : List Address} (h : xs.Nodup) :
    (xs.map (List.cons d)).Nodup := by
  simpa [List.Nodup, List.pairwise_map] using h

theorem unique (s : Script A) : (sites s).Nodup := by
  induction s with
  | atom => simp [sites]
  | seq _ _ l r | alt _ _ l r =>
    apply List.nodup_append.mpr
    refine .intro (uniqueUnder .left l) (.intro (uniqueUnder .right r) ?_)
    intro x a y b same
    let .intro _ (.intro _ hx) := List.mem_map.mp a
    let .intro _ (.intro _ hy) := List.mem_map.mp b
    cases hx.trans (same.trans hy.symm)
  | loop _ ih =>
    exact List.nodup_cons.mpr (.intro (by simp) (uniqueUnder .body ih))

abbrev Table (B : Type) := List (Prod Address B)

def check (s : Script A) (t : Table B) : Bool :=
  decide ((t.map Prod.fst).Perm (sites s))

theorem check_iff (s : Script A) (t : Table B) :
    check s t = true <-> (t.map Prod.fst).Perm (sites s) := decide_eq_true_iff

theorem checked {s : Script A} {t : Table B} (ok : check s t = true) :
    (t.map Prod.fst).Nodup /\ forall addr,
      (exists v, t.lookup addr = some v) <-> exists b, bodyAt s addr = some b := by
  have same := (check_iff ..).mp ok
  refine .intro (same.symm.nodup (unique s)) ?_
  intro addr
  rw [<- sites_iff]
  change _ <-> Membership.mem (sites s) addr
  rw [<- same.mem_iff]
  constructor
  . intro h
    let .intro v hit := h
    let .intro l (.intro r (.intro eq _)) := List.lookup_eq_some_iff.mp hit
    rw [eq]
    simp
  . intro h
    cases eq : t.lookup addr with
    | some v => exact .intro v rfl
    | none =>
      let .intro p (.intro mem hit) := List.mem_map.mp h
      have ne := List.lookup_eq_none_iff.mp eq p mem
      simp [hit] at ne

def interpret (decode : B -> Script A -> Nat -> X -> X -> Prop) (t : Table B) : Invariants A X :=
  fun addr body n x y => exists v, t.lookup addr = some v /\ decode v body n x y

private theorem localAt {step : A -> X -> X -> Prop} {I J : Invariants A X} {s : Script A}
    (agree : forall addr, List.Mem addr (sites s) -> I addr = J addr) :
    valid step I s = valid step J s /\ goal step I s = goal step J s := by
  induction s generalizing I J with
  | atom => exact .intro rfl rfl
  | seq _ _ l r | alt _ _ l r =>
    have first := l (I := inside .left I) (J := inside .left J)
      (fun a mem => agree _ (List.mem_append_left _ (List.mem_map.mpr (.intro a (.intro mem rfl)))))
    have second := r (I := inside .right I) (J := inside .right J)
      (fun a mem => agree _ (List.mem_append_right _ (List.mem_map.mpr (.intro a (.intro mem rfl)))))
    refine .intro (by simp only [valid, first.1, second.1]) ?_
    funext x y
    simp only [goal, first.2, second.2]
  | loop b ih =>
    have sub := ih (I := inside .body I) (J := inside .body J)
      (fun a mem => agree _ (.tail _ (List.mem_map.mpr (.intro a (.intro mem rfl)))))
    have root := agree [] (.head _)
    refine .intro (by simp only [valid, root, sub.1, sub.2]) ?_
    funext x y
    simp only [goal, root]

/-- Assign one label to each structural occurrence in the submitted script. -/
def attach (s : Script A) (labels : Address -> B) : Table B :=
  (sites s).map (fun a => (a, labels a))

theorem attach_checked (s : Script A) (labels : Address -> B) :
    check s (attach s labels) = true := by
  apply (check_iff ..).mpr
  simp [attach, List.map_map, Function.comp_def]

theorem attach_lookup {s : Script A} {addr : Address} (labels : Address -> B)
    (mem : List.Mem addr (sites s)) : (attach s labels).lookup addr = some (labels addr) := by
  let t := attach s labels
  let .intro v hit := ((checked (attach_checked s labels)).2 addr).mpr ((sites_iff ..).mp mem)
  let .intro l (.intro r (.intro eq _)) := List.lookup_eq_some_iff.mp hit
  have pair : List.Mem (addr,v) t := by rw [show t = _ from eq]; exact List.mem_append_right _ (.head _)
  let .intro a (.intro _ e) := List.mem_map.mp pair
  let .intro ea ev := Prod.mk.inj e
  exact hit.trans (congrArg some (ev.symm.trans (congrArg labels ea)))

/-- Restrict any assignment to exactly the finite set of loop sites.
Both its obligations and its entry relation are preserved literally. -/
theorem restrict (s : Script A) (step : A -> X -> X -> Prop) (I : Invariants A X) :
    exists t : Table (Script A -> Nat -> X -> X -> Prop),
      check s t = true /\ valid step (interpret id t) s = valid step I s /\
        goal step (interpret id t) s = goal step I s := by
  refine .intro (attach s I) (.intro (attach_checked ..) (localAt ?_))
  intro addr mem
  have hit := attach_lookup I mem
  funext body n x y
  simp [interpret, hit]

end Gnosis.Verifier.Flow.Obligations
