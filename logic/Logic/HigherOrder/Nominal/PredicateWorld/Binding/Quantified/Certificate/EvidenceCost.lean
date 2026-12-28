import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ObservationExchange

import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ProducerDescent

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
namespace Route

theorem under_index (n : Nat) (r : Route) (i : Nat) :
    ((under n r).pull i).1 = if i < n then i else n + (r.pull (i-n)).1 := by
  induction n generalizing i with
  | zero => simp [under]
  | succ n ih =>
    cases i with
    | zero => simp [under, pull_keep_zero]
    | succ i =>
      rw [under, pull_keep_succ]
      simp only [ih, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      split <;> omega

theorem front_index (n i : Nat) :
    ((front n).pull i).1 = if i = 0 then n else if i <= n then i-1 else i := by
  induction n generalizing i with
  | zero => simp [front, pull]; split <;> omega
  | succ n ih =>
    cases i with
    | zero => exact front_at_zero _
    | succ i =>
      cases i with
      | zero => simp [front, pull, pull_keep_zero]
      | succ i =>
        change ((keep (front n)).pull (i+2)).1 = _
        rw [pull_keep_succ]
        simp only [ih]
        grind

theorem back_index (n i : Nat) :
    ((front n).reverse.pull i).1 = if i < n then i+1 else if i = n then 0 else i := by
  have id := cancel_reverse (front n) i
  rw [front_index] at id
  grind

theorem swap_index (n m i : Nat) :
    ((swapBlocks n m).pull i).1 =
      if i < m then n + i else if i < m + n then i - m else i := by
  induction n generalizing i with
  | zero => simp [swapBlocks, pull]; omega
  | succ n ih =>
    change ((keep (swapBlocks n m)).pull (((front m).reverse.pull i).1)).1 = _
    rw [back_index]
    split
    . rw [pull_keep_succ]
      simp only [ih]
      grind
    . split
      . rw [pull_keep_zero]
        simp only
        grind
      . cases i with
        | zero => omega
        | succ i =>
          rw [pull_keep_succ]
          simp only [ih]
          grind
end Route

namespace EvidenceCost
open Skeleton

/-- Work needed to supply a single occurrence with pure evidence. A
    contraction incurs two cuts. Each new capture inherits the demand of
    the supplied slot. Unrelated occurrences retain their own bounds. -/
def demand : Skeleton -> Nat -> Nat
  | .exchange r t, i => demand t (r.pull i).1
  | .contractFact t, i => if i = 0 then demand t 0 + demand t 1 + 2 else demand t (i+1)
  | .cut p t, i => if i < p.width then demand t 0 else demand t (i-p.width+1)
  | .oneL t, i | .weaken t, i | .factL t, i => if i = 0 then 0 else demand t (i-1)
  | .tensorL t, i | .contract t, i => if i = 0 then 0 else demand t (i+1)
  | .lolliR t, i => demand t (i+1)
  | .tensorR p t, i => if i < p.width then demand p i else demand t (i-p.width)
  | .lolliL p t, i =>
    if i = 0 then 0 else if i <= p.width then demand p (i-1) else demand t (i-p.width)
  | .withR p t, i | .plusL p t, i => max (demand p i) (demand t i)
  | .rewrite n t, i => if i < n then 0 else demand t (i-n)
  | .promote _ t, i | .withL1 t, i | .withL2 t, i | .derelict t, i
  | .plusR1 t, i | .plusR2 t, i | .allR t, i | .allL t, i | .exR t, i | .exL t, i
  | .allPredR t, i | .allPredL t, i | .exPredR t, i | .exPredL t, i
  | .blockR _ t, i | .blockL _ t, i | .factR t, i => demand t i
  | _, _ => 0

/-- Sequential cuts add their budgets. Independent premises run in parallel. -/
def work : Skeleton -> Nat
  | .cut _ t => work t + demand t 0 + 1
  | .tensorR p t | .lolliL p t | .withR p t | .plusL p t => max (work p) (work t)
  | .exchange _ t | .oneL t | .tensorL t | .lolliR t | .withL1 t | .withL2 t
  | .plusR1 t | .plusR2 t | .promote _ t | .derelict t | .weaken t | .contract t
  | .allR t | .allL t | .exR t | .exL t | .allPredR t | .allPredL t | .exPredR t
  | .exPredL t | .blockR _ t | .blockL _ t | .factR t | .factL t | .contractFact t
  | .rewrite _ t => work t
  | _ => 0

theorem work_free {q : Skeleton} (free : q.active = false) : work q = 0 := by
  induction q <;> simp_all [work, active, Bool.or_eq_false_iff]

theorem mergeWork (n : Nat) (q : Skeleton) :
    work (contractList (List.replicate n false) q) = work q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, contractList, Bool.false_eq_true, ite_false, work, ih]

private theorem behind (n : Nat) (q : Skeleton) (i : Nat) :
    demand (.exchange (.under n (.swapBlocks 1 n)) (.exchange (.swapBlocks 1 n)
      (.contractFact (.exchange (.keep (.front n)) q)))) i =
    if i < n then demand q (i+1)
    else if i < n+n then demand q (i+2)
    else if i = n+n then demand q 0 + demand q (n+1) + 2
    else demand q (i+1) := by
  simp only [demand, Route.under_index, Route.swap_index, Route.pull_keep_zero,
    Route.pull_keep_succ, Route.front_index]
  grind

theorem mergeDemand (n : Nat) (q : Skeleton) (i : Nat) :
    demand (contractList (List.replicate n false) q) i =
      if i < n then demand q i + demand q (n+i) + 2 else demand q (n+i) := by
  induction n generalizing q i with
  | zero => simp [contractList]
  | succ n ih =>
    rw [List.replicate_succ, contractList, demand, ih]
    simp only [List.length_replicate, Bool.false_eq_true, ite_false, behind, Route.front_index]
    grind


/-- Input positions in a routed result. All new wires originate from
    the same selected slot. The rest are the previous unselected slots. -/
def origin (n i j : Nat) := if j < n then i else Route.skipAt i (j-n)

def Only (p : Skeleton) := p.AllCuts (fun x _ => Exists fun n => x = .facts (n+1))

theorem only_free {p : Skeleton} (free : p.active = false) : Only p :=
  allCuts_of_inactive free _

theorem only_merge {p : Skeleton} (ok : Only p) (n : Nat) :
    Only (contractList (List.replicate n false) p) := by
  induction n generalizing p with
  | zero => exact ok
  | succ n ih =>
    rw [List.replicate_succ, contractList]
    exact ih ok

def Bound (n : Nat) (q : Skeleton) (i : Nat) (out : Skeleton) :=
  Only out /\ work out <= demand q i /\ forall j, demand out j <= demand q (origin n i j)

def Routed (n : Nat) (q : Skeleton) (i : Nat) := Bound n q i (consume (.facts n) q i)

theorem duplicate (m : Nat) {q : Skeleton} (free : q.active = false) :
    Routed (m+1) (.contractFact q) 0 := by
  let n := m+1
  change Bound n _ _ (contractList (List.replicate n false)
    (.cut (.facts n) (.exchange (.front n) (.cut (.facts n) q))))
  refine .intro (only_merge ?_ n) (.intro ?_ ?_)
  . exact .intro (.intro m rfl) (.intro trivial (.intro (.intro m rfl) (.intro trivial (only_free free))))
  . simp only [mergeWork, work, work_free free, demand, Route.front_at_zero, width,
      Nat.lt_irrefl, ite_false, Nat.sub_self, Nat.zero_add, ite_true]
    omega
  . intro j
    simp only [mergeDemand, demand, Route.front_index, width, origin, Route.skipAt]
    grind

theorem discard (n : Nat) {q : Skeleton} (free : q.active = false) :
    Routed n (.factL q) 0 := by
  change Bound n _ _ (weakenList (List.replicate (n + (1-1)) false) q)
  have run (k : Nat) : (weakenList (List.replicate k false) q).active = false := by
    induction k with
    | zero => exact free
    | succ k ih => exact ih
  refine .intro (only_free (run _)) (.intro (by rw [work_free (run _)]; exact Nat.zero_le _) ?_)
  have weak (k i : Nat) : demand (weakenList (List.replicate k false) q) i =
      if i < k then 0 else demand q (i-k) := by
    induction k generalizing i with
    | zero => simp [weakenList]
    | succ k ih =>
      simp only [List.replicate_succ, weakenList, demand, ih]
      grind
  intro j
  simp only [weak, demand, origin, Route.skipAt]
  grind

theorem pull {n : Nat} {q : Skeleton} {i} (r : Route) (ih : Routed n q (r.pull i).1) :
    Routed n (.exchange r q) i := by
  rw [Routed, consume.eq_def]
  refine .intro ih.1 (.intro ih.2.1 ?_)
  intro j
  change demand _ ((Route.under n (r.pull i).2).pull j).1 <= demand q (r.pull (origin n i j)).1
  rw [Route.under_index]
  refine Nat.le_trans (ih.2.2 _) (Nat.le_of_eq (congrArg (demand q) ?_))
  unfold origin
  by_cases small : j < n
  . simp [small]
  . simp only [small, ite_false, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, Route.residual_skip]

end EvidenceCost
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
