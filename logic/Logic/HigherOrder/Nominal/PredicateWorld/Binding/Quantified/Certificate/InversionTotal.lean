import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionVisit
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionDepth
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Total

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Inversion
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}

/-- Remove all cuts, then exhaust inversion through n choices per branch.
    At zero we still finish the entire initial phase. Preserve a tree which
    already meets the requested bound. -/
def Tree.invertThrough (p : Tree .full h g c) (ok : p.check = true) (n : Nat) :
    Output n h g c :=
  let q := p.eliminateCuts ok
  if done : q.val.inversionOK (some n) then .mk q.val (.intro q.property.1 done)
  else arrange (Witness.ready S N) n (.mk q.val q.property.1)

theorem Tree.invertThrough_correct (p : Tree .full h g c) (ok : p.check = true) (n : Nat) :
    let q := (p.invertThrough ok n).val
    q.check = true /\ q.hasCut = false /\ q.inversionOK (some n) = true :=
  let q := p.invertThrough ok n
  .intro q.property.1 (.intro (q.val.freeHasNoCut q.property.1) q.property.2)

theorem Tree.invertThrough_eager (p : Tree .full h g c) (ok : p.check = true) (n : Nat)
    (done : p.checkEager = true) :
    (p.invertThrough ok n).val = p.reclassify .free := by
  have facts := (p.checkEager_iff).mp done
  have pass : (p.eliminateCuts ok).val.inversionOK (some n) = true := by
    rw [p.eliminateCutsNoCut ok facts.2.1, reclassifyInversion]
    exact p.inversionOK_iff.mp facts.2.2 n
  unfold invertThrough
  dsimp only
  rw [dite_eq_left pass]
  exact p.eliminateCutsNoCut ok facts.2.1

/-- A successful result satisfies the unbounded test. Failure to finish
    within n choices says nothing about provability or larger bounds. -/
def Tree.eagerWithin (p : Tree .full h g c) (ok : p.check = true) (n : Nat) :
    Option { q : Tree .free h g c // q.checkEager = true } :=
  let q := (p.invertThrough ok n).val
  if done : q.checkEager then some (.mk q done) else none

theorem Tree.eagerWithin_iff (p : Tree .full h g c) (ok : p.check = true) (n : Nat) :
    (p.eagerWithin ok n).isSome = true <->
      forall k, (p.invertThrough ok n).val.inversionOK (some k) = true := by
  rw [<- Tree.inversionOK_iff]
  unfold eagerWithin
  dsimp only
  split
  . next yes => simp only [Option.isSome_some, true_iff]; exact (Bool.and_eq_true_iff.mp yes).2
  . next no =>
    constructor
    . intro impossible; cases impossible
    . intro all
      exact (no (Bool.and_eq_true_iff.mpr (.intro (p.invertThrough ok n).property.1 all))).elim

/-- Every derivable sequent admits a cut-free proof meeting any given
    finite inversion depth. The certificate may depend on that depth. -/
theorem inversionThrough_iff (n : Nat) :
    Provable h g c <-> Exists fun p : Tree .free h g c =>
      p.check = true /\ p.hasCut = false /\ p.inversionOK (some n) = true := by
  constructor
  . intro proof
    let .intro p ok := complete proof
    exact .intro _ (p.invertThrough_correct ok n)
  . intro ex
    let .intro p ok := ex
    exact (p.sound ok.1).ofCutFree .full

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
