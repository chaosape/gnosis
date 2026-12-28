import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Mode

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}
open Inversion
variable {m : Mode}

/-- A single proof passes the recursive test precisely when it passes
    every finite test. It matters that the input tree is fixed. -/
theorem Tree.inversionOK_iff (p : Tree m h g c) :
    p.inversionOK none = true <-> forall n, p.inversionOK (some n) = true := by
  induction p with
  | id | facts | absurdFacts | oneR | topR | zeroL | cut =>
    exact .intro (fun ok _ => ok) (fun ok => ok 0)
  | exchange _ _ ih | oneL _ ih | tensorL _ ih | lolliR _ ih | promote _ ih
  | allR _ ih | allPredR _ ih | exL _ ih | exPredL _ ih => exact ih
  | withR _ _ ih jh | plusL _ _ ih jh =>
    simp only [inversionOK, Bool.and_eq_true, ih, jh, forall_and]
  | withL1 _ ih | withL2 _ ih | plusR1 _ ih | plusR2 _ ih | derelict _ ih
  | weaken _ ih | contract _ ih | allL _ _ ih | exR _ _ ih | allPredL _ _ ih
  | exPredR _ _ ih | blockR _ ih | blockL _ ih | factL _ _ ih | contractFact _ _ ih
  | factR _ _ ih | rewrite _ _ ih =>
    constructor
    . intro ok n
      have parts := Bool.and_eq_true_iff.mp ok
      cases n with
      | zero => exact Bool.and_eq_true_iff.mpr (.intro parts.1 rfl)
      | succ n => exact Bool.and_eq_true_iff.mpr (.intro parts.1 (ih.mp parts.2 n))
    . intro ok
      exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp (ok 0)).1
        (ih.mpr fun n => (Bool.and_eq_true_iff.mp (ok (n+1))).2))
  | tensorR _ _ ih jh | lolliL _ _ ih jh =>
    constructor
    . intro ok n
      have parts := Bool.and_eq_true_iff.mp ok
      have children := Bool.and_eq_true_iff.mp parts.2
      cases n with
      | zero => exact Bool.and_eq_true_iff.mpr (.intro parts.1 rfl)
      | succ n => exact Bool.and_eq_true_iff.mpr (.intro parts.1
          (Bool.and_eq_true_iff.mpr (.intro (ih.mp children.1 n) (jh.mp children.2 n))))
    . intro ok
      have sub := fun n => Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok (n+1))).2
      exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp (ok 0)).1
        (Bool.and_eq_true_iff.mpr (.intro (ih.mpr fun n => (sub n).1)
          (jh.mpr fun n => (sub n).2))))

theorem Tree.reclassifyInversion (p : Tree m h g c) (mode : Mode) (n : Option Nat) :
    (p.reclassify mode).inversionOK n = p.inversionOK n := by
  induction p generalizing n <;> simp only [reclassify, inversionOK, *]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
