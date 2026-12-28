import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InnermostAgreement
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Total

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G} {g c}
  {p q : Tree .full h g c}

/-- The concrete relation uses the same algorithm as Tree.cutTotal.
    Reduces q p means p reduces to q. -/
abbrev Reduces (q p : Tree .full h g c) := Step (Witness.ready S N) q p

abbrev Steps (n : Nat) (q p : Tree .full h g c) := Run (Witness.ready S N) n q p

theorem cutTotal_step {d a} (x : Tree .free h g a) (y : Tree .free h (a :: d) c)
    (hx : x.check = true) (hy : y.check = true) :
    Reduces ((x.cutTotal y hx hy).val.reclassify .full)
      (.cut (x.reclassify .full) (y.reclassify .full)) :=
  Step.root (.mk x (.intro hx (x.freeHasNoCut hx))) (.mk y (.intro hy (y.freeHasNoCut hy)))

/-- No scheduling or termination hypothesis. Each step eliminates
    one whole innermost cut, including the fair search if needed. -/
theorem termination :
    WellFounded (fun q p : Tree .full h g c => Reduces q p) :=
  wellFounded (Witness.ready S N)

theorem canReduce_iff (p : Tree .full h g c) (ok : p.check = true) :
    (Exists fun q => Reduces q p) <-> p.hasCut = true := by
  constructor
  . intro ex
    let .intro q step := ex
    apply Bool.eq_true_of_ne_false
    intro no
    exact (terminal_iff (Witness.ready S N) p ok).mpr no q step
  . exact progress (Witness.ready S N) p ok

/-- The fast path for already cut-free data agrees with the recursive pass. -/
theorem eliminateCuts_eq (p : Tree .full h g c) (ok : p.check = true) :
    p.eliminateCuts ok = Witness.eliminate (Witness.ready S N) p ok := by
  unfold Tree.eliminateCuts
  split
  . next no => exact Subtype.ext (eliminate_free (Witness.ready S N) p ok no).symm
  . rfl

theorem cutFreeResultReachable (p : Tree .full h g c) (ok : p.check = true) :
    Steps p.cutCount ((p.eliminateCuts ok).val.reclassify .full) p := by
  rw [eliminateCuts_eq]
  exact (Run.nil (ready := Witness.ready S N) p).finish ok

/-- Every maximal schedule returns exactly the public cut eliminator's tree.
    The count measures calls to cutTotal, including all their internal work
    as a single step each. -/
theorem maximalRun {n : Nat} (run : Steps n q p) (ok : p.check = true)
    (stop : forall r, Not (Reduces r q)) :
    n = p.cutCount /\ q.check = true /\ q.hasCut = false /\
      q = (p.eliminateCuts ok).val.reclassify .full := by
  have accepted := run.check.trans ok
  have no := (terminal_iff (Witness.ready S N) q accepted).mp stop
  refine .intro ((run.terminal_iff ok).mp stop) (.intro accepted (.intro no ?_))
  rw [eliminateCuts_eq]
  exact run.result ok no

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Innermost
