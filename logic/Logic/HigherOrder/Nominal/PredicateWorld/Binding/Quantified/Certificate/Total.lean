import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessElimination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Complete
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutElimination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- The sole bridge to mathematical cut admissibility. Soundness applies
    to the two checked premises separately. Coverage and the constructive
    enumeration theorem justify termination of the search at this node.
    All of this proof is erased. -/
theorem Witness.ready (S : Signature) (N : List (Ty S.arity)) : Witness.Ready S N := by
  intro P G h g d a c p q
  apply Witness.reachable
  have left := p.val.sound p.property.1
  have right := q.val.sound q.property.1
  let .intro r accepted := complete (cutAdmissible left right)
  exact .intro (.mk r (.intro accepted (r.freeHasNoCut accepted)))

variable {P G} {h : History S N P G} {g d : Context S N P G} {a c : Formula S N P G}

/-- Executable single-cut admissibility. The caller supplies two accepted
    free-mode certificates. No fuel or termination argument is required. -/
def Tree.cutTotal (p : Tree .free h g a) (q : Tree .free h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true) : Witness.CutFreeTree h (g ++ d) c :=
  Witness.join (Witness.ready S N)
    (.mk p (.intro hp (p.freeHasNoCut hp))) (.mk q (.intro hq (q.freeHasNoCut hq)))

theorem Tree.cutTotalCorrect (p : Tree .free h g a) (q : Tree .free h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true) :
    (p.cutTotal q hp hq).val.check = true /\ (p.cutTotal q hp hq).val.hasCut = false :=
  (p.cutTotal q hp hq).property

/-- Some finite number of rounds of the two-path algorithm gives
    exactly this result. There is no premise about the original sweep. -/
theorem Tree.cutTotalAgreement (p : Tree .free h g a) (q : Tree .free h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true) :
    Exists fun rounds => Witness.joinReplay
      (.mk p (.intro hp (p.freeHasNoCut hp))) (.mk q (.intro hq (q.freeHasNoCut hq))) rounds =
      some (p.cutTotal q hp hq) :=
  Witness.joinAgreement (Witness.ready S N) _ _

/-- Total executable cut elimination. The original rules surrounding
    each cut are rebuilt structurally. A search result at a cut need
    not have the same proof shape as the sweep strategy's result. -/
def Tree.eliminateCuts (p : Tree .full h g c) (ok : p.check = true) : Witness.CutFreeTree h g c :=
  if no : p.hasCut = false then
    .mk (p.reclassify .free) (.intro
      ((p.reclassifyCheckOfNoCut .free no).trans ok)
      ((p.reclassifyHasCut .free).trans no))
  else Witness.eliminate (Witness.ready S N) p ok

theorem Tree.eliminateCutsCorrect (p : Tree .full h g c) (ok : p.check = true) :
    (p.eliminateCuts ok).val.check = true /\ (p.eliminateCuts ok).val.hasCut = false :=
  (p.eliminateCuts ok).property

theorem Tree.eliminateCutsNoCut (p : Tree .full h g c) (ok : p.check = true)
    (no : p.hasCut = false) : (p.eliminateCuts ok).val = p.reclassify .free := by
  rw [eliminateCuts, dite_eq_left no]

/-- Public entry for unchecked data. Rejection concerns this certificate
    alone. For every accepted input the output is a certificate of the
    very same indexed sequent. -/
def Tree.tryEliminateCuts (p : Tree .full h g c) : Option (Witness.CutFreeTree h g c) :=
  if ok : p.check = true then some (p.eliminateCuts ok) else none

theorem Tree.tryEliminateCuts_iff (p : Tree .full h g c) :
    (p.tryEliminateCuts).isSome = true <-> p.check = true := by
  unfold tryEliminateCuts
  split <;> simp_all

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
