import Lucifer.Inductive.Mutual.Certificate.Check
import Lucifer.Certificate.Complete
import Lucifer.FirstOrder.Certificate.Complete

namespace Lucifer.Mutual.Certificate
open FirstOrder (Ty)
open Positive (Declaration)

theorem inductionAccepted {G d} {f : Family (G := G) d} {s D C I F facts steps use}
    (localFacts : forall k, FirstOrder.Certificate.accepts (facts k)
      (.mk _ [] (Finitary.interpretFO (Positive.observation d k) (F k))) = true)
    (localSteps : forall k, Lucifer.Certificate.accepts (steps k)
      (Positive.branchPremises d.constructors[k] (slots f k (F k) I),
       Finitary.replace (Positive.unfoldAtom d k) (I (f.result k))) = true)
    (result : Lucifer.Certificate.accepts use (I s :: D,C) = true) :
    accepts (.inductionFamily (f := f) (s := s) D C I F facts steps use) (D,C) = true := by
  simp only [accepts, Tree.conclusion, Tree.check, decide_true, Bool.true_and,
    Bool.and_eq_true, List.all_eq_true]
  exact .intro (.intro (fun k _ => localFacts k) (fun k _ => localSteps k)) result

theorem cutAccepted {G d} {f : Family (G := G) d} {s V D A C p q}
    (producer : accepts (f := f) (s := s) p (V,A) = true)
    (consumer : accepts q (A :: D,C) = true) :
    accepts (.cut V D A C p q) (V ++ D,C) = true := by
  simpa only [accepts, Tree.conclusion, Tree.check, decide_true, Bool.true_and,
    Bool.and_eq_true] using And.intro producer consumer

/-- Completeness chooses finitely many component certificates. This is an
    existence theorem; the checker itself uses no noncomputable choices. -/
theorem completeWithMode {G d} {f : Family (G := G) d} {s m D C}
    (p : Derivation f m s D C) :
    Exists fun t => accepts (f := f) (s := s) t (D,C) = true /\
      (m = .free -> t.hasCut = false) := by
  induction p with
  | @inductionFamily I F D C facts steps use =>
    let factExists := fun k => FirstOrder.Certificate.completeWithMode (facts k)
    let stepExists := fun k => Lucifer.Certificate.completeWithMode (steps k)
    let factTrees := fun k => Classical.choose (factExists k)
    let stepTrees := fun k => Classical.choose (stepExists k)
    let .intro useTree useOK := Lucifer.Certificate.completeWithMode use
    refine .intro (.inductionFamily D C I F factTrees stepTrees useTree) (.intro ?_ ?_)
    . exact inductionAccepted (fun k => (Classical.choose_spec (factExists k)).1)
        (fun k => (Classical.choose_spec (stepExists k)).1) useOK.1
    . intro mode
      have factFree : forall k, (factTrees k).hasCut = false := fun k =>
        (Classical.choose_spec (factExists k)).2 mode
      have propMode : (match m with | .free => Mode.free | .full => Mode.full) = .free := by
        cases mode
        rfl
      have stepFree : forall k, (stepTrees k).hasCut = false := fun k =>
        (Classical.choose_spec (stepExists k)).2 propMode
      simp [Tree.hasCut, factFree, stepFree, useOK.2 propMode]
  | @cut V D A C full p q ih jh =>
    let .intro producer hp := ih
    let .intro consumer hq := jh
    refine .intro (.cut V D A C producer consumer) (.intro (cutAccepted hp.1 hq.1) ?_)
    intro free
    cases full.symm.trans free

theorem complete {G d} {f : Family (G := G) d} {s m D C}
    (p : Derivation f m s D C) : Exists fun t => accepts (f := f) (s := s) t (D,C) = true :=
  (completeWithMode p).elim (fun t h => .intro t h.1)

theorem existsCutFreeCertificate {G d} {f : Family (G := G) d} {s D C}
    (p : Derivation f .full s D C) :
    Exists fun t => accepts (f := f) (s := s) t (D,C) = true /\ t.hasCut = false :=
  (completeWithMode (cutElimination p)).elim (fun t h => .intro t (.intro h.1 (h.2 rfl)))

theorem existsCertificate_iff {G d} {f : Family (G := G) d} {s D C} :
    (Exists fun t => accepts (f := f) (s := s) t (D,C) = true) <-> Derivation f .full s D C :=
  .intro (fun h => h.elim (fun _ yes => sound yes)) complete

/-- Single-sort positive declarations use exactly the same certificate format. -/
theorem existsPositiveCertificate_iff {G} {d : Declaration G} {D C} :
    (Exists fun t => accepts (f := singleSort d) (s := 0) t (D,C) = true) <->
      Positive.Derivation d .full D C :=
  existsCertificate_iff.trans singleSortIff

end Lucifer.Mutual.Certificate
