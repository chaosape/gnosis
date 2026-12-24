import Lucifer.Nominal.Entailment
import Lucifer.FirstOrder.Certificate.Equality

namespace Lucifer.Nominal.Prefix

deriving instance DecidableEq for Goal

namespace Certificate
open FirstOrder

structure FreshClaim (k : Ty) (G : List Ty) where
  sort : Ty
  name : Term G k
  term : Term G sort
  deriving DecidableEq

def FreshClaim.subst {k G D} (sigma : Substitution G D) (c : FreshClaim k G) : FreshClaim k D :=
  .mk c.sort (substitute sigma c.name) (substitute sigma c.term)

abbrev FreshClaim.Provable {k G} (g : History k G) (c : FreshClaim k G) := Apart g c.name c.term

/-- Freshness evidence is finite data, with no embedded proof of Apart.
    History maps and insertions are the existing intrinsically typed syntax. -/
inductive FreshTree {k : Ty} : {G : List Ty} -> History k G -> Type where
  | newest {G s} (g : History k G) (t : Term G s) : FreshTree (.fresh g)
  | transport {G D} {g : History k G} {d : History k D}
      (m : History.Map g d) (proof : FreshTree g) : FreshTree d
  | restrict {G D s} {g : History k G} {d : History k D}
      (o : History.Insert g d) (n : Term G k) (t : Term G s) (proof : FreshTree d) : FreshTree g

def FreshTree.conclusion {k G} {g : History k G} : FreshTree g -> FreshClaim k G
  | .newest _ t => .mk _ (freshTerm k) (weaken k t)
  | .transport m p => p.conclusion.subst m.terms
  | .restrict _ n t _ => .mk _ n t

def FreshTree.check {k G} {g : History k G} : FreshTree g -> Bool
  | .newest _ _ => true
  | .transport _ p => p.check
  | .restrict o n t p =>
      decide (p.conclusion = .mk _ (substitute o.embedding.terms n) (substitute o.embedding.terms t)) && p.check

def FreshTree.accepts {k G} {g : History k G} (t : FreshTree g) (c : FreshClaim k G) : Bool :=
  decide (t.conclusion = c) && t.check

theorem FreshTree.sound {k G} {g : History k G} (t : FreshTree g) (h : t.check = true) :
    t.conclusion.Provable g := by
  induction t with
  | newest g t => exact .newest g t
  | transport m p ih => exact .transport m (ih h)
  | restrict o n t p ih =>
    have checks : p.conclusion = .mk _ (substitute o.embedding.terms n) (substitute o.embedding.terms t) /\
        p.check = true := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
    have evidence := ih checks.2
    change p.conclusion.Provable _ at evidence
    rw [checks.1] at evidence
    exact .restrict o evidence

theorem FreshTree.acceptedSound {k G} {g : History k G} {t : FreshTree g} {c}
    (h : t.accepts c = true) : c.Provable g := by
  have checks : t.conclusion = c /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  rw [<- checks.1]
  exact t.sound checks.2

theorem freshComplete {k G s} {g : History k G} {n : Term G k} {t : Term G s}
    (p : Apart g n t) : Exists fun c : FreshTree g => c.accepts (.mk s n t) = true := by
  induction p with
  | newest g t => exact .intro (.newest g t) (by simp [FreshTree.accepts, FreshTree.conclusion, FreshTree.check])
  | transport m p ih =>
    let .intro c hc := ih
    have checks := hc
    simp only [FreshTree.accepts, Bool.and_eq_true, decide_eq_true_eq] at checks
    refine .intro (.transport m c) ?_
    simp only [FreshTree.accepts, Bool.and_eq_true, decide_eq_true_eq]
    exact .intro (congrArg (FreshClaim.subst m.terms) checks.1) checks.2
  | @restrict G D s g d n t o p ih =>
    let .intro c hc := ih
    have checks := hc
    simp only [FreshTree.accepts, Bool.and_eq_true, decide_eq_true_eq] at checks
    exact .intro (.restrict o n t c) (by simp [FreshTree.accepts, FreshTree.conclusion, FreshTree.check, checks.1, checks.2])

theorem existsFreshCertificate_iff {k G s} {g : History k G} {n : Term G k} {t : Term G s} :
    (Exists fun c : FreshTree g => c.accepts (.mk s n t) = true) <-> Apart g n t :=
  .intro (fun h => h.elim (fun _ yes => FreshTree.acceptedSound yes)) freshComplete

end Certificate
end Lucifer.Nominal.Prefix
