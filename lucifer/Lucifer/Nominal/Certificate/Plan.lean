import Lucifer.Nominal.Certificate.Apply

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

/-- A reusable sequence of checked theorem applications and legal history
    instantiations. Every node retains the evidence required for rechecking. -/
inductive Plan {k : Ty} : {G : List Ty} -> History k G -> Type where
  | proof {G} {g : History k G} (tree : Tree g) : Plan g
  | apply {G} {g : History k G} (producer : Plan g) (consumer : UseTree g) : Plan g
  | instantiate {G D} {g : History k G} {d : History k D}
      (map : History.Map g d) (proof : Plan g) : Plan d

def substituteClaim {k G D} (sigma : Substitution G D) (c : Claim k G) : Claim k D :=
  (substituteContext sigma c.1, c.2.subst sigma)

def Plan.conclusion {k G} {g : History k G} : Plan g -> Claim k G
  | .proof t => t.conclusion
  | .apply p q => (p.conclusion.1 ++ q.conclusion.2.1, q.conclusion.2.2)
  | .instantiate m p => substituteClaim m.terms p.conclusion

def Plan.check {k G} {g : History k G} : Plan g -> Bool
  | .proof t => t.check
  | .apply p q => decide (p.conclusion.2 = q.conclusion.1) && p.check && q.check
  | .instantiate _ p => p.check

def Plan.accepts {k G} {g : History k G} (p : Plan g) (claim : Claim k G) : Bool :=
  decide (p.conclusion = claim) && p.check

theorem Plan.sound {k G} {g : History k G} (p : Plan g) (h : p.check = true) :
    Derivation .free g p.conclusion.1 p.conclusion.2 := by
  induction p with
  | proof t => exact Prefix.cutElimination (t.sound h)
  | apply p q ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have producer := ih h.1.2
    rw [h.1.1] at producer
    exact applyCutFree (q.sound h.2).cutElimination producer
  | instantiate m p ih => exact Prefix.substitution (ih h) m

theorem Plan.acceptedSound {k G} {g : History k G} {p : Plan g} {claim}
    (h : p.accepts claim = true) : Derivation .free g claim.1 claim.2 := by
  have checks : p.conclusion = claim /\ p.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have d := p.sound checks.2
  rw [checks.1] at d
  exact d

theorem Plan.instantiateAccepted {k G D} {g : History k G} {d : History k D}
    (m : History.Map g d) {p : Plan g} {claim} (h : p.accepts claim = true) :
    (Plan.instantiate m p).accepts (substituteClaim m.terms claim) = true := by
  have checks : p.conclusion = claim /\ p.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  exact .intro (congrArg (substituteClaim m.terms) checks.1) checks.2

theorem Plan.applyAccepted {k G} {g : History k G} {p : Plan g} {q : UseTree g} {V D A B}
    (hp : p.accepts (V,A) = true) (hq : q.accepts (A,D,B) = true) :
    (Plan.apply p q).accepts (V ++ D,B) = true := by
  simp only [Plan.accepts, UseTree.accepts, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  simp only [accepts, conclusion, check, Bool.and_eq_true, decide_eq_true_eq, hp.1, hq.1, hp.2, hq.2]
  simp

theorem planComplete {k G m} {g : History k G} {D B} (p : Derivation m g D B) :
    Exists fun plan : Plan g => plan.accepts (D,B) = true :=
  (complete p).elim (fun t h => .intro (.proof t) h)

theorem existsPlan_iff {k G} {g : History k G} {D B} :
    (Exists fun p : Plan g => p.accepts (D,B) = true) <-> Derivation .free g D B :=
  .intro (fun h => h.elim (fun _ yes => Plan.acceptedSound yes)) planComplete

end Lucifer.Nominal.Prefix.Certificate
