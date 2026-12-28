import Logic.FirstOrder.Certificate.CutElimination.Proof
import Logic.FirstOrder.Certificate.Check

namespace Logic.FirstOrder.Certificate.CutElimination

/-- A heterogeneous sequence of executable proofs aligned with rule premises. -/
inductive Premises : List Sequent -> Type where
  | nil : Premises []
  | cons {s ss} : Full s.assumptions s.conclusion -> Premises ss -> Premises (s :: ss)

/-- Reconstruct one checked rule; all side conditions come from its Boolean check. -/
def assemble {H} (r : Rule H) (allowed : r.allowed = true) (ps : Premises r.premises) :
    Full r.conclusion.assumptions r.conclusion.conclusion :=
  match r, ps with
  | .identity _, .nil => .id
  | .exchange G D _, (.cons p .nil) => .exchange (of_decide_eq_true (p := G.Perm D) allowed) p
  | .oneR, .nil => .oneR
  | .oneL _ _, (.cons p .nil) => .oneL p
  | .tensorR _ _ _ _, (.cons p (.cons q .nil)) => .tensorR p q
  | .tensorL _ _ _ _, (.cons p .nil) => .tensorL p
  | .lolliR _ _ _, (.cons p .nil) => .lolliR p
  | .lolliL _ _ _ _ _, (.cons p (.cons q .nil)) => .lolliL p q
  | .withR _ _ _, (.cons p (.cons q .nil)) => .withR p q
  | .withL1 _ _ _ _, (.cons p .nil) => .withL1 p
  | .withL2 _ _ _ _, (.cons p .nil) => .withL2 p
  | .plusR1 _ _ _, (.cons p .nil) => .plusR1 p
  | .plusR2 _ _ _, (.cons p .nil) => .plusR2 p
  | .plusL _ _ _ _, (.cons p (.cons q .nil)) => .plusL p q
  | .topR _, .nil => .topR
  | .zeroL _ _, .nil => .zeroL
  | .promote G _, (.cons p .nil) => .promote ((reusableCheck G).mp allowed) p
  | .derelict _ _ _, (.cons p .nil) => .derelict p
  | .weaken _ _ _, (.cons p .nil) => .weaken p
  | .contract _ _ _, (.cons p .nil) => .contract p
  | .allR _ _ _, (.cons p .nil) => .allR p
  | .allL _ _ _ _ _, (.cons p .nil) => .allL p
  | .exR _ _ _ _, (.cons p .nil) => .exR p
  | .exL _ _ _ _, (.cons p .nil) => .exL p
  | .cut _ _ _ _, (.cons p (.cons q .nil)) => .cut rfl p q

mutual

/-- Reconstruction follows the supplied finite tree; it performs no proof search. -/
def reconstruct (t : Tree) (h : t.check = true) : Full t.conclusion.assumptions t.conclusion.conclusion :=
  match t with
  | .node r cs => by
    have checks : (r.allowed = true /\ cs.map Tree.conclusion = r.premises) /\
        cs.all Tree.check = true := by
      simpa only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] using h
    have ps := reconstructChildren cs checks.2
    rw [checks.1.2] at ps
    exact assemble r checks.1.1 ps
termination_by sizeOf t

def reconstructChildren (cs : List Tree) (h : cs.all Tree.check = true) :
    Premises (cs.map Tree.conclusion) :=
  match cs with
  | [] => .nil
  | c :: cs => by
    have checks : c.check = true /\ cs.all Tree.check = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using h
    exact .cons (reconstruct c checks.1) (reconstructChildren cs checks.2)
termination_by sizeOf cs

end

/-- The accepted claim is retained, not inferred afresh during cut elimination. -/
def reconstructAccepted (t : Tree) (claim : Sequent) (h : accepts t claim = true) :
    Full claim.assumptions claim.conclusion := by
  have checks : t.conclusion = claim /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have p := reconstruct t checks.2
  rw [checks.1] at p
  exact p

end Logic.FirstOrder.Certificate.CutElimination
