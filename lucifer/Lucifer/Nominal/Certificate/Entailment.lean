import Lucifer.Nominal.Certificate.Goal

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

abbrev UseClaim (k : Ty) (G : List Ty) := Prod (Goal k G) (Claim k G)

inductive UseTree {k : Ty} : {G : List Ty} -> History k G -> Type where
  | identity {G} {g : History k G} (A : Goal k G) : UseTree g
  | foL {G} {g : History k G} (A : FirstOrder.Formula G) (D : FirstOrder.Context G)
      (B : Goal k G) (proof : Tree g) : UseTree g
  | freshL {G s} {g : History k G} (n : Term G k) (t : Term G s) (D : FirstOrder.Context G)
      (B : Goal k G) (proof : Tree g) : UseTree g
  | equalL {G s} {g : History k G} (t u : Term G s) (D : FirstOrder.Context G)
      (B : Goal k G) (proof : Tree g) : UseTree g
  | rewriteForward {G s} {g : History k G} (t u : Term G s) (F : FirstOrder.Formula (s :: G))
      (D V : FirstOrder.Context G) (B : Goal k G) (proof : Tree g) : UseTree g
  | rewriteBackward {G s} {g : History k G} (t u : Term G s) (F : FirstOrder.Formula (s :: G))
      (D V : FirstOrder.Context G) (B : Goal k G) (proof : Tree g) : UseTree g
  | nablaL {G} {g : History k G} (A : Goal k (k :: G)) (D : FirstOrder.Context G)
      (B : Goal k G) (body : UseTree (.fresh g)) : UseTree g
  | generic {G} {g : History k G} (A B : Goal k (k :: G)) (D : FirstOrder.Context G)
      (body : UseTree (.fresh g)) : UseTree g
  | cut {G} {g : History k G} (A B C : Goal k G) (V D : FirstOrder.Context G)
      (producer consumer : UseTree g) : UseTree g

def UseTree.conclusion {k G} {g : History k G} : UseTree g -> UseClaim k G
  | .identity A => (A,[],A)
  | .foL A D B _ => (.fo A,D,B)
  | .freshL n t D B _ => (.fresh n t,D,B)
  | .equalL t u D B _ | .rewriteForward t u _ D _ B _ | .rewriteBackward t u _ D _ B _ => (.equal t u,D,B)
  | .nablaL A D B _ => (.nabla A,D,B)
  | .generic A B D _ => (.nabla A,D,.nabla B)
  | .cut A _ C V D _ _ => (A,V ++ D,C)

def UseTree.check {k G} {g : History k G} : UseTree g -> Bool
  | .identity _ => true
  | .foL A D B p => accepts p (A :: D,B)
  | .freshL _ _ D B p | .equalL _ _ D B p => accepts p (.one :: D,B)
  | .rewriteForward (s := s) t u F D V B p =>
      decide (D.Perm (instantiate s t F :: V)) && accepts p (instantiate s u F :: V,B)
  | .rewriteBackward (s := s) t u F D V B p =>
      decide (D.Perm (instantiate s u F :: V)) && accepts p (instantiate s t F :: V,B)
  | .nablaL A D B p =>
      decide (p.conclusion = (A,weakenContext k D,B.subst (weakeningSubstitution k))) && p.check
  | .generic A B D p => decide (p.conclusion = (A,weakenContext k D,B)) && p.check
  | .cut A B C V D p q =>
      (decide (p.conclusion = (A,V,B)) && p.check) &&
      (decide (q.conclusion = (B,D,C)) && q.check)

def UseTree.hasCut {k G} {g : History k G} : UseTree g -> Bool
  | .identity _ => false
  | .foL _ _ _ p | .freshL _ _ _ _ p | .equalL _ _ _ _ p |
    .rewriteForward _ _ _ _ _ _ p | .rewriteBackward _ _ _ _ _ _ p => p.hasCut
  | .nablaL _ _ _ p | .generic _ _ _ p => p.hasCut
  | .cut _ _ _ _ _ _ _ => true

def UseTree.accepts {k G} {g : History k G} (t : UseTree g) (claim : UseClaim k G) : Bool :=
  decide (t.conclusion = claim) && t.check

theorem UseTree.sound {k G} {g : History k G} (t : UseTree g) (h : t.check = true) :
    Entails .full g t.conclusion.1 t.conclusion.2.1 t.conclusion.2.2 := by
  induction t with
  | identity A => exact .id
  | foL A D B p => exact .foL (Certificate.sound h)
  | freshL n t D B p => exact .freshL (Certificate.sound h)
  | equalL t u D B p => exact .equalL (Certificate.sound h)
  | rewriteForward t u F D V B p =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .rewriteL (.forward F) h.1 (Certificate.sound h.2)
  | rewriteBackward t u F D V B p =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .rewriteL (.backward F) h.1 (Certificate.sound h.2)
  | nablaL A D B p ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have child := ih h.2
    rw [h.1] at child
    exact .nablaL child
  | generic A B D p ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have child := ih h.2
    rw [h.1] at child
    exact .generic child
  | cut A B C V D p q ih jh =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have left := ih h.1.2
    have right := jh h.2.2
    rw [h.1.1] at left
    rw [h.2.1] at right
    exact .cut rfl left right

theorem UseTree.acceptedSound {k G} {g : History k G} {t : UseTree g} {claim}
    (h : t.accepts claim = true) : Entails .full g claim.1 claim.2.1 claim.2.2 := by
  have checks : t.conclusion = claim /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have p := t.sound checks.2
  rw [checks.1] at p
  exact p

theorem UseTree.cutFree {k G} {g : History k G} {t : UseTree g} {claim}
    (h : t.accepts claim = true) : Entails .free g claim.1 claim.2.1 claim.2.2 :=
  Entails.cutElimination (t.acceptedSound h)

end Lucifer.Nominal.Prefix.Certificate
