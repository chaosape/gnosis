import Lucifer.Nominal.Certificate.Plan

namespace Lucifer.Nominal

deriving instance DecidableEq for History

namespace Prefix
open FirstOrder

theorem Derivation.ofCutFree {k G} {g : History k G} {D B}
    (p : Derivation .free g D B) (m : Mode) : Derivation m g D B := by
  induction p with
  | fo p => exact .fo (p.ofCutFree m)
  | freshR h p => exact .freshR h (p.ofCutFree m)
  | reflR t p => exact .reflR t (p.ofCutFree m)
  | nablaR _ ih => exact .nablaR ih
  | cut eq => cases eq

namespace Certificate.Reference

/-- Equality includes the judgment kind, nominal sort, variable scope and
    ordered history. Equal-looking terms in different histories do not match. -/
inductive Judgment where
  | fo (sequent : FirstOrder.Certificate.Sequent)
  | fresh {k G} (history : History k G) (claim : FreshClaim k G)
  | goal {k G} (history : History k G) (claim : Claim k G)
  | use {k G} (history : History k G) (claim : UseClaim k G)
  deriving DecidableEq

def Judgment.Provable : Judgment -> Prop
  | .fo s => s.Provable
  | .fresh g c => c.Provable g
  | .goal g c => Derivation .full g c.1 c.2
  | .use g c => Entails .full g c.1 c.2.1 c.2.2

/-- Local rule data contain no derivability proofs. History maps and insertions
    retain the existing intrinsically typed freshness restrictions. -/
inductive Rule where
  | fo {G} (rule : FirstOrder.Certificate.Rule G)
  | newest {k G s} (g : History k G) (t : Term G s)
  | transport {k G H} {g : History k G} {h : History k H}
      (map : History.Map g h) (claim : FreshClaim k G)
  | restrict {k G H s} {g : History k G} {h : History k H}
      (insertion : History.Insert g h) (n : Term G k) (t : Term G s)
  | goalFo {k G} (g : History k G) (D : FirstOrder.Context G) (A : FirstOrder.Formula G)
  | freshR {k G s} (g : History k G) (D : FirstOrder.Context G) (n : Term G k) (t : Term G s)
  | reflR {k G s} (g : History k G) (D : FirstOrder.Context G) (t : Term G s)
  | nablaR {k G} (g : History k G) (D : FirstOrder.Context G) (B : Goal k (k :: G))
  | goalCut {k G} (g : History k G) (V D : FirstOrder.Context G) (A : FirstOrder.Formula G) (B : Goal k G)
  | identity {k G} (g : History k G) (A : Goal k G)
  | foL {k G} (g : History k G) (A : FirstOrder.Formula G) (D : FirstOrder.Context G) (B : Goal k G)
  | freshL {k G s} (g : History k G) (n : Term G k) (t : Term G s) (D : FirstOrder.Context G) (B : Goal k G)
  | equalL {k G s} (g : History k G) (t u : Term G s) (D : FirstOrder.Context G) (B : Goal k G)
  | rewriteForward {k G s} (g : History k G) (t u : Term G s) (F : FirstOrder.Formula (s :: G))
      (D V : FirstOrder.Context G) (B : Goal k G)
  | rewriteBackward {k G s} (g : History k G) (t u : Term G s) (F : FirstOrder.Formula (s :: G))
      (D V : FirstOrder.Context G) (B : Goal k G)
  | nablaL {k G} (g : History k G) (A : Goal k (k :: G)) (D : FirstOrder.Context G) (B : Goal k G)
  | generic {k G} (g : History k G) (A B : Goal k (k :: G)) (D : FirstOrder.Context G)
  | useCut {k G} (g : History k G) (A B C : Goal k G) (V D : FirstOrder.Context G)
  | apply {k G} (g : History k G) (V D : FirstOrder.Context G) (A B : Goal k G)
  | instantiate {k G H} {g : History k G} {h : History k H}
      (map : History.Map g h) (claim : Claim k G)

def Rule.conclusion : Rule -> Judgment
  | .fo r => .fo r.conclusion
  | .newest g t => .fresh (.fresh g) (.mk _ (freshTerm _) (weaken _ t))
  | .transport (h := h) m c => .fresh h (c.subst m.terms)
  | .restrict (g := g) _ n t => .fresh g (.mk _ n t)
  | .goalFo g D A => .goal g (D,.fo A)
  | .freshR g D n t => .goal g (D,.fresh n t)
  | .reflR g D t => .goal g (D,.equal t t)
  | .nablaR g D B => .goal g (D,.nabla B)
  | .goalCut g V D _ B => .goal g (V ++ D,B)
  | .identity g A => .use g (A,[],A)
  | .foL g A D B => .use g (.fo A,D,B)
  | .freshL g n t D B => .use g (.fresh n t,D,B)
  | .equalL g t u D B | .rewriteForward g t u _ D _ B | .rewriteBackward g t u _ D _ B =>
      .use g (.equal t u,D,B)
  | .nablaL g A D B => .use g (.nabla A,D,B)
  | .generic g A B D => .use g (.nabla A,D,.nabla B)
  | .useCut g A _ C V D => .use g (A,V ++ D,C)
  | .apply g V D _ B => .goal g (V ++ D,B)
  | .instantiate (h := h) m c => .goal h (substituteClaim m.terms c)

def Rule.premises : Rule -> List Judgment
  | .fo r => r.premises.map Judgment.fo
  | .newest _ _ | .identity _ _ => []
  | .transport (g := g) _ c => [.fresh g c]
  | .restrict (h := h) o n t => [.fresh h (.mk _ (substitute o.embedding.terms n) (substitute o.embedding.terms t))]
  | .goalFo _ D A => [.fo (.mk _ D A)]
  | .freshR g D n t => [.fresh g (.mk _ n t), .fo (.mk _ D .one)]
  | .reflR _ D _ => [.fo (.mk _ D .one)]
  | .nablaR (k := k) g D B => [.goal (.fresh g) (weakenContext k D,B)]
  | .goalCut g V D A B => [.fo (.mk _ V A), .goal g (A :: D,B)]
  | .foL g A D B => [.goal g (A :: D,B)]
  | .freshL g _ _ D B | .equalL g _ _ D B => [.goal g (.one :: D,B)]
  | .rewriteForward (s := s) g _ u F _ V B => [.goal g (FirstOrder.instantiate s u F :: V,B)]
  | .rewriteBackward (s := s) g t _ F _ V B => [.goal g (FirstOrder.instantiate s t F :: V,B)]
  | .nablaL (k := k) g A D B => [.use (.fresh g) (A,weakenContext k D,B.subst (weakeningSubstitution k))]
  | .generic (k := k) g A B D => [.use (.fresh g) (A,weakenContext k D,B)]
  | .useCut g A B C V D => [.use g (A,V,B), .use g (B,D,C)]
  | .apply g V D A B => [.goal g (V,A), .use g (A,D,B)]
  | .instantiate (g := g) _ c => [.goal g c]

def Rule.allowed : Rule -> Bool
  | .fo r => r.allowed
  | .rewriteForward (s := s) _ t _ F D V _ => decide (D.Perm (FirstOrder.instantiate s t F :: V))
  | .rewriteBackward (s := s) _ _ u F D V _ => decide (D.Perm (FirstOrder.instantiate s u F :: V))
  | _ => true

/-- Application is also flagged: it is an admissible composition, not an
    executable production of a normalized proof certificate. -/
def Rule.isCut : Rule -> Bool
  | .fo r => r.isCut
  | .goalCut _ _ _ _ _ | .useCut _ _ _ _ _ _ | .apply _ _ _ _ _ => true
  | _ => false

theorem Rule.sound (r : Rule) (allowed : r.allowed = true)
    (known : forall j, List.Mem j r.premises -> j.Provable) : r.conclusion.Provable := by
  cases r with
  | fo r =>
    exact r.sound allowed (fun s mem => known (.fo s) (List.mem_map.mpr (.intro s (.intro mem rfl))))
  | newest g t => exact Apart.newest g t
  | transport m c => exact Apart.transport m (known _ (.head _))
  | restrict o n t => exact Apart.restrict o (known _ (.head _))
  | goalFo g D A => exact Derivation.fo (known _ (.head _))
  | freshR g D n t => exact Derivation.freshR (known _ (.head _)) (known _ (.tail _ (.head _)))
  | reflR g D t => exact Derivation.reflR t (known _ (.head _))
  | nablaR g D B => exact Derivation.nablaR (known _ (.head _))
  | goalCut g V D A B => exact Derivation.cut rfl (known _ (.head _)) (known _ (.tail _ (.head _)))
  | identity g A => exact Entails.id
  | foL g A D B => exact Entails.foL (known _ (.head _))
  | freshL g n t D B => exact Entails.freshL (known _ (.head _))
  | equalL g t u D B => exact Entails.equalL (known _ (.head _))
  | rewriteForward g t u F D V B =>
    exact Entails.rewriteL (.forward F) (of_decide_eq_true allowed) (known _ (.head _))
  | rewriteBackward g t u F D V B =>
    exact Entails.rewriteL (.backward F) (of_decide_eq_true allowed) (known _ (.head _))
  | nablaL g A D B => exact Entails.nablaL (known _ (.head _))
  | generic g A B D => exact Entails.generic (known _ (.head _))
  | useCut g A B C V D => exact Entails.cut rfl (known _ (.head _)) (known _ (.tail _ (.head _)))
  | apply g V D A B =>
    exact (Prefix.applyTheorem (known _ (.head _)) (known _ (.tail _ (.head _)))).ofCutFree .full
  | instantiate m c => exact Prefix.substitution (known _ (.head _)) m

end Certificate.Reference
end Prefix
end Lucifer.Nominal
