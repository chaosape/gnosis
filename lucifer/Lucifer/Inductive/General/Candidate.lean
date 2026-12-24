import Lucifer.Inductive.General.Phase

namespace Lucifer.Inductive.General.Phase
namespace Candidate

variable {a b : Formula} {x y : Pred}

theorem proof (a : Formula) : Candidate a (fun g => CutFree g a) :=
  .mk (closedProof a) .id (fun _ h => h)

theorem one : Candidate .one unit where
  closed := closedClose _
  identity := by
    intro d c k
    exact .oneL (k [] rfl)
  reflects := closeLeast (closedProof _) (fun g h => by subst g; exact .oneR)

theorem zero : Candidate .zero bottom where
  closed := closedClose _
  identity := fun _ _ _ => .zeroL
  reflects := closeLeast (closedProof _) (fun _ h => h.elim)

theorem top : Candidate .top greatest where
  closed := closedTop
  identity := True.intro
  reflects := fun _ _ => .topR

theorem tensor (ha : Candidate a x) (hb : Candidate b y) :
    Candidate (.tensor a b) (Phase.tensor x y) where
  closed := closedClose _
  identity := closedRule (closedClose _) (fun _ _ h => .tensorL h)
    (enter (.intro [a] (.intro [b] (.intro rfl (.intro ha.identity hb.identity)))))
  reflects := closeLeast (closedProof _) (by
    intro g h
    let .intro d (.intro e (.intro eq (.intro hd he))) := h
    subst g
    exact .tensorR (ha.reflects _ hd) (hb.reflects _ he))

theorem conj (ha : Candidate a x) (hb : Candidate b y) :
    Candidate (.conj a b) (meet x y) where
  closed := closedMeet ha.closed hb.closed
  identity := .intro (closedRule ha.closed (fun _ _ h => .withL1 h) ha.identity)
    (closedRule hb.closed (fun _ _ h => .withL2 h) hb.identity)
  reflects := fun g h => .withR (ha.reflects g h.left) (hb.reflects g h.right)

theorem plus (ha : Candidate a x) (hb : Candidate b y) :
    Candidate (.plus a b) (join x y) where
  closed := closedClose _
  identity := fun _ _ k => .plusL (k [a] (.inl ha.identity)) (k [b] (.inr hb.identity))
  reflects := closeLeast (closedProof _) (fun g h => h.elim
    (fun h => .plusR1 (ha.reflects g h)) (fun h => .plusR2 (hb.reflects g h)))

theorem lolli (ha : Candidate a x) (hb : Candidate b y) :
    Candidate (.lolli a b) (hom x y) where
  closed := closedHom x hb.closed
  identity := by
    intro g hg
    apply hb.closed
    intro d c k
    have h : CutFree (.lolli a b :: (g ++ d)) c :=
      .lolliL (ha.reflects g hg) (k [b] hb.identity)
    exact .exchange (by simpa only [List.append_assoc, List.cons_append,
      List.nil_append] using (List.perm_middle (a := Formula.lolli a b)).symm) h
  reflects := fun g h => .lolliR (hb.reflects _ (h [a] ha.identity))

theorem bang (ha : Candidate a x) : Candidate (.bang a) (box x) where
  closed := closedClose _
  identity := enter (.intro (Reusable.cons Reusable.nil)
    (closedRule ha.closed (fun _ _ h => .derelict h) ha.identity))
  reflects := closeLeast (closedProof _) (fun g h => .promote h.left (ha.reflects g h.right))

/-- The fixed-point case permits arbitrary formula witnesses for candidates.
    Functoriality supplies an invariant F(I), not a smaller cut formula. -/
theorem mu (b : Body) (f : Pred -> Pred) (mono : Monotone f)
    (body : forall {i x}, Candidate i x -> Candidate (b.fill i) (f x)) :
    Candidate (.mu b) (least f) where
  closed := closedLeast f
  identity := by
    intro x hx pre
    let .intro i hi := hx
    have bi := body hi
    have step : CutFree [b.fill i] i := hi.reflects _ (pre _ bi.identity)
    apply hi.closed
    intro d c k
    exact .muL (b.mapProof step) (k _ (pre _ bi.identity))
  reflects := by
    let p : Pred := fun g => CutFree g (.mu b)
    have bp : Candidate (b.fill (.mu b)) (f p) := body (proof _)
    have sub : Below (f p) p := fun g h => .muR (bp.reflects g h)
    have pre : Below (f (f p)) (f p) := mono sub
    exact fun g h => sub g (h (f p) (.intro _ bp) pre)

end Candidate
end Lucifer.Inductive.General.Phase
