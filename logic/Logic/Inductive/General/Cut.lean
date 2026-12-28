import Logic.Inductive.General.Context

namespace Logic.Inductive.General
open Phase

namespace Phase.Below

theorem refl (x : Pred) : Below x x := fun _ h => h

theorem trans {x y z : Pred} (h : Below x y) (k : Below y z) : Below x z :=
  fun g hg => k g (h g hg)

end Phase.Below

/-- Soundness in the continuation model. Its definition uses cut-free proofs
    only, and its construction does not import any cut-elimination theorem. -/
theorem continuationSoundness {m g c} (d : Derives m g c) : Below (context g) c.interp := by
  induction d with
  | id => rw [contextSingleton]; exact Below.refl _
  | exchange p _ ih => rw [<- contextPerm p]; exact ih
  | oneR => exact Below.refl _
  | oneL _ ih => rw [context, Formula.interp, tensorUnit (contextClosed _)]; exact ih
  | tensorR _ _ ih1 ih2 => rw [contextAppend]; exact tensorMono ih1 ih2
  | tensorL _ ih => rw [context, Formula.interp, tensorAssoc]; exact ih
  | lolliR _ ih => exact (residual (Formula.closed _)).mp ih
  | @lolliL g d a b c _ _ ih1 ih2 =>
    rw [context, contextAppend, <- tensorAssoc, tensorComm (Formula.interp (.lolli a b))]
    have eval : Below (tensor a.interp (hom a.interp b.interp)) b.interp :=
      (residual b.closed).mpr (Below.refl _)
    exact (tensorMono ((tensorMono ih1 (Below.refl _)).trans eval) (Below.refl _)).trans ih2
  | withR _ _ ih1 ih2 => exact meetGlb.mpr (.intro ih1 ih2)
  | withL1 _ ih => exact (tensorMono (fun _ h => h.left) (Below.refl _)).trans ih
  | withL2 _ ih => exact (tensorMono (fun _ h => h.right) (Below.refl _)).trans ih
  | plusR1 _ ih => exact fun g hg => enter (.inl (ih g hg))
  | plusR2 _ ih => exact fun g hg => enter (.inr (ih g hg))
  | @plusL g a b c _ _ ih1 ih2 =>
    rw [context, tensorComm]
    apply (residual c.closed).mpr
    apply (joinLub (closedHom (context g) c.closed)).mpr
    rw [context, tensorComm] at ih1 ih2
    exact .intro ((residual c.closed).mp ih1) ((residual c.closed).mp ih2)
  | topR => exact fun _ _ => True.intro
  | @zeroL g c =>
    rw [context, tensorComm]
    apply (residual c.closed).mpr
    exact closeLeast (closedHom (context g) c.closed) (fun _ h => h.elim)
  | promote h _ ih => exact (contextReusable h).trans (boxMono ih)
  | derelict _ ih => exact (tensorMono (unbox (Formula.closed _)) (Below.refl _)).trans ih
  | weaken _ ih =>
    rw [context, Formula.interp]
    refine Below.trans (tensorMono (boxDrop _) (Below.refl _)) ?_
    rw [tensorUnit (contextClosed _)]
    exact ih
  | contract _ ih =>
    rw [context, Formula.interp]
    refine Below.trans (tensorMono (boxCopy _) (Below.refl _)) ?_
    rw [tensorAssoc]
    exact ih
  | @muR g b _ ih =>
    rw [b.interpFill] at ih
    exact ih.trans (leastFold b.interpMono)
  | @muL g b i c _ _ ih1 ih2 =>
    rw [contextSingleton, b.interpFill] at ih1
    exact (tensorMono (leastInduction (.intro i i.fundamental) ih1) (Below.refl _)).trans ih2
  | cut _ _ _ ih1 ih2 =>
    rw [contextAppend]
    exact (tensorMono ih1 (Below.refl _)).trans ih2

/-- General invariant cut elimination for the positive fixed-point fragment.
    This is an existence theorem in Prop, not an executable cut elimination procedure. -/
theorem cutElimination {g c} (d : Provable g c) : CutFree g c :=
  c.reflects (continuationSoundness d g (contextIdentity g))

theorem Derives.toFull {m g c} (d : Derives m g c) : Provable g c := by
  induction d with
  | id => exact .id
  | exchange p _ ih => exact .exchange p ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih1 ih2 => exact .tensorR ih1 ih2
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih1 ih2 => exact .lolliL ih1 ih2
  | withR _ _ ih1 ih2 => exact .withR ih1 ih2
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih1 ih2 => exact .plusL ih1 ih2
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote h _ ih => exact .promote h ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | muR _ ih => exact .muR ih
  | muL _ _ ih1 ih2 => exact .muL ih1 ih2
  | cut _ _ _ ih1 ih2 => exact .cut rfl ih1 ih2

theorem cutAdmissible {g d a c} (p : CutFree g a) (q : CutFree (a :: d) c) :
    CutFree (g ++ d) c := cutElimination (.cut rfl p.toFull q.toFull)

theorem provableIffCutFree {g c} : Provable g c <-> CutFree g c :=
  .intro cutElimination Derives.toFull

theorem continuationComplete {g c} (h : Below (context g) c.interp) : CutFree g c :=
  c.reflects (h g (contextIdentity g))

theorem continuationValidIffCutFree {g c} : Below (context g) c.interp <-> CutFree g c :=
  .intro continuationComplete continuationSoundness

/-- Fold and unfold are both derivable; the induction rule is stronger than
    just adding these two sequents as axioms. -/
theorem fold (b : Body) : CutFree [b.fill (.mu b)] (.mu b) := .muR .id

theorem unfold (b : Body) : CutFree [.mu b] (b.fill (.mu b)) :=
  .muL (b.mapProof (fold b)) .id

theorem induction (b : Body) {i} (step : CutFree [b.fill i] i) : CutFree [.mu b] i :=
  .muL step .id

end Logic.Inductive.General
