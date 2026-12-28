import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CaptureFrames

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private def doubleCut (v : Skeleton) (n : Nat) (q : Skeleton) :=
  Skeleton.cut v (.exchange (.front n) (.cut v q))

private theorem headCopy {caps : Wires} {a} (hd : ReusableHead a)
    (v : Tree .full h (types caps) a) (gen : Generator v) (q : Skeleton) :
    reusable (types caps) = true /\
    v.shape.consume (collapse hd q) 0 =
      contractList (flags (types caps)) (doubleCut v.shape caps.length q) := by
  have width : (types caps).length = caps.length := List.length_map _
  cases hd with
  | box b =>
    let .intro legal (.intro r eq) := gen.1 b rfl
    refine .intro legal ?_
    rw [eq]
    simp [collapse, consume.eq_def, produce, principal, doubleCut, flags, types]
  | fact f =>
    let .intro legal (.intro tags eq) := gen.2 f rfl
    refine .intro legal ?_
    rw [eq, tags, width]
    rfl

private theorem tailCopy {a : Formula S N P G} (hd : ReusableHead a) (v q : Skeleton) (j : Nat) :
    v.consume (collapse hd q) (j + 1) =
      exchange (.reverse (.front v.width)) (collapse hd
        (exchange (.swapBlocks v.width 2) (v.consume q (j+2)))) := by
  cases hd <;> rfl

private theorem freeCopy {a : Formula S N P G} (hd : ReusableHead a) (q : Skeleton) :
    (collapse hd q).active = q.active := by cases hd <;> rfl

private theorem runCopy {a : Formula S N P G} (hd : ReusableHead a) :
    SweepWrapper (collapse hd) := by cases hd <;> exact .mk (fun _ => rfl) (fun _ => rfl)

private theorem headDrop {caps : Wires} {a} (hd : ReusableHead a)
    (v : Tree .full h (types caps) a) (gen : Generator v) (q : Skeleton) :
    reusable (types caps) = true /\ v.shape.consume (discard hd q) 0 = weakenList (flags (types caps)) q := by
  cases hd with
  | box b =>
    let .intro legal (.intro r eq) := gen.1 b rfl
    exact .intro legal (by rw [eq]; rfl)
  | fact f =>
    let .intro legal (.intro tags eq) := gen.2 f rfl
    exact .intro legal (by rw [eq,tags]; simp [discard, consume.eq_def, Skeleton.pure])

private theorem tailDrop {a : Formula S N P G} (hd : ReusableHead a) (v q : Skeleton) (j : Nat) :
    v.consume (discard hd q) (j + 1) =
      exchange (.reverse (.front v.width)) (discard hd (v.consume q j)) := by
  cases hd <;> rfl

private theorem runDrop {a : Formula S N P G} (hd : ReusableHead a) :
    SweepWrapper (discard hd) := by cases hd <;> exact .mk (fun _ => rfl) (fun _ => rfl)

def Arrival (I : Assignment h) (c : Formula S N P G) (g : Wires) (bound : Nat) (run : Skeleton) :=
  Exists fun z => run.Evaluates z /\ Exists fun t : Framed I c g z => t.cost <= bound

private theorem packLeaf {I : Assignment h} {g c} (k : Wires) (t : Tree .full h g c)
    (eq : g = types k) (valid : GeneratorValid I t) :
    Exists fun f : Framed I c k t.shape => f.cost = 0 := by
  subst g
  exact .intro (.leaf t valid rfl) rfl

private theorem finishLeaf {I : Assignment h} {g c} (t : Tree .full h g c)
    (good : GeneratorValid I t) (w : Wires) (ctx : g = types w) : Arrival I c w 0 t.shape := by
  let .intro ok (.intro n done) := (I c).membersTerminate t (good .empty trivial trivial)
  have ev : t.shape.Evaluates (t.reduce n).val.shape := .intro n
    (.intro (t.shape_reduce n ok).symm ((t.reduce n).val.shape_active.trans done))
  have nv : GeneratorValid I (t.reduce n).val :=
    good.of_results (t.reduceAccepted _ ok) ev.sameResults
  let .intro f cost := packLeaf w _ ctx nv
  exact .intro _ (.intro ev (.intro f (Nat.le_of_eq cost)))

private theorem routeBounded {I : Assignment h} {caps : Wires} {a c} (v : Tree .full h (types caps) a)
    (vm : (I a).predicate v) (gen : Generator v) (vf : v.hasCut = false)
    (nonId : Not (v.shape = .id)) {n : Nat} (budget : credits caps < n)
    (w l : Nat) : forall {g rest q} (i : Focus (a,n) g rest) (t : Framed I c g q),
    q.active = false -> t.cost = w -> t.depth = l ->
    Arrival I c (caps ++ rest) t.cost (v.shape.consume q i.index) := by
  induction w using Nat.strongRecOn generalizing l with
  | ind w weights =>
   induction l using Nat.strongRecOn with
   | ind l depths =>
    intro g rest q i t free hw hl
    have recur {gs rs z} (mark : Focus (a,n) gs rs) (f : Framed I c gs z) (fz : z.active = false)
        (small : f.cost < t.cost \/ (f.cost = t.cost /\ f.depth < t.depth)) :
        Arrival I c (caps ++ rs) f.cost (v.shape.consume z mark.index) := by
      cases small with
      | inl less => exact weights _ (by omega) _ mark f fz rfl rfl
      | inr pair => exact depths _ (by omega) mark f fz (pair.1.trans hw) rfl
    have va := ((I a).membersTerminate _ vm).1
    have width : v.shape.width = caps.length := (Tree.shape_width v).trans (List.length_map _)
    have ev : v.shape.Evaluates v.shape := .done (v.shape_active.trans vf)
    cases t with
    | leaf base vb hb =>
      cases hb
      let mark := i.map Prod.fst
      have fb := base.shape_active.symm.trans free
      have valid : GeneratorValid I (v.consumerCut base mark).tree := vb.focused v mark vm (gen.admissible vf) vf fb nonId
      have done := finishLeaf _ valid (caps ++ rest) (List.map_append.symm)
      have form := (Tree.shape_consumerCut v base mark va ((I c).membersTerminate _ (vb .empty trivial trivial)).1 vf fb).trans
        (congrArg (v.shape.consume base.shape) (Focus.index_map i Prod.fst))
      exact (congrArg (Arrival I c (caps ++ rest) 0) form).mp done
    | perm perm child =>
      let back := perm.pullback i
      let .intro z (.intro ez (.intro r bound)) :=
        recur back.selected child free (.inr (.intro rfl (Nat.lt_succ_self _)))
      let routed := Framed.perm (back.exchange.appendLeft caps) r
      have rewrite := perm.route_pull i
      change Arrival _ _ _ _ (v.shape.consume (.exchange perm.route _) i.index)
      rw [consume.eq_def]
      change Arrival _ _ _ _ (exchange (Route.under _ (perm.route.pull i.index).2)
        (v.shape.consume _ (perm.route.pull i.index).1))
      rw [rewrite]
      refine .intro _ (.intro ?_ (.intro routed bound))
      simpa only [Permutation.route_left, width] using ez.exchange (back.exchange.appendLeft caps).route
    | @drop b m ds raw hd child =>
      have fc : raw.active = false := (runDrop hd).active raw |>.symm.trans free
      cases i with
      | head =>
        let .intro legal out := headDrop hd v gen raw
        let .intro frame cost := Framed.discardCaptures caps legal child
        change Arrival _ _ _ _ (v.shape.consume (discard hd raw) 0)
        rw [out]
        have inactive (xs : List Bool) : (weakenList xs raw).active = false := by
          induction xs with
          | nil => exact fc
          | cons b _ ih => cases b <;> exact ih
        exact .intro _ (.intro (.done (inactive _)) (.intro frame (Nat.le_of_eq cost)))
      | tail j =>
        rename_i remainder
        let .intro z (.intro ez (.intro f bound)) :=
          recur j child fc (.inr (.intro rfl (Nat.lt_succ_self _)))
        let outer := (Permutation.pullFront (b,m) caps remainder).reverse
        let result := Framed.perm outer (Framed.drop hd f)
        change Arrival _ _ _ _ (v.shape.consume (discard hd raw) (j.index + 1))
        rw [tailDrop]
        refine .intro _ (.intro ?_ (.intro result bound))
        simpa only [outer, Permutation.route_reverse, Permutation.route_pullFront, width]
          using ((runDrop hd).eval ez).exchange outer.route
    | @copy b m ds raw hd child =>
      have fc := (freeCopy hd raw).symm.trans free
      cases i with
      | tail j =>
        rename_i remainder
        let .intro z (.intro ez (.intro f bound)) :=
          recur (.tail (.tail j)) child fc (by
            simp only [Framed.cost, Framed.depth]; omega)
        let arranged := Framed.perm (Permutation.swapPrefix caps [(b,m),(b,m)] remainder) f
        let copy := Framed.copy hd arranged
        let outer := (Permutation.pullFront (b,m) caps remainder).reverse
        let result := Framed.perm outer copy
        change Arrival _ _ _ _ (v.shape.consume (collapse hd raw) (j.index + 1))
        rw [tailCopy]
        refine .intro _ (.intro ?_ (.intro result (Nat.add_le_add_left bound m)))
        have run := (((runCopy hd).eval (ez.exchange (Permutation.swapPrefix caps [(b,m),(b,m)] remainder).route))).exchange outer.route
        simpa only [outer, Permutation.route_reverse, Permutation.route_pullFront, Permutation.route_swapPrefix,
          width, List.length_cons, List.length_nil, Focus.index] using run
      | head =>
        have principalStep := headCopy hd v gen raw
        let .intro z (.intro ez (.intro f bound)) :=
          recur .head child fc (.inl (by simp only [Framed.cost]; omega))
        let select := Permutation.pullFront (a,n) caps rest
        let second := Framed.perm select f
        have sf : (exchange select.route z).active = false := ez.free
        let .intro y (.intro ey (.intro f' bound')) :=
          recur .head second sf (.inl (by simp only [second, Framed.cost]; omega))
        let .intro out cost := Framed.merge caps principalStep.1 f'
        have interaction (s : Skeleton) : interact v.shape s = v.shape.consume s 0 := by
          unfold interact; split <;> simp_all
        have firstRun : (Skeleton.cut v.shape raw).Evaluates z :=
          (evaluates_cut_iff ev (.done fc) z).mpr (by rwa [interaction])
        have selectedRun := firstRun.exchange select.route
        have lastRun : (Skeleton.cut v.shape (.exchange select.route (.cut v.shape raw))).Evaluates y :=
          (evaluates_cut_iff ev selectedRun y).mpr (by rwa [interaction])
        change Arrival _ _ _ _ (v.shape.consume (collapse hd raw) 0)
        rw [principalStep.2]
        refine .intro _ (.intro ?_ (.intro out ?_))
        . rw [Permutation.route_pullFront] at lastRun
          exact (SplitUse.contractionWrapper _).eval lastRun
        . change _ <= n + child.cost
          change f'.cost <= f.cost at bound'
          omega

/-- Route one marked supplier through the pending exchanges and contractions.
    Replacing a copied wire creates one contraction per capture. Their total
    credit is strictly below that of the selected wire. This pays for routing
    both copies, even when the first routing creates new structural nodes. -/
theorem Framed.route {I : Assignment h} {caps : Wires} {a c} (v : Tree .full h (types caps) a)
    (vm : (I a).predicate v) (gen : Generator v) (vf : v.hasCut = false)
    (nonId : Not (v.shape = .id)) {n : Nat} (budget : credits caps < n)
    {g rest q} (i : Focus (a,n) g rest) (t : Framed I c g q) (free : q.active = false) :
    Arrival I c (caps ++ rest) t.cost (v.shape.consume q i.index) :=
  routeBounded v vm gen vf nonId budget _ _ i t free rfl rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
