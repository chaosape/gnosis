import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InversionPhase

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
open Witness (Ready)
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}

/-- At a choice we may stop, or cross it and require another fully
    inverted phase in every premise. Exchange never spends a choice. -/
abbrev Below (n : Nat) {P G} (h : History S N P G) (g : Context S N P G)
    (c : Formula S N P G) :=
  { p : Tree .free h g c // p.check = true /\
    (!descend (some n) || p.inversionOK (nextDepth (some n))) = true }

abbrev Children (S : Signature) (N : List (Ty S.arity)) (n : Nat) :=
  forall {P G} {h : History S N P G} {g c}, Free h g c -> Below n h g c

variable {n : Nat}

private theorem both {x y z : Bool} (l : (x || y) = true) (r : (x || z) = true) :
    (x || (y && z)) = true := by
  cases x <;> simp_all

def visit (go : Children S N n) {P G} {h : History S N P G} {g c}
    (p : Tree .free h g c) (ok : p.check = true) (s : stable g c = true) :
    Output n h g c := by
  match p with
  | .cut _ _ => cases ok
  | .oneR => exact .mk (.oneR) (.intro ok rfl)
  | .topR => exact .mk (.topR) (.intro ok rfl)
  | .zeroL => exact .mk (.zeroL) (.intro ok rfl)
  | .id => exact .mk (.id) (.intro ok s)
  | .facts e => exact .mk (.facts e) (.intro ok s)
  | .absurdFacts e => exact .mk (.absurdFacts e) (.intro ok s)
  | .exchange e p =>
    let x := visit go p ok ((stable_perm e).trans s)
    exact .mk (.exchange e x.val) x.property
  | .oneL _ | .tensorL _ | .plusL _ _ | .exL _ | .exPredL _ => cases s
  | .lolliR _ | .withR _ _ | .allR _ | .allPredR _ =>
    simp only [stable, right, Bool.or_true, Bool.not_true, Bool.false_eq_true] at s
  | .promote _ =>
    have reusableOk := (Bool.and_eq_true_iff.mp ok).1
    simp only [stable, right, reusableOk, Bool.or_true, Bool.not_true, Bool.false_eq_true] at s
  | .tensorR p q =>
    have ok := Bool.and_eq_true_iff.mp ok
    let x := go (.mk p ok.1)
    let y := go (.mk q ok.2)
    exact .mk (.tensorR x.val y.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro x.property.1 y.property.1))
      (Bool.and_eq_true_iff.mpr (.intro s (both x.property.2 y.property.2))))
  | .lolliL p q =>
    have ok := Bool.and_eq_true_iff.mp ok
    let x := go (.mk p ok.1)
    let y := go (.mk q ok.2)
    exact .mk (.lolliL x.val y.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro x.property.1 y.property.1))
      (Bool.and_eq_true_iff.mpr (.intro s (both x.property.2 y.property.2))))
  | .withL1 p =>
    let x := go (.mk p ok)
    exact .mk (.withL1 x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .withL2 p =>
    let x := go (.mk p ok)
    exact .mk (.withL2 x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .plusR1 p =>
    let x := go (.mk p ok)
    exact .mk (.plusR1 x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .plusR2 p =>
    let x := go (.mk p ok)
    exact .mk (.plusR2 x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .derelict p =>
    let x := go (.mk p ok)
    exact .mk (.derelict x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .weaken p =>
    let x := go (.mk p ok)
    exact .mk (.weaken x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .contract p =>
    let x := go (.mk p ok)
    exact .mk (.contract x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .allL t p =>
    let x := go (.mk p ok)
    exact .mk (.allL t x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .exR t p =>
    let x := go (.mk p ok)
    exact .mk (.exR t x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .allPredL value p =>
    let x := go (.mk p ok)
    exact .mk (.allPredL value x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .exPredR value p =>
    let x := go (.mk p ok)
    exact .mk (.exPredR value x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .blockR p =>
    let x := go (.mk p ok)
    exact .mk (.blockR x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .blockL p =>
    let x := go (.mk p ok)
    exact .mk (.blockL x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .factR e p =>
    have ok := Bool.and_eq_true_iff.mp ok
    let x := go (.mk p ok.2)
    exact .mk (.factR e x.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro ok.1 x.property.1))
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .factL f p =>
    let x := go (.mk p ok)
    exact .mk (.factL f x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .contractFact f p =>
    let x := go (.mk p ok)
    exact .mk (.contractFact f x.val) (.intro
      x.property.1
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
  | .rewrite e p =>
    have ok := Bool.and_eq_true_iff.mp ok
    let x := go (.mk p ok.2)
    exact .mk (.rewrite e x.val) (.intro
      (Bool.and_eq_true_iff.mpr (.intro ok.1 x.property.1))
      (Bool.and_eq_true_iff.mpr (.intro s x.property.2)))
termination_by structural p

/-- No depth bound limits an inversion phase. The argument counts
    only how many choices to cross along each branch after that phase. -/
def arrange (ready : Ready S N) : (n : Nat) -> {P : List (List (Ty S.arity))} ->
    {G : List (Ty S.arity)} -> {h : History S N P G} -> {g : Context S N P G} ->
    {c : Formula S N P G} -> Free h g c -> Output n h g c
  | 0, _, _, _, _, _, p =>
    phase ready (fun q s => visit (n := 0) (fun x => .mk x.val (.intro x.property rfl)) q.val q.property s) p
  | n + 1, _, _, _, _, _, p =>
    phase ready (fun q s => visit (n := n + 1) (fun x => arrange ready n x) q.val q.property s) p

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
