import Logic.Certificate.CutElimination.Proof
import Logic.Certificate.Rule

namespace Logic.Certificate.CutElimination
open Formula

variable {m : Mode} {G H K D : Context} {A B C : Formula} {i j n : Nat}

/-- Branch height of actual inference trees. Every exchange is one rule,
    regardless of the permutation witnessing its side condition. -/
def Proof.height {G : Context} {A : Formula} : Proof m G A -> Nat
  | .id | .oneR | .topR | .zeroL => 1
  | .exchange _ p => p.height + 1
  | .oneL p => p.height + 1
  | .tensorL p => p.height + 1
  | .lolliR p => p.height + 1
  | .withL1 p => p.height + 1
  | .withL2 p => p.height + 1
  | .plusR1 p => p.height + 1
  | .plusR2 p => p.height + 1
  | .promote _ p => p.height + 1
  | .derelict p => p.height + 1
  | .weaken p => p.height + 1
  | .contract p => p.height + 1
  | .tensorR p q => max p.height q.height + 1
  | .lolliL p q => max p.height q.height + 1
  | .withR p q => max p.height q.height + 1
  | .plusL p q => max p.height q.height + 1
  | .cut _ p q => max p.height q.height + 1

theorem Proof.heightPositive (p : Proof m G A) : 0 < p.height := by
  cases p <;> exact Nat.succ_pos _

/-- Existential evidence only. No extraction from a proof in Prop is needed. -/
def Within (m : Mode) (n : Nat) (G : Context) (C : Formula) : Prop :=
  exists p : Proof m G C, p.height <= n

private theorem evidence (p : Logic.Derives m G A) : Nonempty (Proof m G A) := by
  induction p with
  | id => exact .intro .id
  | oneR => exact .intro .oneR
  | topR => exact .intro .topR
  | zeroL => exact .intro .zeroL
  | exchange r _ ih => exact ih.elim (fun x => .intro (.exchange r x))
  | oneL _ ih => exact ih.elim (fun x => .intro (.oneL x))
  | tensorR _ _ ih jh => exact ih.elim (fun x => jh.elim (fun y => .intro (.tensorR x y)))
  | tensorL _ ih => exact ih.elim (fun x => .intro (.tensorL x))
  | lolliR _ ih => exact ih.elim (fun x => .intro (.lolliR x))
  | lolliL _ _ ih jh => exact ih.elim (fun x => jh.elim (fun y => .intro (.lolliL x y)))
  | withL1 _ ih => exact ih.elim (fun x => .intro (.withL1 x))
  | withL2 _ ih => exact ih.elim (fun x => .intro (.withL2 x))
  | withR _ _ ih jh => exact ih.elim (fun x => jh.elim (fun y => .intro (.withR x y)))
  | plusR1 _ ih => exact ih.elim (fun x => .intro (.plusR1 x))
  | plusR2 _ ih => exact ih.elim (fun x => .intro (.plusR2 x))
  | plusL _ _ ih jh => exact ih.elim (fun x => jh.elim (fun y => .intro (.plusL x y)))
  | promote r _ ih => exact ih.elim (fun x => .intro (.promote r x))
  | derelict _ ih => exact ih.elim (fun x => .intro (.derelict x))
  | weaken _ ih => exact ih.elim (fun x => .intro (.weaken x))
  | contract _ ih => exact ih.elim (fun x => .intro (.contract x))
  | cut r _ _ ih jh => exact ih.elim (fun x => jh.elim (fun y => .intro (.cut r x y)))

theorem within_iff : (exists n, Within m n G A) <-> Logic.Derives m G A := by
  constructor
  . intro bounded
    let .intro _ (.intro p _) := bounded
    exact p.derivation
  . intro d
    let .intro p := evidence d
    exact .intro p.height (.intro p (Nat.le_refl _))

theorem Within.mono (p : Within m i G A) (le : i <= j) : Within m j G A :=
  let .intro t h := p
  .intro t (Nat.le_trans h le)

theorem Within.exchange (p : Within m n G A) (r : G.Perm H) : Within m (n+1) H A :=
  let .intro t h := p
  .intro (.exchange r t) (Nat.succ_le_succ h)

theorem Within.withRight (p : Within m i G A) (q : Within m j G B) :
    Within m (max i j + 1) G (A & B) :=
  let .intro x hx := p
  let .intro y hy := q
  .intro (.withR x y) (Nat.succ_le_succ (Nat.max_le.mpr
      (.intro (Nat.le_trans hx (Nat.le_max_left _ _)) (Nat.le_trans hy (Nat.le_max_right _ _)))))

/-- Classify each original occurrence without changing or reboxing it. -/
def linear (G : Context) : Context := G.filter (fun a => !isBang a)
def persistent (G : Context) : Context := G.filter isBang

theorem classify (G : Context) :
    G.Perm (linear G ++ persistent G) /\ Reusable (persistent G) /\
      (forall a, List.Mem a (linear G) -> isBang a = false) := by
  refine .intro ?_ (.intro ?_ ?_)
  . unfold linear persistent
    induction G with
    | nil => exact .nil
    | cons a G ih =>
      cases h : isBang a with
      | false =>
        simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
          List.cons_append]
        exact .cons a ih
      | true =>
        simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
        exact (List.Perm.cons a ih).trans List.perm_middle.symm
  . rw [<- reusableCheck, List.all_eq_true]
    exact fun _ ha => (List.mem_filter.mp ha).2
  . intro a mem
    exact (Bool.not_eq_true' (isBang a)).mp (List.mem_filter.mp mem).2

/-- The accumulator may already be arbitrarily permuted. This lets each
    recursive step spend just one exchange and one contraction. Delay the
    requested output permutation until all shared pairs have been consumed. -/
private theorem mergeCopies (r : Reusable D) (p : Within m n H C)
    (input : H.Perm (D ++ D ++ G)) (output : (D ++ G).Perm K) :
    Within m (n + 2 * D.length + 1) K C := by
  induction D generalizing G H n with
  | nil =>
    exact p.exchange (input.trans output)
  | cons a D ih =>
    let .intro b eq := r (List.mem_cons_self ..)
    subst a
    have front : H.Perm ((!b) :: (!b) :: (D ++ D ++ G)) := by
      apply input.trans
      simp only [List.cons_append, List.append_assoc]
      exact .cons _ List.perm_middle
    let .intro t ht := p.exchange front
    have short : Within m (n+2) ((!b) :: (D ++ D ++ G)) C :=
      .intro (.contract t) (Nat.succ_le_succ ht)
    have next := ih (G := (!b) :: G) r.tail short List.perm_middle.symm
      (List.perm_middle.trans output)
    rw [List.length_cons, Nat.mul_succ]
    rwa [<- Nat.add_assoc n, Nat.add_right_comm n (2 * D.length) 2]

/-- Tensor partitions the linear inputs and shares only a reusable zone.
    The bound includes the final permutation to any chosen representative. -/
theorem Within.sharedTensor (p : Within m i (G ++ D) A) (q : Within m j (H ++ D) B)
    (r : Reusable D) (split : K.Perm (G ++ H)) :
    Within m (max i j + 2 * D.length + 2) (K ++ D) (A ** B) := by
  let .intro x hx := p
  let .intro y hy := q
  have pair : Within m (max i j + 1) ((G ++ D) ++ (H ++ D)) (A ** B) :=
    .intro (.tensorR x y) (Nat.succ_le_succ (Nat.max_le.mpr
      (.intro (Nat.le_trans hx (Nat.le_max_left _ _)) (Nat.le_trans hy (Nat.le_max_right _ _)))))
  have input : ((G ++ D) ++ (H ++ D)).Perm (D ++ D ++ (G ++ H)) := by
    have swap : ((G ++ D) ++ (H ++ D)).Perm ((D ++ G) ++ (D ++ H)) :=
      List.Perm.append List.perm_append_comm List.perm_append_comm
    apply swap.trans
    have middle : (G ++ D).Perm (D ++ G) := List.perm_append_comm
    simpa only [List.append_assoc] using (middle.append_right H).append_left D
  have result := mergeCopies r pair input (List.perm_append_comm.trans (split.symm.append_right D))
  rwa [Nat.add_right_comm (max i j) 1] at result

/-- Height counts explicit exchanges. Even permuting a reusable assumption
    past one atom can affect a strict height budget. -/
theorem exchangeCost (i : Nat) (B : Formula) :
    Within .free 2 [!B, atom i] (atom i) /\
    Not (Within .free 2 [atom i, !B] (atom i)) := by
  refine .intro (.intro (.weaken .id) (Nat.le_refl _)) ?_
  intro short
  let .intro t ht := short
  suffices lower : forall {X} (p : Proof .free X (atom i)), X = [atom i, !B] ->
      p.height <= 2 -> False from lower t rfl ht
  intro X p eq lim
  cases p with
  | exchange perm child =>
    subst X
    have small : child.height <= 1 := Nat.le_of_succ_le_succ lim
    have leaf {X} (p : Proof .free X (atom i)) (bound : p.height <= 1) :
        X = [atom i] \/ List.Mem zero X := by
      cases p with
      | id => exact .inl rfl
      | zeroL => exact .inr (.head _)
      | cut mode => cases mode
      | exchange _ q | oneL q | tensorL q | withL1 q | withL2 q
      | derelict q | weaken q | contract q =>
        exact False.elim (Nat.not_le_of_gt q.heightPositive (Nat.le_of_succ_le_succ bound))
      | lolliL q _ | plusL q _ =>
        have h := Nat.le_of_succ_le_succ bound
        exact False.elim (Nat.not_le_of_gt q.heightPositive (Nat.le_trans (Nat.le_max_left _ _) h))
    cases leaf child small with
    | inl sing =>
      have len := perm.length_eq
      rw [sing] at len
      cases len
    | inr bottom =>
      have bad := perm.mem_iff.mp bottom
      cases bad with
      | tail _ bad =>
        cases bad with
        | tail _ bad => cases bad
  | cut mode => cases mode
  | _ => cases eq

end Logic.Certificate.CutElimination
