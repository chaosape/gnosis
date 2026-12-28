import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostEvaluation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value

def Bound (v : Value) (n : Nat) := forall i, v.has (.tick i) -> i <= n
def FiniteCost (v : Value) := Exists (Bound v)

theorem empty_bound : Bound empty 0 := by
  rintro i (h | h)
  . cases h; exact Nat.le_refl _
  . cases h

theorem unit_bound : Bound unit 1 := by
  rintro i (h | h) <;> cases h <;> decide

theorem Bound.pay {x y a b} (hx : Bound x a) (hy : Bound y b) : Bound (pay x y) (a+b) := by
  intro n h
  let .intro i (.intro j (.intro hi (.intro hj e))) := h
  rw [e]
  exact Nat.add_le_add (hx _ hi) (hy _ hj)

theorem FiniteCost.pay {x y} (hx : FiniteCost x) (hy : FiniteCost y) : FiniteCost (pay x y) := by
  let .intro _ a := hx
  let .intro _ b := hy
  exact .intro _ (a.pay b)

theorem FiniteCost.join {x y} (hx : FiniteCost x) (hy : FiniteCost y) : FiniteCost (join x y) := by
  let .intro i a := hx
  let .intro j b := hy
  exact .intro (max i j) (fun n h => h.elim
    (fun l => Nat.le_trans (a n l) (Nat.le_max_left _ _))
    (fun r => Nat.le_trans (b n r) (Nat.le_max_right _ _)))

theorem FiniteCost.lam {f : Value -> Value} (hf : FiniteCost (f empty)) :
    FiniteCost (lam f) := FiniteCost.pay (.intro _ unit_bound) hf

theorem FiniteCost.pair {x y} (hx : FiniteCost x) (hy : FiniteCost y) :
    FiniteCost (pair x y) := hx.pay hy

/-- Closure under union handles either branch of a case. Extra finite
    charges do not change how a value behaves under elimination. -/
structure Candidate where
  mem : Value -> Prop
  neutral : mem empty
  finite : forall {v}, mem v -> FiniteCost v
  extra : forall {x y}, FiniteCost x -> mem y -> mem (pay x y)
  branch : forall {x y}, mem x -> mem y -> mem (join x y)

namespace Candidate

def base : Candidate where
  mem := FiniteCost
  neutral := .intro _ empty_bound
  finite h := h
  extra := FiniteCost.pay
  branch := FiniteCost.join

theorem join_app (x y z : Value) : app (join x y) z = join (app x z) (app y z) := by
  apply Value.ext
  . rintro t (rfl | h)
    . exact Value.base _
    let .intro s (.intro hs a) := h
    cases a with
    | inl l => exact .inl (.inr (.intro s (.intro hs l)))
    | inr r => exact .inr (.inr (.intro s (.intro hs r)))
  . rintro t (h | h) <;> apply app_mono _ (Value.refl z) t h
    . exact fun _ h => .inl h
    . exact fun _ h => .inr h

theorem empty_app (x : Value) : app empty x = empty := by
  apply Value.ext _ (bottom _)
  rintro t (rfl | h)
  . exact Value.base _
  let .intro _ (.intro _ a) := h
  cases a <;> contradiction

def arrow (a b : Candidate) : Candidate where
  mem v := FiniteCost v /\ forall x, a.mem x -> b.mem (app v x)
  neutral := .intro base.neutral (fun x _ => by rw [empty_app]; exact b.neutral)
  finite h := h.1
  extra hx h := .intro (hx.pay h.1) h.2
  branch h k := .intro (h.1.join k.1) (fun x hx => by
    rw [join_app]; exact b.branch (h.2 x hx) (k.2 x hx))

theorem abstractBody {a b : Candidate} {f} (hf : Continuous f)
    (h : forall x, a.mem x -> b.mem (f x)) : (arrow a b).mem (lam f) :=
  .intro (b.finite (h empty a.neutral)).lam (fun x hx => by rw [beta hf]; exact h x hx)

private theorem recover {x y : Value} {tag} (h : forall t, x.has (tag t) = y.has t) :
    project tag x = y := by
  apply Value.ext
  . rintro t (rfl | ht)
    . exact y.base
    . exact Eq.mp (h t) ht
  . exact fun t ht => .inr (Eq.mpr (h t) ht)

private theorem distrib (x y : Value) (tag) :
    project tag (join x y) = join (project tag x) (project tag y) := by
  apply Value.ext
  . rintro _ (rfl | a)
    . exact Value.base _
    . exact a.imp Or.inr Or.inr
  . rintro _ (a | a)
    . exact a.imp_right Or.inl
    . exact a.imp_right Or.inr

def product (a b : Candidate) : Candidate where
  mem v := FiniteCost v /\ a.mem (project .left v) /\ b.mem (project .right v)
  neutral := by
    have l : project .left empty = empty := by
      apply Value.ext _ (bottom _)
      rintro t (rfl | h)
      . exact empty.base
      . cases h <;> contradiction
    have r : project .right empty = empty := by
      apply Value.ext _ (bottom _)
      rintro t (rfl | h)
      . exact empty.base
      . cases h <;> contradiction
    rw [l, r]
    exact .intro base.neutral (.intro a.neutral b.neutral)
  finite h := h.1
  extra hx h := .intro (hx.pay h.1) h.2
  branch h k := .intro (h.1.join k.1) (by
    rw [distrib, distrib]; exact .intro (a.branch h.2.1 k.2.1) (b.branch h.2.2 k.2.2))

theorem both {a b : Candidate} {x y} (hx : a.mem x) (hy : b.mem y) :
    (product a b).mem (pair x y) :=
  .intro ((a.finite hx).pair (b.finite hy)) (by
    rw [recover (x := pair x y) (tag := .left) (y := x) (fun _ => rfl),
        recover (x := pair x y) (tag := .right) (y := y) (fun _ => rfl)]
    exact .intro hx hy)

def universal (f : Candidate -> Candidate) : Candidate where
  mem v := forall c, (f c).mem v
  neutral c := (f c).neutral
  finite h := (f base).finite (h base)
  extra hx h c := (f c).extra hx (h c)
  branch h k c := (f c).branch (h c) (k c)

def existential (f : Candidate -> Candidate) : Candidate where
  mem v := FiniteCost v /\ forall (b : Candidate) F, Continuous F ->
    (forall c x, (f c).mem x -> b.mem (F x)) -> b.mem (observe v F)
  neutral := by
    refine .intro base.neutral ?_
    intro b F _ h
    have e : observe empty F = F empty := by
      refine Value.ext ?_ (fun _ a => .inl a)
      rintro _ (a | ex)
      . exact a
      let .intro _ (.intro hs _) := ex
      cases hs <;> contradiction
    rw [e]; exact h base _ (f base).neutral
  finite h := h.1
  extra hx h := .intro (hx.pay h.1) h.2
  branch := by
    intro x y h k
    refine .intro (h.1.join k.1) ?_
    intro b F hc hm
    have eq : observe (join x y) F = join (observe x F) (observe y F) := by
      apply Value.ext
      . rintro _ (a | ex)
        . exact .inl (.inl a)
        let .intro s (.intro hs z) := ex
        cases hs with
        | inl l => exact .inl (.inr (.intro s (.intro l z)))
        | inr r => exact .inr (.inr (.intro s (.intro r z)))
      . rintro t (l | r)
        . exact observe_mono (x := x) (y := join x y) (F := F) (fun _ a => .inl a) (fun _ => Value.refl _) t l
        . exact observe_mono (x := y) (y := join x y) (F := F) (fun _ a => .inr a) (fun _ => Value.refl _) t r
    rw [eq]
    exact b.branch (h.2 b F hc hm) (k.2 b F hc hm)

theorem package {f : Candidate -> Candidate} (c) {x} (h : (f c).mem x) :
    (existential f).mem (pack x) :=
  .intro ((f c).finite (v := x) h) (fun _ _ hc hk => by rw [observe_pack hc]; exact hk c x h)

theorem openPackage {f : Candidate -> Candidate} {b : Candidate} {v F}
    (h : (existential f).mem v) (hc : Continuous F)
    (hk : forall c x, (f c).mem x -> b.mem (F x)) :
    b.mem (unpack v F) := b.extra h.1 (h.2 b F hc hk)

end Candidate
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
