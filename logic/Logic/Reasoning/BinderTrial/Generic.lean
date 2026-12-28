import Logic.Reasoning.BinderTrial.Terms

/-! Tests of a cofinite reading of generic quantification. These are
metatheorems about the R18 experiment, independent of R derivability.
A cofinite test observes one shared name. Two nested tests may choose
distinct names. -/

namespace Logic.Reasoning.BinderTrial

def Generic (p : Nat -> Prop) : Prop :=
  exists excluded : List Nat, forall n, Not (List.Mem n excluded) -> p n

private theorem below {n : Nat} {xs : List Nat} (h : List.Mem n xs) :
    n <= xs.sum := by
  induction h with
  | head => rw [List.sum_cons]; exact Nat.le_add_right _ _
  | tail _ _ ih => rw [List.sum_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem fresh (xs : List Nat) : Not (List.Mem (xs.sum + 1) xs) :=
  fun h => Nat.not_succ_le_self _ (below h)

theorem Generic.pick {p : Nat -> Prop} (h : Generic p) (avoid : List Nat) :
    exists n, Not (List.Mem n avoid) /\ p n := by
  cases h; rename_i xs all
  let n := (xs ++ avoid).sum + 1
  have hn := fresh (xs ++ avoid)
  exact Exists.intro n (And.intro (fun k => hn (List.mem_append_right _ k))
    (all n (fun k => hn (List.mem_append_left _ k))))

theorem Generic.shared {p q : Nat -> Prop} :
    Generic (fun n => p n /\ q n) <-> Generic p /\ Generic q := by
  constructor
  next =>
    intro h
    cases h; rename_i xs all
    exact And.intro (Exists.intro xs (fun n k => (all n k).1))
      (Exists.intro xs (fun n k => (all n k).2))
  next =>
    intro h
    cases h.1; rename_i xs hp
    cases h.2; rename_i ys hq
    exact Exists.intro (xs ++ ys) (fun n k =>
      And.intro (hp n (fun a => k (List.mem_append_left _ a)))
        (hq n (fun b => k (List.mem_append_right _ b))))

/-- Swapping two names outside the support of a unary truth test
preserves its answer. Here we only need the two endpoints. -/
def Stable (xs : List Nat) (p : Nat -> Prop) : Prop :=
  forall i j, Not (List.Mem i xs) -> Not (List.Mem j xs) -> (p i <-> p j)

theorem Generic.oneFresh {p : Nat -> Prop} {xs : List Nat} (stable : Stable xs p)
    {i : Nat} (hi : Not (List.Mem i xs)) : Generic p <-> p i := by
  constructor
  next =>
    intro h
    cases h.pick xs; rename_i j hj
    exact (stable j i hj.1 hi).mp hj.2
  next => exact fun h => Exists.intro xs (fun j hj => (stable i j hi hj).mp h)

theorem diagonal : Generic (fun x => x = x) :=
  Exists.intro [] (fun _ _ => rfl)

theorem distinct (x : Nat) : Generic (fun y => Not (x = y)) :=
  Exists.intro [x] (fun y hy h => by subst y; exact hy (.head _))

theorem noDiagonalSplit : Not (Generic (fun x => Generic (fun y => x = y))) := by
  intro h
  cases h.pick []; rename_i x hx
  cases (Generic.shared.mpr (And.intro hx.2 (distinct x))).pick []; rename_i y hy
  exact hy.2.2 hy.2.1

theorem noUniversalExchange : Not (Generic (fun x => forall y, Not (y = x))) := by
  intro h
  cases h.pick []; rename_i x hx
  exact hx.2 x rfl

variable {V : List Ty} {a : Ty}

theorem Conv.genericTest {t u : Tm (.name :: V) a} :
    Generic (fun n => Conv ((Action.plug (.atom n)).act t)
      ((Action.plug (.atom n)).act u)) <-> Conv t u := by
  constructor
  next =>
    intro h
    cases h.pick (t.support ++ u.support); rename_i n hn
    exact (freshTest (n := n) (t := t) (u := u)
      (fun k => hn.1 (List.mem_append_left _ k))
      (fun k => hn.1 (List.mem_append_right _ k))).mp hn.2
  next => exact fun h => Exists.intro [] (fun _ _ => h.act _)

private def etaBody (f : Tm V (.arr .name a)) : Tm (.name :: V) a :=
  .app (f.rename (Ren.weaken .name)) (.var (.head Ty.name))

private theorem etaBody_open (f : Tm V (.arr .name a)) (n : Nat) :
    (Action.plug (.atom n)).act (etaBody f) = .app f (.atom n) := by
  unfold etaBody
  rw [Action.act, Action.plug_weaken]
  rfl

/-- Agreement at generic atoms suffices for equality of syntactic
functions modulo beta and eta, even with open higher-order variables. -/
theorem Conv.genericExt {f g : Tm V (.arr .name a)} :
    Generic (fun n => Conv (.app f (.atom n)) (.app g (.atom n))) <-> Conv f g := by
  constructor
  next =>
    intro h
    apply Conv.trans (Conv.eta f).symm
    refine Conv.trans (Conv.lam ?_) (Conv.eta g)
    change Conv (etaBody f) (etaBody g)
    apply Conv.genericTest.mp
    simp only [etaBody_open]
    exact h
  next => exact fun h => Exists.intro [] (fun _ _ => .app h (.refl _))

/-- The same principle fails for full function spaces, even if every
function has to commute with swaps fixing a finite support. -/
def swap (i j k : Nat) : Nat := if k = i then j else if k = j then i else k

def Supported (xs : List Nat) (f : Nat -> Nat) : Prop :=
  forall i j, Not (List.Mem i xs) -> Not (List.Mem j xs) ->
    forall k, f (swap i j k) = swap i j (f k)

def exceptional (x : Nat) := if x = 0 then 1 else x

theorem exceptional_supported : Supported [0,1] exceptional := by
  intro i j hi hj k
  have a : Not (i = 0) := fun h => hi (by subst i; exact .head _)
  have b : Not (i = 1) := fun h => hi (by subst i; exact .tail _ (.head _))
  have c : Not (j = 0) := fun h => hj (by subst j; exact .head _)
  have d : Not (j = 1) := fun h => hj (by subst j; exact .tail _ (.head _))
  by_cases h : k = 0
  next =>
    subst k
    have s0 : swap i j 0 = 0 :=
      by unfold swap; rw [ite_eq_right (Ne.symm a), ite_eq_right (Ne.symm c)]
    have s1 : swap i j 1 = 1 :=
      by unfold swap; rw [ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm d)]
    rw [s0]
    exact s1.symm
  next =>
    have nz : Not (swap i j k = 0) := by
      unfold swap
      split
      next => exact c
      next => split <;> assumption
    unfold exceptional
    rw [ite_eq_right nz, ite_eq_right h]

theorem supportedCounterexample :
    exists f g : Nat -> Nat, Supported [0,1] f /\ Supported [0,1] g /\
      Generic (fun n => f n = g n) /\ Not (f = g) := by
  refine Exists.intro exceptional (Exists.intro id
    (And.intro exceptional_supported (And.intro (fun _ _ _ _ _ => rfl)
      (And.intro (Exists.intro [0] ?_) ?_))))
  next =>
    intro n hn
    have ne : Not (n = 0) := fun h => hn (by subst n; exact .head _)
    exact ite_eq_right ne
  next =>
    intro h
    have absurd : 1 = 0 := congrFun h 0
    cases absurd

end Logic.Reasoning.BinderTrial
