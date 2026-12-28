import Logic.Reasoning.Specification.Propositional.Internal.Data
import Logic.Certificate.CutElimination.Height

/-! Adequacy uses the reference syntax only on this side of the boundary.
A closed R proof may use arbitrary higher-order intermediate formulas.
Reflect it in the invariant of actual SL trees at exactly the given height. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Logic.Certificate.CutElimination
open Logic (Formula Context Mode)

def toSL : FormulaCode -> Logic.Formula
  | .atom n => .atom n
  | .one => .one
  | .tensor a b => .tensor (toSL a) (toSL b)
  | .lolli a b => .lolli (toSL a) (toSL b)
  | .conj a b => .conj (toSL a) (toSL b)
  | .plus a b => .plus (toSL a) (toSL b)
  | .top => .top
  | .zero => .zero
  | .bang a => .bang (toSL a)

def fromSL : Logic.Formula -> FormulaCode
  | .atom n => .atom n
  | .one => .one
  | .tensor a b => .tensor (fromSL a) (fromSL b)
  | .lolli a b => .lolli (fromSL a) (fromSL b)
  | .conj a b => .conj (fromSL a) (fromSL b)
  | .plus a b => .plus (fromSL a) (fromSL b)
  | .top => .top
  | .zero => .zero
  | .bang a => .bang (fromSL a)

def slMode (m : Bits) : Mode :=
  match readMode m with
  | .free => .free
  | .full => .full

def slF (a : Bits) := toSL (readFormula a)
def slG (g : Bits) := (readContext g).map toSL

def qM (m : Mode) : Bits := mode (match m with
  | .free => .free
  | .full => .full)

def qF (a : Logic.Formula) : Bits := formula (fromSL a)
def qG (g : Context) : Bits := context (g.map fromSL)

theorem mode_round (m : Mode) : slMode (qM m) = m := by cases m <;> rfl

theorem to_from (a : Logic.Formula) : toSL (fromSL a) = a := by
  induction a <;> simp_all only [fromSL, toSL]

theorem formula_round (a : Logic.Formula) : slF (qF a) = a := by
  unfold slF qF
  rw [read_formula, to_from]

theorem context_round (g : Context) : slG (qG g) = g := by
  unfold slG qG
  rw [read_context]
  induction g <;> simp_all only [List.map, to_from]

def Exact (m : Mode) (g : Context) (a : Logic.Formula) (n : Nat) :=
  exists p : Proof m g a, p.height = n

def reference : Meaning where
  natural _ := True
  isMode _ := True
  isF _ := True
  isCtx _ := True
  append g d k := slG k = slG g ++ slG d
  perm g d _ := (slG g).Perm (slG d)
  outer a := exists b, slF a = .bang b
  reuse d := Logic.Reusable (slG d)
  maximum i j k := count k = max (count i) (count j)
  leq i j := count i <= count j
  valid m g a _ n := Exact (slMode m) (slG g) (slF a) (count n)
  bound m n g a := Within (slMode m) (count n) (slG g) (slF a)
  derivable m g a := exists n, Within (slMode m) n (slG g) (slF a)
  withinR m n g d a := Within (slMode m) (count n) (slG g ++ slG d) (slF a)
  derivableR m g d a := exists n, Within (slMode m) n (slG g ++ slG d) (slF a)

theorem Exact.step {m g a n d b}
    (p : Exact m g a n) (op : Proof m g a -> Proof m d b)
    (height : forall q, (op q).height = q.height + 1) : Exact m d b (n+1) := by
  cases p; rename_i q eq
  exact Exists.intro (op q) ((height q).trans (congrArg Nat.succ eq))

theorem Exact.branch {m g a i d b j l c k}
    (p : Exact m g a i) (q : Exact m d b j)
    (op : Proof m g a -> Proof m d b -> Proof m l c)
    (height : forall x y, (op x y).height = max x.height y.height + 1)
    (hk : k = max i j) : Exact m l c (k+1) := by
  cases p; cases q; rename_i x hx y hy
  exact Exists.intro (op x y) (by rw [height, hx, hy, hk])

theorem referenceClosed : Laws reference.holds where
  n0 := True.intro
  ns _ _ := True.intro
  freeMode := True.intro
  fullMode := True.intro
  fAtom _ _ := True.intro
  fOne := True.intro
  fTensor _ _ _ _ := True.intro
  fArrow _ _ _ _ := True.intro
  fAmp _ _ _ _ := True.intro
  fSum _ _ _ _ := True.intro
  fTop := True.intro
  fZero := True.intro
  fBang _ _ := True.intro
  nilCtx := True.intro
  consCtx _ _ _ _ := True.intro
  appNil _ _ := rfl
  appCons a _ _ _ _ h := congrArg (List.cons (slF a)) h
  emptyPerm := List.Perm.nil
  keepPerm a _ _ _ _ h := List.Perm.cons (slF a) h
  swapPerm a b g _ _ _ := List.Perm.swap (slF a) (slF b) (slG g)
  transPerm _ _ _ _ _ h k := List.Perm.trans h k
  outerBang a _ := Exists.intro (slF a) rfl
  reuseNil := Logic.Reusable.nil
  reuseCons a d h k := by
    change Logic.Reusable (slF a :: slG d)
    have claim : exists b, slF a = .bang b := h
    cases claim; rename_i b hb
    rw [hb]
    intro z hz
    exact Logic.Reusable.cons (A := b) (G := slG d) k hz
  maxZero j _ := (Nat.zero_max (count j)).symm
  maxRight i _ := (Nat.max_zero (count i)).symm
  maxBoth i j _ h := (congrArg Nat.succ h).trans (Nat.succ_max_succ (count i) (count j)).symm
  leZero j _ := Nat.zero_le (count j)
  leBoth _ _ h := Nat.succ_le_succ h
  id m a _ _ := Exists.intro (Proof.id (m := slMode m) (A := slF a)) rfl
  exchange _ _ _ _ _ _ _ p h := Exact.step p (Proof.exchange h) (fun _ => rfl)
  oneR m _ := Exists.intro (Proof.oneR (m := slMode m)) rfl
  oneL _ _ _ _ _ p := Exact.step p Proof.oneL (fun _ => rfl)
  tensorR m g a _ _ d b _ _ l k p q app mx := by
    change Exact (slMode m) (slG l) (.tensor (slF a) (slF b)) (count k + 1)
    rw [show slG l = slG g ++ slG d from app]
    exact Exact.branch p q Proof.tensorR (fun _ _ => rfl) mx
  tensorL _ a b g _ _ _ p :=
    Exact.step p (Proof.tensorL (A := slF a) (B := slF b) (G := slG g)) (fun _ => rfl)
  lolliR _ a g _ _ _ p := Exact.step p (Proof.lolliR (A := slF a) (G := slG g)) (fun _ => rfl)
  lolliL m g a _ _ b d c _ _ l k p q app mx := by
    change Exact (slMode m) (.lolli (slF a) (slF b) :: slG l) (slF c) (count k + 1)
    rw [show slG l = slG g ++ slG d from app]
    exact Exact.branch p q Proof.lolliL (fun _ _ => rfl) mx
  withR _ _ _ _ _ _ _ _ _ p q mx := Exact.branch p q Proof.withR (fun _ _ => rfl) mx
  withL1 _ a g _ _ _ b p _ :=
    Exact.step p (Proof.withL1 (A := slF a) (B := slF b) (G := slG g)) (fun _ => rfl)
  withL2 _ b g _ _ _ a p _ :=
    Exact.step p (Proof.withL2 (A := slF a) (B := slF b) (G := slG g)) (fun _ => rfl)
  plusR1 _ _ _ _ _ b p _ := Exact.step p (Proof.plusR1 (B := slF b)) (fun _ => rfl)
  plusR2 _ _ _ _ _ a p _ := Exact.step p (Proof.plusR2 (A := slF a)) (fun _ => rfl)
  plusL _ a g _ _ _ b _ _ _ p q mx :=
    Exact.branch p q (Proof.plusL (A := slF a) (B := slF b) (G := slG g)) (fun _ _ => rfl) mx
  topR m g _ _ := Exists.intro (Proof.topR (m := slMode m) (G := slG g)) rfl
  zeroL m g c _ _ _ := Exists.intro (Proof.zeroL (m := slMode m) (G := slG g) (C := slF c)) rfl
  promote _ _ _ _ _ p h := Exact.step p (Proof.promote h) (fun _ => rfl)
  derelict _ a g _ _ _ p := Exact.step p (Proof.derelict (A := slF a) (G := slG g)) (fun _ => rfl)
  weaken _ _ _ _ _ a p _ := Exact.step p (Proof.weaken (A := slF a)) (fun _ => rfl)
  contract _ a g _ _ _ p :=
    Exact.step p (Proof.contract (A := slF a) (G := slG g)) (fun _ => rfl)
  cut g a _ _ d c _ _ l k p q app mx := by
    change Exact .full (slG l) (slF c) (count k + 1)
    rw [show slG l = slG g ++ slG d from app]
    exact Exact.branch p q (Proof.cut (A := slF a) rfl) (fun _ _ => rfl) mx
  boundI m g a _ i n p le := by
    change Exact (slMode m) (slG g) (slF a) (count i) at p
    cases p; rename_i t ht
    exact Exists.intro t (Nat.le_trans (Nat.le_of_eq ht) (show count i <= count n from le))
  hideBound _ n _ _ h := Exists.intro (count n) h
  display g d k m n a app h := by
    change Within (slMode m) (count n) (slG g ++ slG d) (slF a)
    rw [<- show slG k = slG g ++ slG d from app]
    exact h
  forget _ n _ _ _ h := Exists.intro (count n) h

end Logic.Reasoning.Specification.Propositional.Internal
