import Logic.Reasoning.Specification.Propositional.Internal.Data

/-! Invert an arbitrary closed R certificate, even one using induction
or higher-order terms. Each rule fixes its input obligations and the
exact child certificates. The cut tag exists only in full mode. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

inductive Local : Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | id (m a : Bits) :
    Holds (isMode m) ->
    Holds (isF a) ->
    Local m (pair a tip) a (node 0 m (pair a tip) a tip) (num 1)
  | exchange (m g c t i d w : Bits) :
    Holds (valid m g c t i) ->
    Holds (perm g d w) ->
    Local m d c (node 1 m d c (pair w t)) (next i)
  | oneR (m : Bits) :
    Holds (isMode m) ->
    Local m tip unitF (node 2 m tip unitF tip) (num 1)
  | oneL (m g c t i : Bits) :
    Holds (valid m g c t i) ->
    Local m (pair unitF g) c (node 3 m (pair unitF g) c t) (next i)
  | tensorR (m g a t i d b u j l k : Bits) :
    Holds (valid m g a t i) ->
    Holds (valid m d b u j) ->
    Holds (append g d l) ->
    Holds (maximum i j k) ->
    Local m l (times a b) (node 4 m l (times a b) (pair t u)) (next k)
  | tensorL (m a b g c t i : Bits) :
    Holds (valid m (pair a (pair b g)) c t i) ->
    Local m (pair (times a b) g) c (node 5 m (pair (times a b) g) c t) (next i)
  | lolliR (m a g b t i : Bits) :
    Holds (valid m (pair a g) b t i) ->
    Local m g (arrow a b) (node 6 m g (arrow a b) t) (next i)
  | lolliL (m g a t i b d c u j l k : Bits) :
    Holds (valid m g a t i) ->
    Holds (valid m (pair b d) c u j) ->
    Holds (append g d l) ->
    Holds (maximum i j k) ->
    Local m (pair (arrow a b) l) c (node 7 m (pair (arrow a b) l) c (pair t u)) (next k)
  | withR (m g a t i b u j k : Bits) :
    Holds (valid m g a t i) ->
    Holds (valid m g b u j) ->
    Holds (maximum i j k) ->
    Local m g (amp a b) (node 8 m g (amp a b) (pair t u)) (next k)
  | withL1 (m a g c t i b : Bits) :
    Holds (valid m (pair a g) c t i) ->
    Holds (isF b) ->
    Local m (pair (amp a b) g) c (node 9 m (pair (amp a b) g) c t) (next i)
  | withL2 (m b g c t i a : Bits) :
    Holds (valid m (pair b g) c t i) ->
    Holds (isF a) ->
    Local m (pair (amp a b) g) c (node 10 m (pair (amp a b) g) c t) (next i)
  | plusR1 (m g a t i b : Bits) :
    Holds (valid m g a t i) ->
    Holds (isF b) ->
    Local m g (sumF a b) (node 11 m g (sumF a b) t) (next i)
  | plusR2 (m g b t i a : Bits) :
    Holds (valid m g b t i) ->
    Holds (isF a) ->
    Local m g (sumF a b) (node 12 m g (sumF a b) t) (next i)
  | plusL (m a g c t i b u j k : Bits) :
    Holds (valid m (pair a g) c t i) ->
    Holds (valid m (pair b g) c u j) ->
    Holds (maximum i j k) ->
    Local m (pair (sumF a b) g) c (node 13 m (pair (sumF a b) g) c (pair t u)) (next k)
  | topR (m g : Bits) :
    Holds (isMode m) ->
    Holds (isCtx g) ->
    Local m g anyF (node 14 m g anyF tip) (num 1)
  | zeroL (m g c : Bits) :
    Holds (isMode m) ->
    Holds (isCtx g) ->
    Holds (isF c) ->
    Local m (pair voidF g) c (node 15 m (pair voidF g) c tip) (num 1)
  | promote (m g a t i : Bits) :
    Holds (valid m g a t i) ->
    Holds (reuse g) ->
    Local m g (box a) (node 16 m g (box a) t) (next i)
  | derelict (m a g c t i : Bits) :
    Holds (valid m (pair a g) c t i) ->
    Local m (pair (box a) g) c (node 17 m (pair (box a) g) c t) (next i)
  | weaken (m g c t i a : Bits) :
    Holds (valid m g c t i) ->
    Holds (isF a) ->
    Local m (pair (box a) g) c (node 18 m (pair (box a) g) c t) (next i)
  | contract (m a g c t i : Bits) :
    Holds (valid m (pair (box a) (pair (box a) g)) c t i) ->
    Local m (pair (box a) g) c (node 19 m (pair (box a) g) c t) (next i)
  | cut (g a t i d c u j l k : Bits) :
    Holds (valid (next tip) g a t i) ->
    Holds (valid (next tip) (pair a d) c u j) ->
    Holds (append g d l) ->
    Holds (maximum i j k) ->
    Local (next tip) l c (node 20 (next tip) l c (pair t u)) (next k)

theorem Local.build {m g a t n : Bits} (h : Local m g a t n) :
    Holds (valid m g a t n) := by
  induction h with
  | id m a p0 p1 =>
    exact rules.id m a p0 p1
  | exchange m g c t i d w p0 p1 =>
    exact rules.exchange m g c t i d w p0 p1
  | oneR m p0 =>
    exact rules.oneR m p0
  | oneL m g c t i p0 =>
    exact rules.oneL m g c t i p0
  | tensorR m g a t i d b u j l k p0 p1 p2 p3 =>
    exact rules.tensorR m g a t i d b u j l k p0 p1 p2 p3
  | tensorL m a b g c t i p0 =>
    exact rules.tensorL m a b g c t i p0
  | lolliR m a g b t i p0 =>
    exact rules.lolliR m a g b t i p0
  | lolliL m g a t i b d c u j l k p0 p1 p2 p3 =>
    exact rules.lolliL m g a t i b d c u j l k p0 p1 p2 p3
  | withR m g a t i b u j k p0 p1 p2 =>
    exact rules.withR m g a t i b u j k p0 p1 p2
  | withL1 m a g c t i b p0 p1 =>
    exact rules.withL1 m a g c t i b p0 p1
  | withL2 m b g c t i a p0 p1 =>
    exact rules.withL2 m b g c t i a p0 p1
  | plusR1 m g a t i b p0 p1 =>
    exact rules.plusR1 m g a t i b p0 p1
  | plusR2 m g b t i a p0 p1 =>
    exact rules.plusR2 m g b t i a p0 p1
  | plusL m a g c t i b u j k p0 p1 p2 =>
    exact rules.plusL m a g c t i b u j k p0 p1 p2
  | topR m g p0 p1 =>
    exact rules.topR m g p0 p1
  | zeroL m g c p0 p1 p2 =>
    exact rules.zeroL m g c p0 p1 p2
  | promote m g a t i p0 p1 =>
    exact rules.promote m g a t i p0 p1
  | derelict m a g c t i p0 =>
    exact rules.derelict m a g c t i p0
  | weaken m g c t i a p0 p1 =>
    exact rules.weaken m g c t i a p0 p1
  | contract m a g c t i p0 =>
    exact rules.contract m a g c t i p0
  | cut g a t i d c u j l k p0 p1 p2 p3 =>
    exact rules.cut g a t i d c u j l k p0 p1 p2 p3

private def shape : Meaning where
  natural _ := True
  isMode _ := True
  isF _ := True
  isCtx _ := True
  append _ _ _ := True
  perm _ _ _ := True
  outer _ := True
  reuse _ := True
  maximum _ _ _ := True
  leq _ _ := True
  valid := Local
  bound _ _ _ _ := True
  derivable _ _ _ := True
  withinR _ _ _ _ _ := True
  derivableR _ _ _ _ := True

private theorem shapeClosed : Laws (fun x => Holds x /\ shape.holds x) where
  n0 :=
    And.intro rules.n0 True.intro
  ns i p0 :=
    And.intro (rules.ns i p0.1) True.intro
  freeMode :=
    And.intro rules.freeMode True.intro
  fullMode :=
    And.intro rules.fullMode True.intro
  fAtom i p0 :=
    And.intro (rules.fAtom i p0.1) True.intro
  fOne :=
    And.intro rules.fOne True.intro
  fTensor a b p0 p1 :=
    And.intro (rules.fTensor a b p0.1 p1.1) True.intro
  fArrow a b p0 p1 :=
    And.intro (rules.fArrow a b p0.1 p1.1) True.intro
  fAmp a b p0 p1 :=
    And.intro (rules.fAmp a b p0.1 p1.1) True.intro
  fSum a b p0 p1 :=
    And.intro (rules.fSum a b p0.1 p1.1) True.intro
  fTop :=
    And.intro rules.fTop True.intro
  fZero :=
    And.intro rules.fZero True.intro
  fBang a p0 :=
    And.intro (rules.fBang a p0.1) True.intro
  nilCtx :=
    And.intro rules.nilCtx True.intro
  consCtx a g p0 p1 :=
    And.intro (rules.consCtx a g p0.1 p1.1) True.intro
  appNil g p0 :=
    And.intro (rules.appNil g p0.1) True.intro
  appCons a g d k p0 p1 :=
    And.intro (rules.appCons a g d k p0.1 p1.1) True.intro
  emptyPerm :=
    And.intro rules.emptyPerm True.intro
  keepPerm a g d w p0 p1 :=
    And.intro (rules.keepPerm a g d w p0.1 p1.1) True.intro
  swapPerm a b g p0 p1 p2 :=
    And.intro (rules.swapPerm a b g p0.1 p1.1 p2.1) True.intro
  transPerm g d w k v p0 p1 :=
    And.intro (rules.transPerm g d w k v p0.1 p1.1) True.intro
  outerBang a p0 :=
    And.intro (rules.outerBang a p0.1) True.intro
  reuseNil :=
    And.intro rules.reuseNil True.intro
  reuseCons a d p0 p1 :=
    And.intro (rules.reuseCons a d p0.1 p1.1) True.intro
  maxZero j p0 :=
    And.intro (rules.maxZero j p0.1) True.intro
  maxRight i p0 :=
    And.intro (rules.maxRight i p0.1) True.intro
  maxBoth i j k p0 :=
    And.intro (rules.maxBoth i j k p0.1) True.intro
  leZero j p0 :=
    And.intro (rules.leZero j p0.1) True.intro
  leBoth i j p0 :=
    And.intro (rules.leBoth i j p0.1) True.intro
  id m a p0 p1 :=
    And.intro (rules.id m a p0.1 p1.1)
      (Local.id m a p0.1 p1.1)
  exchange m g c t i d w p0 p1 :=
    And.intro (rules.exchange m g c t i d w p0.1 p1.1)
      (Local.exchange m g c t i d w p0.1 p1.1)
  oneR m p0 :=
    And.intro (rules.oneR m p0.1)
      (Local.oneR m p0.1)
  oneL m g c t i p0 :=
    And.intro (rules.oneL m g c t i p0.1)
      (Local.oneL m g c t i p0.1)
  tensorR m g a t i d b u j l k p0 p1 p2 p3 :=
    And.intro (rules.tensorR m g a t i d b u j l k p0.1 p1.1 p2.1 p3.1)
      (Local.tensorR m g a t i d b u j l k p0.1 p1.1 p2.1 p3.1)
  tensorL m a b g c t i p0 :=
    And.intro (rules.tensorL m a b g c t i p0.1)
      (Local.tensorL m a b g c t i p0.1)
  lolliR m a g b t i p0 :=
    And.intro (rules.lolliR m a g b t i p0.1)
      (Local.lolliR m a g b t i p0.1)
  lolliL m g a t i b d c u j l k p0 p1 p2 p3 :=
    And.intro (rules.lolliL m g a t i b d c u j l k p0.1 p1.1 p2.1 p3.1)
      (Local.lolliL m g a t i b d c u j l k p0.1 p1.1 p2.1 p3.1)
  withR m g a t i b u j k p0 p1 p2 :=
    And.intro (rules.withR m g a t i b u j k p0.1 p1.1 p2.1)
      (Local.withR m g a t i b u j k p0.1 p1.1 p2.1)
  withL1 m a g c t i b p0 p1 :=
    And.intro (rules.withL1 m a g c t i b p0.1 p1.1)
      (Local.withL1 m a g c t i b p0.1 p1.1)
  withL2 m b g c t i a p0 p1 :=
    And.intro (rules.withL2 m b g c t i a p0.1 p1.1)
      (Local.withL2 m b g c t i a p0.1 p1.1)
  plusR1 m g a t i b p0 p1 :=
    And.intro (rules.plusR1 m g a t i b p0.1 p1.1)
      (Local.plusR1 m g a t i b p0.1 p1.1)
  plusR2 m g b t i a p0 p1 :=
    And.intro (rules.plusR2 m g b t i a p0.1 p1.1)
      (Local.plusR2 m g b t i a p0.1 p1.1)
  plusL m a g c t i b u j k p0 p1 p2 :=
    And.intro (rules.plusL m a g c t i b u j k p0.1 p1.1 p2.1)
      (Local.plusL m a g c t i b u j k p0.1 p1.1 p2.1)
  topR m g p0 p1 :=
    And.intro (rules.topR m g p0.1 p1.1)
      (Local.topR m g p0.1 p1.1)
  zeroL m g c p0 p1 p2 :=
    And.intro (rules.zeroL m g c p0.1 p1.1 p2.1)
      (Local.zeroL m g c p0.1 p1.1 p2.1)
  promote m g a t i p0 p1 :=
    And.intro (rules.promote m g a t i p0.1 p1.1)
      (Local.promote m g a t i p0.1 p1.1)
  derelict m a g c t i p0 :=
    And.intro (rules.derelict m a g c t i p0.1)
      (Local.derelict m a g c t i p0.1)
  weaken m g c t i a p0 p1 :=
    And.intro (rules.weaken m g c t i a p0.1 p1.1)
      (Local.weaken m g c t i a p0.1 p1.1)
  contract m a g c t i p0 :=
    And.intro (rules.contract m a g c t i p0.1)
      (Local.contract m a g c t i p0.1)
  cut g a t i d c u j l k p0 p1 p2 p3 :=
    And.intro (rules.cut g a t i d c u j l k p0.1 p1.1 p2.1 p3.1)
      (Local.cut g a t i d c u j l k p0.1 p1.1 p2.1 p3.1)
  boundI m g a t i n p0 p1 :=
    And.intro (rules.boundI m g a t i n p0.1 p1.1) True.intro
  hideBound m n g a p0 :=
    And.intro (rules.hideBound m n g a p0.1) True.intro
  display g d k m n a p0 p1 :=
    And.intro (rules.display g d k m n a p0.1 p1.1) True.intro
  forget m n g d a p0 :=
    And.intro (rules.forget m n g d a p0.1) True.intro

theorem local_iff {m g a t n : Bits} : Holds (valid m g a t n) <-> Local m g a t n :=
  Iff.intro (fun h => (inductionRule shapeClosed h).2) Local.build

theorem stamped {m g a t n : Bits} (p : Holds (valid m g a t n)) :
    exists j payload, t = node j m g a payload := by
  cases local_iff.mp p <;> exact Exists.intro _ (Exists.intro _ rfl)

theorem rejectStamp {m g a t n u v w : Bits} {j : Nat}
    (bad : Not (m = u /\ g = v /\ a = w)) :
    Not (Holds (valid m g a (node j u v w t) n)) := by
  intro h
  cases stamped h; rename_i i hi
  cases hi; rename_i x e
  change Bits.pair (num j) (.pair u (.pair v (.pair w t))) =
    Bits.pair (num i) (.pair m (.pair g (.pair a x))) at e
  have k := (Bits.pair.inj e).2
  cases k
  exact bad (And.intro rfl (And.intro rfl rfl))

theorem noFreeCut (g a t u n : Bits) :
    Not (Holds (valid tip g a (node 20 tip g a (pair t u)) n)) := by
  intro h
  cases local_iff.mp h

end Logic.Reasoning.Specification.Propositional.Internal
