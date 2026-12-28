import Logic.Reasoning.Specification.Propositional.Internal.Laws
import Logic.Reasoning.Higher.Horn.Model

/-! Positive data witnesses and their independent meanings. All of the
introduction functions below produce actual R proofs using the same
definition, including the duplication-sensitive permutation clauses. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

theorem inductionRule {P : Bits -> Prop} (laws : Laws P) {x : Bits}
    (h : Holds x) : P x :=
  Higher.Horn.sound ((laws_iff _).mpr laws) h

theorem natIntro (n : Nat) : Holds (natural (num n)) := by
  induction n with
  | zero => exact rules.n0
  | succ n ih => exact rules.ns _ ih

theorem modeIntro (m : ModeCode) : Holds (isMode (mode m)) := by
  cases m with
  | free => exact rules.freeMode
  | full => exact rules.fullMode

theorem formulaIntro (a : FormulaCode) : Holds (isF (formula a)) := by
  induction a with
  | atom n => exact rules.fAtom _ (natIntro n)
  | one => exact rules.fOne
  | tensor _ _ l r => exact rules.fTensor _ _ l r
  | lolli _ _ l r => exact rules.fArrow _ _ l r
  | conj _ _ l r => exact rules.fAmp _ _ l r
  | plus _ _ l r => exact rules.fSum _ _ l r
  | top => exact rules.fTop
  | zero => exact rules.fZero
  | bang _ h => exact rules.fBang _ h

theorem contextIntro (g : ContextCode) : Holds (isCtx (context g)) := by
  induction g with
  | nil => exact rules.nilCtx
  | cons a _ ih => exact rules.consCtx _ _ (formulaIntro a) ih

theorem appendIntro (g d : ContextCode) :
    Holds (append (context g) (context d) (context (g ++ d))) := by
  induction g with
  | nil => exact rules.appNil _ (contextIntro d)
  | cons a _ ih => exact rules.appCons _ _ _ _ (formulaIntro a) ih

theorem permIntro {g d : ContextCode} (h : List.Perm g d) :
    exists w, Holds (perm (context g) (context d) w) := by
  induction h with
  | nil => exact Exists.intro _ rules.emptyPerm
  | cons a _ ih =>
    cases ih; rename_i w hw
    exact Exists.intro _ (rules.keepPerm _ _ _ _ (formulaIntro a) hw)
  | swap a b g =>
    exact Exists.intro _ (rules.swapPerm _ _ _ (formulaIntro a) (formulaIntro b) (contextIntro g))
  | trans _ _ ih jh =>
    cases ih; cases jh; rename_i w hw v hv
    exact Exists.intro _ (rules.transPerm _ _ _ _ _ hw hv)

theorem maxIntro (i j : Nat) : Holds (maximum (num i) (num j) (num (max i j))) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_max]; exact rules.maxZero _ (natIntro _)
  | succ i ih =>
    cases j with
    | zero => rw [Nat.max_zero]; exact rules.maxRight _ (natIntro _)
    | succ j => rw [Nat.succ_max_succ]; exact rules.maxBoth _ _ _ (ih j)

theorem leIntro {i n : Nat} (h : i <= n) : Holds (leq (num i) (num n)) := by
  induction i generalizing n with
  | zero => exact rules.leZero _ (natIntro _)
  | succ i ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact rules.leBoth _ _ (ih (Nat.le_of_succ_le_succ h))

theorem reuseIntro {g : ContextCode} (h : checkReusable g = true) :
    Holds (reuse (context g)) := by
  induction g with
  | nil => exact rules.reuseNil
  | cons a g ih =>
    rw [checkReusable, Bool.and_eq_true, checkOuterBang_eq_true_iff] at h
    cases h.1; rename_i b e
    rw [e]
    exact rules.reuseCons _ _ (rules.outerBang _ (formulaIntro b)) (ih h.2)

/-- Interpret all the tags on the separating carrier. Each proposition
is supplied explicitly, so the same grammar admits different invariants. -/
structure Meaning where
  natural : Bits -> Prop
  isMode : Bits -> Prop
  isF : Bits -> Prop
  isCtx : Bits -> Prop
  append : Bits -> Bits -> Bits -> Prop
  perm : Bits -> Bits -> Bits -> Prop
  outer : Bits -> Prop
  reuse : Bits -> Prop
  maximum : Bits -> Bits -> Bits -> Prop
  leq : Bits -> Bits -> Prop
  valid : Bits -> Bits -> Bits -> Bits -> Bits -> Prop
  bound : Bits -> Bits -> Bits -> Bits -> Prop
  derivable : Bits -> Bits -> Bits -> Prop
  withinR : Bits -> Bits -> Bits -> Bits -> Bits -> Prop
  derivableR : Bits -> Bits -> Bits -> Bits -> Prop

def Meaning.holds (f : Meaning) : Bits -> Prop
  | .tip => False
  | .pair tag data =>
    match count tag, data with
    | 0, i => f.natural i
    | 1, m => f.isMode m
    | 2, a => f.isF a
    | 3, g => f.isCtx g
    | 4, (.pair g (.pair d k)) => f.append g d k
    | 5, (.pair g (.pair d w)) => f.perm g d w
    | 6, a => f.outer a
    | 7, d => f.reuse d
    | 8, (.pair i (.pair j k)) => f.maximum i j k
    | 9, (.pair i j) => f.leq i j
    | 10, (.pair m (.pair g (.pair a (.pair t n)))) => f.valid m g a t n
    | 11, (.pair m (.pair n (.pair g a))) => f.bound m n g a
    | 12, (.pair m (.pair g a)) => f.derivable m g a
    | 13, (.pair m (.pair n (.pair g (.pair d a)))) => f.withinR m n g d a
    | 14, (.pair m (.pair g (.pair d a))) => f.derivableR m g d a
    | _, _ => False

def facts : Meaning where
  natural n := num (count n) = n
  isMode m := mode (readMode m) = m
  isF a := formula (readFormula a) = a
  isCtx g := context (readContext g) = g
  append g d k := readContext k = readContext g ++ readContext d
  perm g d _ := (readContext g).Perm (readContext d)
  outer a := checkOuterBang (readFormula a) = true
  reuse d := checkReusable (readContext d) = true
  maximum i j k := count k = max (count i) (count j)
  leq i j := count i <= count j
  valid _ _ _ _ _ := True
  bound _ _ _ _ := True
  derivable _ _ _ := True
  withinR _ _ _ _ _ := True
  derivableR _ _ _ _ := True

theorem factsClosed : Laws facts.holds where
  n0 := rfl
  ns _ h := congrArg next h
  freeMode := rfl
  fullMode := rfl
  fAtom _ h := congrArg atLabel h
  fOne := rfl
  fTensor _ _ h k := congr (congrArg times h) k
  fArrow _ _ h k := congr (congrArg arrow h) k
  fAmp _ _ h k := congr (congrArg amp h) k
  fSum _ _ h k := congr (congrArg sumF h) k
  fTop := rfl
  fZero := rfl
  fBang _ h := congrArg box h
  nilCtx := rfl
  consCtx _ _ h k := congr (congrArg pair h) k
  appNil _ _ := rfl
  appCons a _ _ _ _ h := congrArg (List.cons (readFormula a)) h
  emptyPerm := List.Perm.nil
  keepPerm a _ _ _ _ h := List.Perm.cons (readFormula a) h
  swapPerm a b g _ _ _ := List.Perm.swap (readFormula a) (readFormula b) (readContext g)
  transPerm _ _ _ _ _ h k := List.Perm.trans h k
  outerBang _ _ := rfl
  reuseNil := rfl
  reuseCons a d h k := by
    change (checkOuterBang (readFormula a) && checkReusable (readContext d)) = true
    rw [Bool.and_eq_true]
    exact And.intro h k
  maxZero j _ := (Nat.zero_max (count j)).symm
  maxRight i _ := (Nat.max_zero (count i)).symm
  maxBoth i j _ h := (congrArg Nat.succ h).trans (Nat.succ_max_succ (count i) (count j)).symm
  leZero j _ := Nat.zero_le (count j)
  leBoth _ _ h := Nat.succ_le_succ h
  id _ _ _ _ := True.intro
  exchange _ _ _ _ _ _ _ _ _ := True.intro
  oneR _ _ := True.intro
  oneL _ _ _ _ _ _ := True.intro
  tensorR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := True.intro
  tensorL _ _ _ _ _ _ _ _ := True.intro
  lolliR _ _ _ _ _ _ _ := True.intro
  lolliL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := True.intro
  withR _ _ _ _ _ _ _ _ _ _ _ _ := True.intro
  withL1 _ _ _ _ _ _ _ _ _ := True.intro
  withL2 _ _ _ _ _ _ _ _ _ := True.intro
  plusR1 _ _ _ _ _ _ _ _ := True.intro
  plusR2 _ _ _ _ _ _ _ _ := True.intro
  plusL _ _ _ _ _ _ _ _ _ _ _ _ _ := True.intro
  topR _ _ _ _ := True.intro
  zeroL _ _ _ _ _ _ := True.intro
  promote _ _ _ _ _ _ _ := True.intro
  derelict _ _ _ _ _ _ _ := True.intro
  weaken _ _ _ _ _ _ _ _ := True.intro
  contract _ _ _ _ _ _ _ := True.intro
  cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ := True.intro
  boundI _ _ _ _ _ _ _ _ := True.intro
  hideBound _ _ _ _ _ := True.intro
  display _ _ _ _ _ _ _ _ := True.intro
  forget _ _ _ _ _ _ := True.intro

theorem outer_iff (a : FormulaCode) :
    Holds (outer (formula a)) <-> exists b, a = .bang b := by
  constructor
  next =>
    intro h
    have k : checkOuterBang (readFormula (formula a)) = true := inductionRule factsClosed h
    rw [read_formula, checkOuterBang_eq_true_iff] at k
    exact k
  next =>
    intro h; cases h; rename_i b e
    rw [e]
    exact rules.outerBang _ (formulaIntro b)

theorem reuse_iff (g : ContextCode) : Holds (reuse (context g)) <-> Reusable g := by
  rw [<- checkReusable_eq_true_iff]
  constructor
  next =>
    intro h
    have k : checkReusable (readContext (context g)) = true := inductionRule factsClosed h
    rwa [read_context] at k
  next => exact reuseIntro

theorem perm_iff (g d : ContextCode) :
    (exists w, Holds (perm (context g) (context d) w)) <-> List.Perm g d := by
  constructor
  next =>
    intro h; cases h; rename_i w hw
    have k : List.Perm (readContext (context g)) (readContext (context d)) :=
      inductionRule factsClosed hw
    rwa [read_context, read_context] at k
  next => exact permIntro

end Logic.Reasoning.Specification.Propositional.Internal
