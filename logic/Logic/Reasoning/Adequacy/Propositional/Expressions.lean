import Logic.Reasoning.Adequacy.Propositional.Correspondence
import Logic.Reasoning.Specification.Propositional.Internal.Steps

/-! Independently check the open structural clauses in the original
tree model. A permutation between expressions is free to describe.
Applying it to a proof always increases the height bound. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Logic.Certificate.CutElimination
open Logic (Context Mode)

def evalG : Bits -> Context
  | .pair .tip (.pair g d) => evalG g ++ evalG d
  | .pair (.pair a _) d => slF a :: evalG d
  | _ => []

def evalN : Bits -> Nat
  | .tip => 0
  | .pair .tip n => evalN n + 1
  | .pair (.pair _ .tip) (.pair i j) => max (evalN i) (evalN j)
  | .pair (.pair _ (.pair _ _)) (.pair d n) => evalN n + 2 * (evalG d).length + 1
  | _ => 0

theorem evalCost (a d n : Bits) :
    evalN (cost (pushF a d) n) = evalN (cost d (next (next n))) := by
  change evalN n + 2 * (List.length (evalG d) + 1) + 1 =
    evalN n + 1 + 1 + 2 * List.length (evalG d) + 1
  rw [Nat.mul_succ]
  omega

def standard (x : Bits) : Prop :=
  match x with
  | .tip => False
  | .pair tag data =>
    match count tag, data with
    | 15, .pair g h => evalG g = slG h
    | 16, .pair n i => evalN n = count i
    | 17, .pair g d => (evalG g).Perm (evalG d)
    | 18, .pair m (.pair n (.pair g a)) => Within (slMode m) (evalN n) (evalG g) (slF a)
    | _, _ => reference.holds x

theorem ordinary : Laws standard where
  n0 := referenceClosed.n0
  ns := referenceClosed.ns
  freeMode := referenceClosed.freeMode
  fullMode := referenceClosed.fullMode
  fAtom := referenceClosed.fAtom
  fOne := referenceClosed.fOne
  fTensor := referenceClosed.fTensor
  fArrow := referenceClosed.fArrow
  fAmp := referenceClosed.fAmp
  fSum := referenceClosed.fSum
  fTop := referenceClosed.fTop
  fZero := referenceClosed.fZero
  fBang := referenceClosed.fBang
  nilCtx := referenceClosed.nilCtx
  consCtx := referenceClosed.consCtx
  appNil := referenceClosed.appNil
  appCons := referenceClosed.appCons
  emptyPerm := referenceClosed.emptyPerm
  keepPerm := referenceClosed.keepPerm
  swapPerm := referenceClosed.swapPerm
  transPerm := referenceClosed.transPerm
  outerBang := referenceClosed.outerBang
  reuseNil := referenceClosed.reuseNil
  reuseCons := referenceClosed.reuseCons
  maxZero := referenceClosed.maxZero
  maxRight := referenceClosed.maxRight
  maxBoth := referenceClosed.maxBoth
  leZero := referenceClosed.leZero
  leBoth := referenceClosed.leBoth
  id := referenceClosed.id
  exchange := referenceClosed.exchange
  oneR := referenceClosed.oneR
  oneL := referenceClosed.oneL
  tensorR := referenceClosed.tensorR
  tensorL := referenceClosed.tensorL
  lolliR := referenceClosed.lolliR
  lolliL := referenceClosed.lolliL
  withR := referenceClosed.withR
  withL1 := referenceClosed.withL1
  withL2 := referenceClosed.withL2
  plusR1 := referenceClosed.plusR1
  plusR2 := referenceClosed.plusR2
  plusL := referenceClosed.plusL
  topR := referenceClosed.topR
  zeroL := referenceClosed.zeroL
  promote := referenceClosed.promote
  derelict := referenceClosed.derelict
  weaken := referenceClosed.weaken
  contract := referenceClosed.contract
  cut := referenceClosed.cut
  boundI := referenceClosed.boundI
  hideBound := referenceClosed.hideBound
  display := referenceClosed.display
  forget := referenceClosed.forget

theorem extra : Steps standard where
  loadNil := rfl
  loadCons _ _ a h := congrArg (List.cons (slF a)) h
  loadApp g h d k l p q app := by
    change evalG g ++ evalG d = slG l
    rw [show evalG g = slG h from p, show evalG d = slG k from q]
    exact Eq.symm app
  valZero := rfl
  valNext _ _ h := congrArg Nat.succ h
  valPeak n i l j k p q mx := by
    change max (evalN n) (evalN l) = count k
    rw [show evalN n = count i from p, show evalN l = count j from q]
    exact Eq.symm mx
  valExit _ _ h := h
  valMore d n i a p := by
    change evalN (cost (pushF a d) n) = count i
    rw [evalCost]; exact p
  reorder g h d k _ p q w := by
    change (evalG g).Perm (evalG d)
    rw [show evalG g = slG h from p, show evalG d = slG k from q]; exact w
  refl _ := List.Perm.refl _
  symm _ _ p := List.Perm.symm p
  trans _ _ _ p q := List.Perm.trans p q
  lift _ _ _ _ p q := List.Perm.append p q
  assoc g d h := List.Perm.of_eq (List.append_assoc (evalG g) (evalG d) (evalG h))
  swap _ _ := List.perm_append_comm
  unit _ := List.Perm.refl _
  cons _ _ _ := List.Perm.refl _
  keep _ _ a p := List.Perm.cons (slF a) p
  start g h n i m a ctx val p := by
    change Within (slMode m) (evalN n) (evalG g) (slF a)
    rw [show evalN n = count i from val, show evalG g = slG h from ctx]; exact p
  extendByOne _ _ _ _ p := Within.mono p (Nat.le_succ _)
  exchangeStep _ _ _ _ _ p e := Within.exchange p e
  contractStep m n b g a p := by
    change Within (slMode m) (evalN n) ((.bang (slF b)) :: (.bang (slF b)) :: evalG g) (slF a) at p
    cases p; rename_i t h
    exact Exists.intro (Proof.contract t) (Nat.succ_le_succ h)
  tensorStep m i g a j d b p q := by
    change Within (slMode m) (evalN i) (evalG g) (slF a) at p
    change Within (slMode m) (evalN j) (evalG d) (slF b) at q
    cases p; cases q; rename_i t h u k
    exact Exists.intro (Proof.tensorR t u) (Nat.succ_le_succ (Nat.max_le.mpr
      (And.intro (Nat.le_trans h (Nat.le_max_left _ _)) (Nat.le_trans k (Nat.le_max_right _ _)))))
  exitCost _ _ _ _ h := h
  moreCost m d n g a b h := by
    change Within (slMode m) (evalN (cost (pushF b d) n)) (evalG g) (slF a)
    rw [evalCost]; exact h

theorem standardClosed : Closed extended standard :=
  And.intro ((laws_iff _).mpr ordinary) ((steps_iff _).mpr extra)

end Logic.Reasoning.Specification.Propositional.Internal
