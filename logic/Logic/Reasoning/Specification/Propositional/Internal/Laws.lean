import Logic.Reasoning.Specification.Propositional.Internal.Program
import Logic.Reasoning.Higher.Horn.Rules

/-! A field presentation of closure under the compiled clauses. Both
directions reduce to the literal clause definitions. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X]

structure Laws (P : X -> Prop) : Prop where
  n0 :
    P (natural tip)
  ns (i : X) :
    P (natural i) ->
    P (natural (next i))
  freeMode :
    P (isMode tip)
  fullMode :
    P (isMode (next tip))
  fAtom (i : X) :
    P (natural i) ->
    P (isF (atLabel i))
  fOne :
    P (isF unitF)
  fTensor (a b : X) :
    P (isF a) ->
    P (isF b) ->
    P (isF (times a b))
  fArrow (a b : X) :
    P (isF a) ->
    P (isF b) ->
    P (isF (arrow a b))
  fAmp (a b : X) :
    P (isF a) ->
    P (isF b) ->
    P (isF (amp a b))
  fSum (a b : X) :
    P (isF a) ->
    P (isF b) ->
    P (isF (sumF a b))
  fTop :
    P (isF anyF)
  fZero :
    P (isF voidF)
  fBang (a : X) :
    P (isF a) ->
    P (isF (box a))
  nilCtx :
    P (isCtx tip)
  consCtx (a g : X) :
    P (isF a) ->
    P (isCtx g) ->
    P (isCtx (pair a g))
  appNil (g : X) :
    P (isCtx g) ->
    P (append tip g g)
  appCons (a g d k : X) :
    P (isF a) ->
    P (append g d k) ->
    P (append (pair a g) d (pair a k))
  emptyPerm :
    P (perm tip tip tip)
  keepPerm (a g d w : X) :
    P (isF a) ->
    P (perm g d w) ->
    P (perm (pair a g) (pair a d) (pair (num 1) (pair a w)))
  swapPerm (a b g : X) :
    P (isF a) ->
    P (isF b) ->
    P (isCtx g) ->
    P (perm (pair b (pair a g)) (pair a (pair b g)) (pair (num 2) (pair a (pair b g))))
  transPerm (g d w k v : X) :
    P (perm g d w) ->
    P (perm d k v) ->
    P (perm g k (pair (num 3) (pair d (pair w v))))
  outerBang (a : X) :
    P (isF a) ->
    P (outer (box a))
  reuseNil :
    P (reuse tip)
  reuseCons (a d : X) :
    P (outer a) ->
    P (reuse d) ->
    P (reuse (pair a d))
  maxZero (j : X) :
    P (natural j) ->
    P (maximum tip j j)
  maxRight (i : X) :
    P (natural i) ->
    P (maximum i tip i)
  maxBoth (i j k : X) :
    P (maximum i j k) ->
    P (maximum (next i) (next j) (next k))
  leZero (j : X) :
    P (natural j) ->
    P (leq tip j)
  leBoth (i j : X) :
    P (leq i j) ->
    P (leq (next i) (next j))
  id (m a : X) :
    P (isMode m) ->
    P (isF a) ->
    P (valid m (pair a tip) a (node 0 m (pair a tip) a tip) (num 1))
  exchange (m g c t i d w : X) :
    P (valid m g c t i) ->
    P (perm g d w) ->
    P (valid m d c (node 1 m d c (pair w t)) (next i))
  oneR (m : X) :
    P (isMode m) ->
    P (valid m tip unitF (node 2 m tip unitF tip) (num 1))
  oneL (m g c t i : X) :
    P (valid m g c t i) ->
    P (valid m (pair unitF g) c (node 3 m (pair unitF g) c t) (next i))
  tensorR (m g a t i d b u j l k : X) :
    P (valid m g a t i) ->
    P (valid m d b u j) ->
    P (append g d l) ->
    P (maximum i j k) ->
    P (valid m l (times a b) (node 4 m l (times a b) (pair t u)) (next k))
  tensorL (m a b g c t i : X) :
    P (valid m (pair a (pair b g)) c t i) ->
    P (valid m (pair (times a b) g) c (node 5 m (pair (times a b) g) c t) (next i))
  lolliR (m a g b t i : X) :
    P (valid m (pair a g) b t i) ->
    P (valid m g (arrow a b) (node 6 m g (arrow a b) t) (next i))
  lolliL (m g a t i b d c u j l k : X) :
    P (valid m g a t i) ->
    P (valid m (pair b d) c u j) ->
    P (append g d l) ->
    P (maximum i j k) ->
    P (valid m (pair (arrow a b) l) c (node 7 m (pair (arrow a b) l) c (pair t u)) (next k))
  withR (m g a t i b u j k : X) :
    P (valid m g a t i) ->
    P (valid m g b u j) ->
    P (maximum i j k) ->
    P (valid m g (amp a b) (node 8 m g (amp a b) (pair t u)) (next k))
  withL1 (m a g c t i b : X) :
    P (valid m (pair a g) c t i) ->
    P (isF b) ->
    P (valid m (pair (amp a b) g) c (node 9 m (pair (amp a b) g) c t) (next i))
  withL2 (m b g c t i a : X) :
    P (valid m (pair b g) c t i) ->
    P (isF a) ->
    P (valid m (pair (amp a b) g) c (node 10 m (pair (amp a b) g) c t) (next i))
  plusR1 (m g a t i b : X) :
    P (valid m g a t i) ->
    P (isF b) ->
    P (valid m g (sumF a b) (node 11 m g (sumF a b) t) (next i))
  plusR2 (m g b t i a : X) :
    P (valid m g b t i) ->
    P (isF a) ->
    P (valid m g (sumF a b) (node 12 m g (sumF a b) t) (next i))
  plusL (m a g c t i b u j k : X) :
    P (valid m (pair a g) c t i) ->
    P (valid m (pair b g) c u j) ->
    P (maximum i j k) ->
    P (valid m (pair (sumF a b) g) c (node 13 m (pair (sumF a b) g) c (pair t u)) (next k))
  topR (m g : X) :
    P (isMode m) ->
    P (isCtx g) ->
    P (valid m g anyF (node 14 m g anyF tip) (num 1))
  zeroL (m g c : X) :
    P (isMode m) ->
    P (isCtx g) ->
    P (isF c) ->
    P (valid m (pair voidF g) c (node 15 m (pair voidF g) c tip) (num 1))
  promote (m g a t i : X) :
    P (valid m g a t i) ->
    P (reuse g) ->
    P (valid m g (box a) (node 16 m g (box a) t) (next i))
  derelict (m a g c t i : X) :
    P (valid m (pair a g) c t i) ->
    P (valid m (pair (box a) g) c (node 17 m (pair (box a) g) c t) (next i))
  weaken (m g c t i a : X) :
    P (valid m g c t i) ->
    P (isF a) ->
    P (valid m (pair (box a) g) c (node 18 m (pair (box a) g) c t) (next i))
  contract (m a g c t i : X) :
    P (valid m (pair (box a) (pair (box a) g)) c t i) ->
    P (valid m (pair (box a) g) c (node 19 m (pair (box a) g) c t) (next i))
  cut (g a t i d c u j l k : X) :
    P (valid (next tip) g a t i) ->
    P (valid (next tip) (pair a d) c u j) ->
    P (append g d l) ->
    P (maximum i j k) ->
    P (valid (next tip) l c (node 20 (next tip) l c (pair t u)) (next k))
  boundI (m g a t i n : X) :
    P (valid m g a t i) ->
    P (leq i n) ->
    P (bound m n g a)
  hideBound (m n g a : X) :
    P (bound m n g a) ->
    P (derivable m g a)
  display (g d k m n a : X) :
    P (append g d k) ->
    P (bound m n k a) ->
    P (withinR m n g d a)
  forget (m n g d a : X) :
    P (withinR m n g d a) ->
    P (derivableR m g d a)

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  next =>
    intro h
    exact {
      n0 := h.1.1
      ns := h.1.2.1
      freeMode := h.1.2.2.1
      fullMode := h.1.2.2.2.1
      fAtom := h.1.2.2.2.2.1
      fOne := h.1.2.2.2.2.2.1
      fTensor := h.1.2.2.2.2.2.2.1
      fArrow := h.1.2.2.2.2.2.2.2.1
      fAmp := h.1.2.2.2.2.2.2.2.2.1
      fSum := h.1.2.2.2.2.2.2.2.2.2.1
      fTop := h.1.2.2.2.2.2.2.2.2.2.2.1
      fZero := h.1.2.2.2.2.2.2.2.2.2.2.2.1
      fBang := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      nilCtx := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2
      consCtx := h.2.1.1
      appNil := h.2.1.2.1
      appCons := h.2.1.2.2.1
      emptyPerm := h.2.1.2.2.2.1
      keepPerm := h.2.1.2.2.2.2.1
      swapPerm := h.2.1.2.2.2.2.2.1
      transPerm := h.2.1.2.2.2.2.2.2.1
      outerBang := h.2.1.2.2.2.2.2.2.2.1
      reuseNil := h.2.1.2.2.2.2.2.2.2.2.1
      reuseCons := h.2.1.2.2.2.2.2.2.2.2.2
      maxZero := h.2.2.1.1
      maxRight := h.2.2.1.2.1
      maxBoth := h.2.2.1.2.2.1
      leZero := h.2.2.1.2.2.2.1
      leBoth := h.2.2.1.2.2.2.2.1
      id := h.2.2.1.2.2.2.2.2.1
      exchange := h.2.2.1.2.2.2.2.2.2.1
      oneR := h.2.2.1.2.2.2.2.2.2.2
      oneL := h.2.2.2.1.1
      tensorR := h.2.2.2.1.2.1
      tensorL := h.2.2.2.1.2.2.1
      lolliR := h.2.2.2.1.2.2.2.1
      lolliL := h.2.2.2.1.2.2.2.2.1
      withR := h.2.2.2.1.2.2.2.2.2.1
      withL1 := h.2.2.2.1.2.2.2.2.2.2
      withL2 := h.2.2.2.2.1.1
      plusR1 := h.2.2.2.2.1.2.1
      plusR2 := h.2.2.2.2.1.2.2.1
      plusL := h.2.2.2.2.1.2.2.2.1
      topR := h.2.2.2.2.1.2.2.2.2.1
      zeroL := h.2.2.2.2.1.2.2.2.2.2.1
      promote := h.2.2.2.2.1.2.2.2.2.2.2.1
      derelict := h.2.2.2.2.1.2.2.2.2.2.2.2
      weaken := h.2.2.2.2.2.1
      contract := h.2.2.2.2.2.2.1
      cut := h.2.2.2.2.2.2.2.1
      boundI := h.2.2.2.2.2.2.2.2.1
      hideBound := h.2.2.2.2.2.2.2.2.2.1
      display := h.2.2.2.2.2.2.2.2.2.2.1
      forget := h.2.2.2.2.2.2.2.2.2.2.2 }
  next =>
    intro h
    exact And.intro (And.intro h.n0 (
    And.intro h.ns (
    And.intro h.freeMode (
    And.intro h.fullMode (
    And.intro h.fAtom (
    And.intro h.fOne (
    And.intro h.fTensor (
    And.intro h.fArrow (
    And.intro h.fAmp (
    And.intro h.fSum (
    And.intro h.fTop (
    And.intro h.fZero (
    And.intro h.fBang (
    h.nilCtx)))))))))))))) (
    And.intro (And.intro h.consCtx (
    And.intro h.appNil (
    And.intro h.appCons (
    And.intro h.emptyPerm (
    And.intro h.keepPerm (
    And.intro h.swapPerm (
    And.intro h.transPerm (
    And.intro h.outerBang (
    And.intro h.reuseNil (
    h.reuseCons)))))))))) (
    And.intro (And.intro h.maxZero (
    And.intro h.maxRight (
    And.intro h.maxBoth (
    And.intro h.leZero (
    And.intro h.leBoth (
    And.intro h.id (
    And.intro h.exchange (
    h.oneR)))))))) (
    And.intro (And.intro h.oneL (
    And.intro h.tensorR (
    And.intro h.tensorL (
    And.intro h.lolliR (
    And.intro h.lolliL (
    And.intro h.withR (
    h.withL1))))))) (
    And.intro (And.intro h.withL2 (
    And.intro h.plusR1 (
    And.intro h.plusR2 (
    And.intro h.plusL (
    And.intro h.topR (
    And.intro h.zeroL (
    And.intro h.promote (
    h.derelict)))))))) (
    (And.intro h.weaken (
    And.intro h.contract (
    And.intro h.cut (
    And.intro h.boundI (
    And.intro h.hideBound (
    And.intro h.display (
    h.forget))))))))))))

def Holds (x : Bits) : Prop := Higher.Derives .free [] (ask program x)

theorem rules : Laws Holds := (laws_iff _).mp (groundRules program .free (V := []) [])

end Logic.Reasoning.Specification.Propositional.Internal
