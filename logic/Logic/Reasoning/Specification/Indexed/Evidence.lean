import Logic.Reasoning.Specification.Indexed.Freshness

/-! R proof of a pure fact relative to a finite ordered list of tests.
Membership evidence records a position. No clause accepts a linear
assumption as a fact or an arbitrary pair of convertible codes. -/
namespace Logic.Reasoning.Specification.Indexed.Evidence
open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (count)
open Action (single run)
variable {X : Type} [Algebra X]
set_option maxHeartbeats 1500000

def equal (s x y : X) := fork (leaf 0) (fork s (fork x y))
def fresh (s t x y : X) := fork (leaf 1) (fork s (fork t (fork x y)))
def sortOf (s : X) := mark 0 (Conversion.sortOf s)
def convertible (g s x y : X) := mark 0 (Conversion.equiv g s x y)
def typed (g s x : X) := mark 0 (Conversion.typed g s x)
def evaluate (e x y : X) := mark 0 (Conversion.evaluate e x y)
def apart (n g h s t x y p : X) := mark 1 (Freshness.apart n g h s t x y p)
def position (l f i : X) := mark 2 (pair l (pair f i))
def proof (n g h l f p : X) := mark 3 (pair n (pair g (pair h (pair l (pair f p)))))
def inconsistent (n g h l p : X) := mark 4 (pair n (pair g (pair h (pair l p))))

namespace Local
def head : Program :=
  let f : Pattern 2 := .var 1
  let l : Pattern 2 := .var 0
  .bind (.bind (.head (position (fork f l) f (fork (leaf 0) l))))

def tail : Program :=
  let f : Pattern 4 := .var 3
  let l : Pattern 4 := .var 2
  let b : Pattern 4 := .var 1
  let i : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (position l f i)
    (.head (position (fork b l) f (fork (leaf 1) (fork b (fork l i)))))))))

def hyp : Program :=
  let n : Pattern 6 := .var 5
  let g : Pattern 6 := .var 4
  let h : Pattern 6 := .var 3
  let l : Pattern 6 := .var 2
  let f : Pattern 6 := .var 1
  let i : Pattern 6 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.need (position l f i)
    (.head (proof n g h l f (fork (leaf 0) (fork f i))))))))))

def convert : Program :=
  let n : Pattern 7 := .var 6
  let g : Pattern 7 := .var 5
  let h : Pattern 7 := .var 4
  let l : Pattern 7 := .var 3
  let s : Pattern 7 := .var 2
  let x : Pattern 7 := .var 1
  let y : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (sortOf s)
    (.need (convertible g s x y)
    (.head (proof n g h l (equal s x y) (fork (leaf 1) (fork s (fork x y)))))))))))))

def symm : Program :=
  let n : Pattern 8 := .var 7
  let g : Pattern 8 := .var 6
  let h : Pattern 8 := .var 5
  let l : Pattern 8 := .var 4
  let s : Pattern 8 := .var 3
  let x : Pattern 8 := .var 2
  let y : Pattern 8 := .var 1
  let p : Pattern 8 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (proof n g h l (equal s x y) p)
    (.head (proof n g h l (equal s y x) (fork (leaf 2) (fork s (fork x (fork y p))))))))))))))

def trans : Program :=
  let n : Pattern 10 := .var 9
  let g : Pattern 10 := .var 8
  let h : Pattern 10 := .var 7
  let l : Pattern 10 := .var 6
  let s : Pattern 10 := .var 5
  let x : Pattern 10 := .var 4
  let y : Pattern 10 := .var 3
  let z : Pattern 10 := .var 2
  let p : Pattern 10 := .var 1
  let q : Pattern 10 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (proof n g h l (equal s x y) p)
    (.need (proof n g h l (equal s y z) q)
    (.head (proof n g h l (equal s x z) (fork (leaf 3) (fork s (fork x (fork y (fork z (fork p q)))))))))))))))))))

def congr : Program :=
  let n : Pattern 12 := .var 11
  let g : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let l : Pattern 12 := .var 8
  let s : Pattern 12 := .var 7
  let t : Pattern 12 := .var 6
  let x : Pattern 12 := .var 5
  let y : Pattern 12 := .var 4
  let b : Pattern 12 := .var 3
  let p : Pattern 12 := .var 2
  let u : Pattern 12 := .var 1
  let v : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (proof n g h l (equal s x y) p)
    (.need (typed (fork s g) t b)
    (.need (evaluate (single x) b u)
    (.need (evaluate (single y) b v)
    (.head (proof n g h l (equal t u v) (fork (leaf 4) (fork s (fork t (fork x (fork y (fork b p)))))))))))))))))))))))

def history : Program :=
  let n : Pattern 9 := .var 8
  let g : Pattern 9 := .var 7
  let h : Pattern 9 := .var 6
  let l : Pattern 9 := .var 5
  let s : Pattern 9 := .var 4
  let t : Pattern 9 := .var 3
  let x : Pattern 9 := .var 2
  let y : Pattern 9 := .var 1
  let p : Pattern 9 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (apart n g h s t x y p)
    (.head (proof n g h l (fresh s t x y) (fork (leaf 5) (fork s (fork t (fork x (fork y p))))))))))))))))

def freshCongr : Program :=
  let n : Pattern 13 := .var 12
  let g : Pattern 13 := .var 11
  let h : Pattern 13 := .var 10
  let l : Pattern 13 := .var 9
  let s : Pattern 13 := .var 8
  let t : Pattern 13 := .var 7
  let a : Pattern 13 := .var 6
  let b : Pattern 13 := .var 5
  let x : Pattern 13 := .var 4
  let y : Pattern 13 := .var 3
  let p : Pattern 13 := .var 2
  let q : Pattern 13 := .var 1
  let u : Pattern 13 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (proof n g h l (equal s a b) p)
    (.need (proof n g h l (equal t x y) q)
    (.need (proof n g h l (fresh s t a x) u)
    (.head (proof n g h l (fresh s t b y) (fork (leaf 6) (fork s (fork t (fork a (fork b (fork x (fork y (fork p (fork q u))))))))))))))))))))))))))

def conflict : Program :=
  let n : Pattern 7 := .var 6
  let g : Pattern 7 := .var 5
  let h : Pattern 7 := .var 4
  let l : Pattern 7 := .var 3
  let s : Pattern 7 := .var 2
  let x : Pattern 7 := .var 1
  let p : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (proof n g h l (fresh s s x x) p)
    (.head (inconsistent n g h l (fork s (fork x p)))))))))))

def program : Program :=
  (.alt (.alt (.alt head
    tail)
    (.alt hyp
    (.alt convert
    symm)))
    (.alt (.alt trans
    congr)
    (.alt history
    (.alt freshCongr
    conflict))))

structure Laws (P : X -> Prop) : Prop where
  head : forall f l, P (position (fork f l) f (fork (leaf 0) l))
  tail : forall f l b i, P (position l f i) -> P (position (fork b l) f (fork (leaf 1) (fork b (fork l i))))
  hyp : forall n g h l f i, P (position l f i) -> P (proof n g h l f (fork (leaf 0) (fork f i)))
  convert : forall n g h l s x y, P (sortOf s) -> P (convertible g s x y) -> P (proof n g h l (equal s x y) (fork (leaf 1) (fork s (fork x y))))
  symm : forall n g h l s x y p, P (proof n g h l (equal s x y) p) -> P (proof n g h l (equal s y x) (fork (leaf 2) (fork s (fork x (fork y p)))))
  trans : forall n g h l s x y z p q, P (proof n g h l (equal s x y) p) -> P (proof n g h l (equal s y z) q) -> P (proof n g h l (equal s x z) (fork (leaf 3) (fork s (fork x (fork y (fork z (fork p q)))))))
  congr : forall n g h l s t x y b p u v, P (proof n g h l (equal s x y) p) -> P (typed (fork s g) t b) -> P (evaluate (single x) b u) -> P (evaluate (single y) b v) -> P (proof n g h l (equal t u v) (fork (leaf 4) (fork s (fork t (fork x (fork y (fork b p)))))))
  history : forall n g h l s t x y p, P (apart n g h s t x y p) -> P (proof n g h l (fresh s t x y) (fork (leaf 5) (fork s (fork t (fork x (fork y p))))))
  freshCongr : forall n g h l s t a b x y p q u, P (proof n g h l (equal s a b) p) -> P (proof n g h l (equal t x y) q) -> P (proof n g h l (fresh s t a x) u) -> P (proof n g h l (fresh s t b y) (fork (leaf 6) (fork s (fork t (fork a (fork b (fork x (fork y (fork p (fork q u))))))))))
  conflict : forall n g h l s x p, P (proof n g h l (fresh s s x x) p) -> P (inconsistent n g h l (fork s (fork x p)))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  . intro h
    exact {
      head := h.1.1.1
      tail := h.1.1.2
      hyp := h.1.2.1
      convert := h.1.2.2.1
      symm := h.1.2.2.2
      trans := h.2.1.1
      congr := h.2.1.2
      history := h.2.2.1
      freshCongr := h.2.2.2.1
      conflict := h.2.2.2.2 }
  . intro h
    exact (And.intro (And.intro (And.intro h.head
    h.tail)
    (And.intro h.hyp
    (And.intro h.convert
    h.symm)))
    (And.intro (And.intro h.trans
    h.congr)
    (And.intro h.history
    (And.intro h.freshCongr
    h.conflict))))

end Local

def program : Program :=
  .alt (namespaceAt 0 Conversion.program) (.alt (namespaceAt 1 Freshness.program) Local.program)
variable (sig : Terms.SignatureData)
inductive Input : Bits -> Prop where
  | conversion {x} : Conversion.facts sig x -> Input (mark 0 x)
  | freshness {x} : Freshness.Input sig x -> Input (mark 1 x)
abbrev Query := Holds program (Input sig)

inductive Position : Bits -> Bits -> Bits -> Prop where
  | head {f l} :
    Position (fork f l) f (fork (leaf 0) l)
  | tail {f l b i} :
    Position l f i ->
    Position (fork b l) f (fork (leaf 1) (fork b (fork l i)))

inductive Proof : Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | hyp {n g h l f i} :
    Position l f i ->
    Proof n g h l f (fork (leaf 0) (fork f i))
  | convert {n g h l s x y} :
    Conversion.SortOK sig s ->
    Conversion.Related sig g s x y ->
    Proof n g h l (equal s x y) (fork (leaf 1) (fork s (fork x y)))
  | symm {n g h l s x y p} :
    Proof n g h l (equal s x y) p ->
    Proof n g h l (equal s y x) (fork (leaf 2) (fork s (fork x (fork y p))))
  | trans {n g h l s x y z p q} :
    Proof n g h l (equal s x y) p ->
    Proof n g h l (equal s y z) q ->
    Proof n g h l (equal s x z) (fork (leaf 3) (fork s (fork x (fork y (fork z (fork p q))))))
  | congr {n g h l s t x y b p u v} :
    Proof n g h l (equal s x y) p ->
    Terms.Typed sig (fork s g) t b ->
    Action.Eval (run (single x) b) u ->
    Action.Eval (run (single y) b) v ->
    Proof n g h l (equal t u v) (fork (leaf 4) (fork s (fork t (fork x (fork y (fork b p))))))
  | history {n g h l s t x y p} :
    Freshness.Fresh sig n g h s t x y p ->
    Proof n g h l (fresh s t x y) (fork (leaf 5) (fork s (fork t (fork x (fork y p)))))
  | freshCongr {n g h l s t a b x y p q u} :
    Proof n g h l (equal s a b) p ->
    Proof n g h l (equal t x y) q ->
    Proof n g h l (fresh s t a x) u ->
    Proof n g h l (fresh s t b y) (fork (leaf 6) (fork s (fork t (fork a (fork b (fork x (fork y (fork p (fork q u)))))))))

inductive Conflict : Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | conflict {n g h l s x p} :
    Proof sig n g h l (fresh s s x x) p ->
    Conflict n g h l (fork s (fork x p))

def meaning : Bits -> Prop
  | .pair i t => match count i, t with
    | 0, x => Conversion.Query sig x
    | 1, x => Freshness.Query sig x
    | 2, .pair l (.pair f w) => Position l f w
    | 3, .pair n (.pair g (.pair h (.pair l (.pair f w)))) => Proof sig n g h l f w
    | 4, .pair n (.pair g (.pair h (.pair l w))) => Conflict sig n g h l w
    | _, _ => False
  | _ => False

private theorem interpret {x} (q : Conversion.Query sig x) : Conversion.meaning sig x :=
  holds_iff.mp q _ (Conversion.closed sig) (fun _ => Conversion.inputs sig)

theorem closed : Closed program (meaning sig) := by
  refine .intro ((scoped_iff _ _ _).mpr (Theory.rules _ _)) (.intro
    ((scoped_iff _ _ _).mpr (Theory.rules _ _)) ((Local.laws_iff _).mpr ?_))
  exact {
    head _ _ :=
      Position.head
    tail _ _ _ _ r0 :=
      Position.tail r0
    hyp _ _ _ _ _ _ r0 :=
      Proof.hyp r0
    convert _ _ _ _ _ _ _ r0 r1 :=
      Proof.convert (interpret sig r0) (Conversion.related_iff.mp r1)
    symm _ _ _ _ _ _ _ _ r0 :=
      Proof.symm r0
    trans _ _ _ _ _ _ _ _ _ _ r0 r1 :=
      Proof.trans r0 r1
    congr _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 r2 r3 :=
      Proof.congr r0 (interpret sig r1) ((Action.eval_iff (m := .free)).mp (interpret sig r2)) ((Action.eval_iff (m := .free)).mp (interpret sig r3))
    history _ _ _ _ _ _ _ _ _ r0 :=
      Proof.history (Freshness.fresh_iff.mp r0)
    freshCongr _ _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 r2 :=
      Proof.freshCongr r0 r1 r2
    conflict _ _ _ _ _ _ _ r0 :=
      Conflict.conflict r0 }

theorem inputs {x} (h : Input sig x) : meaning sig x := by
  cases h with
  | conversion e => exact useEquation e
  | freshness e => exact useEquation e

theorem rules : Local.Laws (Query sig) :=
  (Local.laws_iff _).mp (Theory.rules program (Input sig)).2.2

variable {sig} {n g h l f w x : Bits}

theorem convert (p : Conversion.Query sig x) : Query sig (mark 0 x) :=
  Theory.lift 0 ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).1)
    (fun _ m => .conversion m) p

theorem transport (p : Freshness.Query sig x) : Query sig (mark 1 x) :=
  Theory.lift 1 ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).2.1)
    (fun _ m => .freshness m) p

theorem position_iff : Query sig (position l f w) <-> Position l f w := by
  refine Iff.intro (fun p => holds_iff.mp p _ (closed sig) (fun _ => inputs sig)) ?_
  intro p
  induction p with
  | head =>
    exact (rules sig).head _ _
  | tail _ ih0 =>
    exact (rules sig).tail _ _ _ _ ih0

theorem proof_iff : Query sig (proof n g h l f w) <-> Proof sig n g h l f w := by
  refine Iff.intro (fun p => holds_iff.mp p _ (closed sig) (fun _ => inputs sig)) ?_
  intro p
  induction p with
  | hyp r0 =>
    exact (rules sig).hyp _ _ _ _ _ _
      (position_iff.mpr r0)
  | convert r0 r1 =>
    exact (rules sig).convert _ _ _ _ _ _ _
      (convert (Conversion.typeProof r0))
      (convert (Conversion.related_iff.mpr r1))
  | symm _ ih0 =>
    exact (rules sig).symm _ _ _ _ _ _ _ _ ih0
  | trans _ _ ih0 ih1 =>
    exact (rules sig).trans _ _ _ _ _ _ _ _ _ _ ih0 ih1
  | congr _ r1 r2 r3 ih0 =>
    exact (rules sig).congr _ _ _ _ _ _ _ _ _ _ _ _ ih0
      (convert (Conversion.termProof r1))
      (convert (Conversion.computation r2))
      (convert (Conversion.computation r3))
  | history r0 =>
    exact (rules sig).history _ _ _ _ _ _ _ _ _
      (transport (Freshness.fresh_iff.mpr r0))
  | freshCongr _ _ _ ih0 ih1 ih2 =>
    exact (rules sig).freshCongr _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 ih2

theorem conflict_iff : Query sig (inconsistent n g h l w) <-> Conflict sig n g h l w := by
  refine Iff.intro (fun p => holds_iff.mp p _ (closed sig) (fun _ => inputs sig)) ?_
  intro p
  induction p with
  | conflict r0 =>
    exact (rules sig).conflict _ _ _ _ _ _ _
      (proof_iff.mpr r0)

end Logic.Reasoning.Specification.Indexed.Evidence
