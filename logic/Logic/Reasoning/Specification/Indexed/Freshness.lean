import Logic.Reasoning.Specification.Indexed.Conversion
import Logic.Reasoning.Specification.Indexed.History

/-! Freshness is generated at a declaration and moves along a checked
scope map. Map codes include hidden intermediate histories. The output
environment is executed by the same term action as beta substitution. -/
namespace Logic.Reasoning.Specification.Indexed.Freshness
open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (count)
open Mixed (decl)
open Action (unitEnv shift push under compose run)
open Terms (varCode)
variable {X : Type} [Algebra X]
set_option maxHeartbeats 1000000

def sortOf (s : X) := mark 0 (Terms.domain s)
def typed (g a x : X) := mark 0 (Terms.term g a x)
def termScope (n g h : X) := mark 1 (Mixed.history n h (leaf 0) g)
def allowed (n s : X) := mark 1 (Mixed.allowed n s)
def evaluate (e x y : X) := mark 2 (pair (run e x) y)
def maps (n g h d k w e : X) := mark 3 (pair n (pair g (pair h (pair d (pair k (pair w e))))))
def apart (n g h s t x y w : X) := mark 4 (pair n (pair g (pair h (pair s (pair t (pair x (pair y w)))))))
def erase (n h k : X) := mark 5 (pair n (pair h k))

namespace Local
def identity : Program :=
  let n : Pattern 3 := .var 2
  let g : Pattern 3 := .var 1
  let h : Pattern 3 := .var 0
  .bind (.bind (.bind (.need (termScope n g h)
    (.head (maps n g h g h (fork (leaf 0) (fork g h)) unitEnv)))))

def assign : Program :=
  let n : Pattern 9 := .var 8
  let g : Pattern 9 := .var 7
  let h : Pattern 9 := .var 6
  let d : Pattern 9 := .var 5
  let k : Pattern 9 := .var 4
  let s : Pattern 9 := .var 3
  let x : Pattern 9 := .var 2
  let w : Pattern 9 := .var 1
  let e : Pattern 9 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (maps n g h d k w e)
    (.need (typed d s x)
    (.head (maps n (fork s g) (decl 1 g s h) d k (fork (leaf 1) (fork g (fork d (fork h (fork k (fork s (fork x w))))))) (push x e)))))))))))))

def dropOrdinary : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let h : Pattern 4 := .var 1
  let s : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (termScope n g h)
    (.need (sortOf s)
    (.head (maps n g h (fork s g) (decl 1 g s h) (fork (leaf 2) (fork g (fork h s))) shift)))))))

def dropFresh : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let h : Pattern 4 := .var 1
  let s : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.need (termScope n g h)
    (.need (sortOf s)
    (.need (allowed n s)
    (.head (maps n g h (fork s g) (decl 2 g s h) (fork (leaf 3) (fork g (fork h s))) shift))))))))

def liftOrdinary : Program :=
  let n : Pattern 8 := .var 7
  let g : Pattern 8 := .var 6
  let h : Pattern 8 := .var 5
  let d : Pattern 8 := .var 4
  let k : Pattern 8 := .var 3
  let s : Pattern 8 := .var 2
  let w : Pattern 8 := .var 1
  let e : Pattern 8 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (maps n g h d k w e)
    (.need (sortOf s)
    (.head (maps n (fork s g) (decl 1 g s h) (fork s d) (decl 1 d s k) (fork (leaf 4) (fork g (fork d (fork h (fork k (fork s w)))))) (under e))))))))))))

def liftFresh : Program :=
  let n : Pattern 8 := .var 7
  let g : Pattern 8 := .var 6
  let h : Pattern 8 := .var 5
  let d : Pattern 8 := .var 4
  let k : Pattern 8 := .var 3
  let s : Pattern 8 := .var 2
  let w : Pattern 8 := .var 1
  let e : Pattern 8 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (maps n g h d k w e)
    (.need (sortOf s)
    (.need (allowed n s)
    (.head (maps n (fork s g) (decl 2 g s h) (fork s d) (decl 2 d s k) (fork (leaf 5) (fork g (fork d (fork h (fork k (fork s w)))))) (under e)))))))))))))

def composeMaps : Program :=
  let n : Pattern 11 := .var 10
  let g : Pattern 11 := .var 9
  let h : Pattern 11 := .var 8
  let d : Pattern 11 := .var 7
  let k : Pattern 11 := .var 6
  let u : Pattern 11 := .var 5
  let z : Pattern 11 := .var 4
  let w : Pattern 11 := .var 3
  let t : Pattern 11 := .var 2
  let e : Pattern 11 := .var 1
  let f : Pattern 11 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (maps n g h d k w e)
    (.need (maps n d k u z t f)
    (.head (maps n g h u z (fork (leaf 6) (fork g (fork d (fork h (fork k (fork u (fork z (fork w t)))))))) (compose e f)))))))))))))))

def newest : Program :=
  let n : Pattern 7 := .var 6
  let g : Pattern 7 := .var 5
  let h : Pattern 7 := .var 4
  let s : Pattern 7 := .var 3
  let t : Pattern 7 := .var 2
  let x : Pattern 7 := .var 1
  let y : Pattern 7 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (termScope n g h)
    (.need (sortOf s)
    (.need (allowed n s)
    (.need (typed g t x)
    (.need (evaluate shift x y)
    (.head (apart n (fork s g) (decl 2 g s h) s t (varCode (leaf 0)) y (fork (leaf 0) (fork g (fork h x))))))))))))))))

def transport : Program :=
  let n : Pattern 14 := .var 13
  let g : Pattern 14 := .var 12
  let h : Pattern 14 := .var 11
  let d : Pattern 14 := .var 10
  let k : Pattern 14 := .var 9
  let s : Pattern 14 := .var 8
  let t : Pattern 14 := .var 7
  let x : Pattern 14 := .var 6
  let y : Pattern 14 := .var 5
  let u : Pattern 14 := .var 4
  let v : Pattern 14 := .var 3
  let w : Pattern 14 := .var 2
  let q : Pattern 14 := .var 1
  let e : Pattern 14 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (maps n g h d k w e)
    (.need (apart n g h s t x y q)
    (.need (evaluate e x u)
    (.need (evaluate e y v)
    (.head (apart n d k s t u v (fork (leaf 1) (fork g (fork h (fork x (fork y (fork w q)))))))))))))))))))))))))

def empty : Program :=
  let n : Pattern 1 := .var 0
  .bind (.head (erase n (leaf 0) (leaf 0)))

def ordinary : Program :=
  let n : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let h : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let s : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (erase n h k)
    (.head (erase n (decl 1 g s h) (decl 1 g s k))))))))

def fresh : Program :=
  let n : Pattern 5 := .var 4
  let g : Pattern 5 := .var 3
  let h : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let s : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (erase n h k)
    (.head (erase n (decl 2 g s h) (decl 2 g s k))))))))

def predicate : Program :=
  let n : Pattern 5 := .var 4
  let p : Pattern 5 := .var 3
  let h : Pattern 5 := .var 2
  let k : Pattern 5 := .var 1
  let s : Pattern 5 := .var 0
  .bind (.bind (.bind (.bind (.bind (.need (erase n h k)
    (.head (erase n (decl 3 p s h) k)))))))

def program : Program :=
  (.alt (.alt (.alt identity
    (.alt assign
    dropOrdinary))
    (.alt dropFresh
    (.alt liftOrdinary
    liftFresh)))
    (.alt (.alt composeMaps
    (.alt newest
    transport))
    (.alt (.alt empty
    ordinary)
    (.alt fresh
    predicate))))

structure Laws (P : X -> Prop) : Prop where
  identity : forall n g h, P (termScope n g h) -> P (maps n g h g h (fork (leaf 0) (fork g h)) unitEnv)
  assign : forall n g h d k s x w e, P (maps n g h d k w e) -> P (typed d s x) -> P (maps n (fork s g) (decl 1 g s h) d k (fork (leaf 1) (fork g (fork d (fork h (fork k (fork s (fork x w))))))) (push x e))
  dropOrdinary : forall n g h s, P (termScope n g h) -> P (sortOf s) -> P (maps n g h (fork s g) (decl 1 g s h) (fork (leaf 2) (fork g (fork h s))) shift)
  dropFresh : forall n g h s, P (termScope n g h) -> P (sortOf s) -> P (allowed n s) -> P (maps n g h (fork s g) (decl 2 g s h) (fork (leaf 3) (fork g (fork h s))) shift)
  liftOrdinary : forall n g h d k s w e, P (maps n g h d k w e) -> P (sortOf s) -> P (maps n (fork s g) (decl 1 g s h) (fork s d) (decl 1 d s k) (fork (leaf 4) (fork g (fork d (fork h (fork k (fork s w)))))) (under e))
  liftFresh : forall n g h d k s w e, P (maps n g h d k w e) -> P (sortOf s) -> P (allowed n s) -> P (maps n (fork s g) (decl 2 g s h) (fork s d) (decl 2 d s k) (fork (leaf 5) (fork g (fork d (fork h (fork k (fork s w)))))) (under e))
  composeMaps : forall n g h d k u z w t e f, P (maps n g h d k w e) -> P (maps n d k u z t f) -> P (maps n g h u z (fork (leaf 6) (fork g (fork d (fork h (fork k (fork u (fork z (fork w t)))))))) (compose e f))
  newest : forall n g h s t x y, P (termScope n g h) -> P (sortOf s) -> P (allowed n s) -> P (typed g t x) -> P (evaluate shift x y) -> P (apart n (fork s g) (decl 2 g s h) s t (varCode (leaf 0)) y (fork (leaf 0) (fork g (fork h x))))
  transport : forall n g h d k s t x y u v w q e, P (maps n g h d k w e) -> P (apart n g h s t x y q) -> P (evaluate e x u) -> P (evaluate e y v) -> P (apart n d k s t u v (fork (leaf 1) (fork g (fork h (fork x (fork y (fork w q)))))))
  empty : forall n, P (erase n (leaf 0) (leaf 0))
  ordinary : forall n g h k s, P (erase n h k) -> P (erase n (decl 1 g s h) (decl 1 g s k))
  fresh : forall n g h k s, P (erase n h k) -> P (erase n (decl 2 g s h) (decl 2 g s k))
  predicate : forall n p h k s, P (erase n h k) -> P (erase n (decl 3 p s h) k)

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  . intro h
    exact {
      identity := h.1.1.1
      assign := h.1.1.2.1
      dropOrdinary := h.1.1.2.2
      dropFresh := h.1.2.1
      liftOrdinary := h.1.2.2.1
      liftFresh := h.1.2.2.2
      composeMaps := h.2.1.1
      newest := h.2.1.2.1
      transport := h.2.1.2.2
      empty := h.2.2.1.1
      ordinary := h.2.2.1.2
      fresh := h.2.2.2.1
      predicate := h.2.2.2.2 }
  . intro h
    exact (And.intro (And.intro (And.intro h.identity
    (And.intro h.assign
    h.dropOrdinary))
    (And.intro h.dropFresh
    (And.intro h.liftOrdinary
    h.liftFresh)))
    (And.intro (And.intro h.composeMaps
    (And.intro h.newest
    h.transport))
    (And.intro (And.intro h.empty
    h.ordinary)
    (And.intro h.fresh
    h.predicate))))

end Local

def program : Program := .alt (namespaceAt 0 Terms.program)
  (.alt (namespaceAt 1 Mixed.program) (.alt (namespaceAt 2 Action.program) Local.program))
variable (sig : Terms.SignatureData)
inductive Input : Bits -> Prop where
  | constant {x} : Terms.Input sig x -> Input (mark 0 x)
  | arity {x} : Mixed.facts sig.arity x -> Input (mark 1 x)
abbrev Query := Holds program (Input sig)

inductive Mapping : Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | identity {n g h} :
    Mixed.Well sig.arity n h (leaf 0) g ->
    Mapping n g h g h (fork (leaf 0) (fork g h)) unitEnv
  | assign {n g h d k s x w e} :
    Mapping n g h d k w e ->
    Terms.Typed sig d s x ->
    Mapping n (fork s g) (decl 1 g s h) d k (fork (leaf 1) (fork g (fork d (fork h (fork k (fork s (fork x w))))))) (push x e)
  | dropOrdinary {n g h s} :
    Mixed.Well sig.arity n h (leaf 0) g ->
    Mixed.TypeOK sig.arity s ->
    Mapping n g h (fork s g) (decl 1 g s h) (fork (leaf 2) (fork g (fork h s))) shift
  | dropFresh {n g h s} :
    Mixed.Well sig.arity n h (leaf 0) g ->
    Mixed.TypeOK sig.arity s ->
    Mixed.Member n s ->
    Mapping n g h (fork s g) (decl 2 g s h) (fork (leaf 3) (fork g (fork h s))) shift
  | liftOrdinary {n g h d k s w e} :
    Mapping n g h d k w e ->
    Mixed.TypeOK sig.arity s ->
    Mapping n (fork s g) (decl 1 g s h) (fork s d) (decl 1 d s k) (fork (leaf 4) (fork g (fork d (fork h (fork k (fork s w)))))) (under e)
  | liftFresh {n g h d k s w e} :
    Mapping n g h d k w e ->
    Mixed.TypeOK sig.arity s ->
    Mixed.Member n s ->
    Mapping n (fork s g) (decl 2 g s h) (fork s d) (decl 2 d s k) (fork (leaf 5) (fork g (fork d (fork h (fork k (fork s w)))))) (under e)
  | composeMaps {n g h d k u z w t e f} :
    Mapping n g h d k w e ->
    Mapping n d k u z t f ->
    Mapping n g h u z (fork (leaf 6) (fork g (fork d (fork h (fork k (fork u (fork z (fork w t)))))))) (compose e f)

inductive Fresh : Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | newest {n g h s t x y} :
    Mixed.Well sig.arity n h (leaf 0) g ->
    Mixed.TypeOK sig.arity s ->
    Mixed.Member n s ->
    Terms.Typed sig g t x ->
    Action.Eval (run shift x) y ->
    Fresh n (fork s g) (decl 2 g s h) s t (varCode (leaf 0)) y (fork (leaf 0) (fork g (fork h x)))
  | transport {n g h d k s t x y u v w q e} :
    Mapping sig n g h d k w e ->
    Fresh n g h s t x y q ->
    Action.Eval (run e x) u ->
    Action.Eval (run e y) v ->
    Fresh n d k s t u v (fork (leaf 1) (fork g (fork h (fork x (fork y (fork w q))))))

inductive Erasure : Bits -> Bits -> Bits -> Prop where
  | empty {n} :
    Erasure n (leaf 0) (leaf 0)
  | ordinary {n g h k s} :
    Erasure n h k ->
    Erasure n (decl 1 g s h) (decl 1 g s k)
  | fresh {n g h k s} :
    Erasure n h k ->
    Erasure n (decl 2 g s h) (decl 2 g s k)
  | predicate {n p h k s} :
    Erasure n h k ->
    Erasure n (decl 3 p s h) k

def meaning : Bits -> Prop
  | .pair i t => match count i, t with
    | 0, x => Terms.meaning sig x
    | 1, x => Mixed.Proved sig.arity x
    | 2, x => Reach Action.program x
    | 3, .pair n (.pair g (.pair h (.pair d (.pair k (.pair w e))))) =>
      Mapping sig n g h d k w e
    | 4, .pair n (.pair g (.pair h (.pair s (.pair u (.pair x (.pair y w)))))) =>
      Fresh sig n g h s u x y w
    | 5, .pair n (.pair h k) => Erasure n h k
    | _, _ => False
  | _ => False

theorem closed : Closed program (meaning sig) := by
  refine .intro ((scoped_iff _ _ _).mpr (Terms.closed sig)) (.intro
    ((scoped_iff _ _ _).mpr (Theory.rules _ _)) (.intro
    ((scoped_iff _ _ _).mpr (groundRules Action.program .free (V := []) []))
    ((Local.laws_iff _).mpr ?_)))
  exact {
    identity _ _ _ r0 :=
      Mapping.identity (Mixed.well_iff.mp r0)
    assign _ _ _ _ _ _ _ _ _ r0 r1 :=
      Mapping.assign r0 r1
    dropOrdinary _ _ _ _ r0 r1 :=
      Mapping.dropOrdinary (Mixed.well_iff.mp r0) r1
    dropFresh _ _ _ _ r0 r1 r2 :=
      Mapping.dropFresh (Mixed.well_iff.mp r0) r1 (Mixed.allowed_iff.mp r2)
    liftOrdinary _ _ _ _ _ _ _ _ r0 r1 :=
      Mapping.liftOrdinary r0 r1
    liftFresh _ _ _ _ _ _ _ _ r0 r1 r2 :=
      Mapping.liftFresh r0 r1 (Mixed.allowed_iff.mp r2)
    composeMaps _ _ _ _ _ _ _ _ _ _ _ r0 r1 :=
      Mapping.composeMaps r0 r1
    newest _ _ _ _ _ _ _ r0 r1 r2 r3 r4 :=
      Fresh.newest (Mixed.well_iff.mp r0) r1 (Mixed.allowed_iff.mp r2) r3 ((Action.eval_iff (m := .free)).mp r4)
    transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 r2 r3 :=
      Fresh.transport r0 r1 ((Action.eval_iff (m := .free)).mp r2) ((Action.eval_iff (m := .free)).mp r3)
    empty _ :=
      Erasure.empty
    ordinary _ _ _ _ _ r0 :=
      Erasure.ordinary r0
    fresh _ _ _ _ _ r0 :=
      Erasure.fresh r0
    predicate _ _ _ _ _ r0 :=
      Erasure.predicate r0 }

theorem inputs {x} (h : Input sig x) : meaning sig x := by
  cases h with
  | constant e => exact Terms.inputs sig e
  | arity e => exact useEquation e

theorem rules : Local.Laws (Query sig) :=
  (Local.laws_iff _).mp (Theory.rules program (Input sig)).2.2.2

variable {sig} {x y g d a n h k w e t : Bits}

theorem includeTerms (p : Terms.Query sig x) : Query sig (mark 0 x) :=
  Theory.lift 0 ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).1)
    (fun _ m => .constant m) p

theorem includeMixed (p : Mixed.Proved sig.arity x) : Query sig (mark 1 x) :=
  Theory.lift 1 ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).2.1)
    (fun _ m => .arity m) p

theorem computation (p : Action.Eval (run e x) y) : Query sig (evaluate e x y) :=
  (exact_iff _ _ _).mp ((Action.eval_iff (m := .free)).mpr p) _
    ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).2.2.1)

theorem mapping_iff : Query sig (maps n g h d k w e) <-> Mapping sig n g h d k w e := by
  refine Iff.intro (fun p => holds_iff.mp p _ (closed sig) (fun _ => inputs sig)) ?_
  intro p
  induction p with
  | identity r0 =>
    exact (rules sig).identity _ _ _
      (includeMixed (Mixed.well_iff.mpr r0))
  | assign _ r1 ih0 =>
    exact (rules sig).assign _ _ _ _ _ _ _ _ _ ih0
      (includeTerms ((Terms.typed_iff sig).mpr r1))
  | dropOrdinary r0 r1 =>
    exact (rules sig).dropOrdinary _ _ _ _
      (includeMixed (Mixed.well_iff.mpr r0))
      (includeTerms (Terms.liftTypes sig r1))
  | dropFresh r0 r1 r2 =>
    exact (rules sig).dropFresh _ _ _ _
      (includeMixed (Mixed.well_iff.mpr r0))
      (includeTerms (Terms.liftTypes sig r1))
      (includeMixed (Mixed.allowed_iff.mpr r2))
  | liftOrdinary _ r1 ih0 =>
    exact (rules sig).liftOrdinary _ _ _ _ _ _ _ _ ih0
      (includeTerms (Terms.liftTypes sig r1))
  | liftFresh _ r1 r2 ih0 =>
    exact (rules sig).liftFresh _ _ _ _ _ _ _ _ ih0
      (includeTerms (Terms.liftTypes sig r1))
      (includeMixed (Mixed.allowed_iff.mpr r2))
  | composeMaps _ _ ih0 ih1 =>
    exact (rules sig).composeMaps _ _ _ _ _ _ _ _ _ _ _ ih0 ih1

theorem fresh_iff : Query sig (apart n g h a t x y w) <-> Fresh sig n g h a t x y w := by
  refine Iff.intro (fun p => holds_iff.mp p _ (closed sig) (fun _ => inputs sig)) ?_
  intro p
  induction p with
  | newest r0 r1 r2 r3 r4 =>
    exact (rules sig).newest _ _ _ _ _ _ _
      (includeMixed (Mixed.well_iff.mpr r0))
      (includeTerms (Terms.liftTypes sig r1))
      (includeMixed (Mixed.allowed_iff.mpr r2))
      (includeTerms ((Terms.typed_iff sig).mpr r3))
      (computation r4)
  | transport r0 _ r2 r3 ih1 =>
    exact (rules sig).transport _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (mapping_iff.mpr r0) ih1
      (computation r2)
      (computation r3)

theorem erase_iff : Query sig (erase n h k) <-> Erasure n h k := by
  refine Iff.intro (fun p => holds_iff.mp p _ (closed sig) (fun _ => inputs sig)) ?_
  intro p
  induction p with
  | empty =>
    exact (rules sig).empty _
  | ordinary _ ih0 =>
    exact (rules sig).ordinary _ _ _ _ _ ih0
  | fresh _ ih0 =>
    exact (rules sig).fresh _ _ _ _ _ ih0
  | predicate _ ih0 =>
    exact (rules sig).predicate _ _ _ _ _ ih0

end Logic.Reasoning.Specification.Indexed.Freshness
