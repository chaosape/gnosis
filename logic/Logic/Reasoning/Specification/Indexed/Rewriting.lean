import Logic.Reasoning.Specification.Indexed.Evidence
import Logic.Reasoning.Specification.Indexed.Formulas
import Logic.Reasoning.Specification.Indexed.Basics

/-! Raw instance equality in R. Both endpoints use the same source
formula and replacement table. Arguments may differ only with equality
evidence at every position, even for unused variables. -/
namespace Logic.Reasoning.Specification.Indexed.Rewriting
open Higher.Horn Higher.Horn.Algebra BinderTrial Theory
open Propositional.Internal (count)
open Action (unitEnv)
open Traversal (act terms replace original supplyOne)
variable {X : Type} [Algebra X]
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

def scope (g : X) := mark 0 (Formulas.scope g)
def group (q : X) := mark 0 (Formulas.group q)
def formed (n p g a : X) := mark 0 (Formulas.form n p g a)
def equalAt (n g h l s a b w : X) := mark 1 (Evidence.proof n g h l (Evidence.equal s a b) w)
def merge (g d k : X) := mark 2 (Basics.combine g d k)
def compute (e x : X) := mark 3 (mark 1 (pair e x))
def table (n g h l u x y w : X) :=
  mark 4 (pair n (pair g (pair h (pair l (pair u (pair x (pair y w)))))))
def labels (n g p q x r : X) := mark 5 (pair n (pair g (pair p (pair q (pair x r)))))
def instanceOf (n g h p l a b w : X) :=
  mark 6 (pair n (pair g (pair h (pair p (pair l (pair a (pair b w)))))))

namespace Local
def empty : Program :=
  let n : Pattern 4 := .var 3
  let g : Pattern 4 := .var 2
  let h : Pattern 4 := .var 1
  let l : Pattern 4 := .var 0
  .bind (.bind (.bind (.bind (.head (table n g h l (leaf 0) (leaf 0) (leaf 0) (leaf 0))))))

def cons : Program :=
  let n : Pattern 12 := .var 11
  let g : Pattern 12 := .var 10
  let h : Pattern 12 := .var 9
  let l : Pattern 12 := .var 8
  let s : Pattern 12 := .var 7
  let u : Pattern 12 := .var 6
  let a : Pattern 12 := .var 5
  let b : Pattern 12 := .var 4
  let p : Pattern 12 := .var 3
  let x : Pattern 12 := .var 2
  let y : Pattern 12 := .var 1
  let w : Pattern 12 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (equalAt n g h l s a b p)
    (.need (table n g h l u x y w)
    (.head (table n g h l (fork s u) (fork a x) (fork b y) (fork p w))))))))))))))))

def none : Program :=
  let n : Pattern 3 := .var 2
  let g : Pattern 3 := .var 1
  let p : Pattern 3 := .var 0
  .bind (.bind (.bind (.head (labels n g p (leaf 0) (leaf 0) original))))

def more : Program :=
  let n : Pattern 9 := .var 8
  let g : Pattern 9 := .var 7
  let p : Pattern 9 := .var 6
  let k : Pattern 9 := .var 5
  let q : Pattern 9 := .var 4
  let a : Pattern 9 := .var 3
  let x : Pattern 9 := .var 2
  let r : Pattern 9 := .var 1
  let v : Pattern 9 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (merge k g v)
    (.need (formed n p v a)
    (.need (labels n g p q x r)
    (.head (labels n g p (fork k q) (fork a x) (supplyOne a r))))))))))))))

def substitute : Program :=
  let n : Pattern 17 := .var 16
  let g : Pattern 17 := .var 15
  let h : Pattern 17 := .var 14
  let p : Pattern 17 := .var 13
  let l : Pattern 17 := .var 12
  let a : Pattern 17 := .var 11
  let b : Pattern 17 := .var 10
  let q : Pattern 17 := .var 9
  let u : Pattern 17 := .var 8
  let z : Pattern 17 := .var 7
  let x : Pattern 17 := .var 6
  let y : Pattern 17 := .var 5
  let v : Pattern 17 := .var 4
  let w : Pattern 17 := .var 3
  let r : Pattern 17 := .var 2
  let c : Pattern 17 := .var 1
  let d : Pattern 17 := .var 0
  .bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.bind (.need (group q)
    (.need (scope u)
    (.need (formed n q u z)
    (.need (table n g h l u x y w)
    (.need (labels n g p q v r)
    (.need (compute (act (terms (Action.append x unitEnv)) z) c)
    (.need (compute (act (terms (Action.append y unitEnv)) z) d)
    (.need (compute (act (replace r) c) a)
    (.need (compute (act (replace r) d) b)
    (.head (instanceOf n g h p l a b (fork q (fork u (fork z (fork x (fork y (fork v w)))))))))))))))))))))))))))))))))

def program : Program :=
  (.alt (.alt empty
    cons)
    (.alt none
    (.alt more
    substitute)))

structure Laws (P : X -> Prop) : Prop where
  empty : forall n g h l, P (table n g h l (leaf 0) (leaf 0) (leaf 0) (leaf 0))
  cons : forall n g h l s u a b p x y w, P (equalAt n g h l s a b p) -> P (table n g h l u x y w) -> P (table n g h l (fork s u) (fork a x) (fork b y) (fork p w))
  none : forall n g p, P (labels n g p (leaf 0) (leaf 0) original)
  more : forall n g p k q a x r v, P (merge k g v) -> P (formed n p v a) -> P (labels n g p q x r) -> P (labels n g p (fork k q) (fork a x) (supplyOne a r))
  substitute : forall n g h p l a b q u z x y v w r c d, P (group q) -> P (scope u) -> P (formed n q u z) -> P (table n g h l u x y w) -> P (labels n g p q v r) -> P (compute (act (terms (Action.append x unitEnv)) z) c) -> P (compute (act (terms (Action.append y unitEnv)) z) d) -> P (compute (act (replace r) c) a) -> P (compute (act (replace r) d) b) -> P (instanceOf n g h p l a b (fork q (fork u (fork z (fork x (fork y (fork v w)))))))

theorem laws_iff (P : X -> Prop) : Closed program P <-> Laws P := by
  constructor
  . intro h
    exact {
      empty := h.1.1
      cons := h.1.2
      none := h.2.1
      more := h.2.2.1
      substitute := h.2.2.2 }
  . intro h
    exact (And.intro (And.intro h.empty
    h.cons)
    (And.intro h.none
    (And.intro h.more
    h.substitute)))

end Local

def program : Program := .alt (namespaceAt 0 Formulas.program)
  (.alt (namespaceAt 1 Evidence.program) (.alt (namespaceAt 2 Basics.program)
    (.alt (namespaceAt 3 Traversal.program) Local.program)))
variable (sig : Terms.SignatureData)
inductive Input : Bits -> Prop where
  | formation {x} : Formulas.facts sig x -> Input (mark 0 x)
  | evidence {x} : Evidence.Input sig x -> Input (mark 1 x)
abbrev Query := Holds program (Input sig)

inductive Table : Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | empty {n g h l} :
    Table n g h l (leaf 0) (leaf 0) (leaf 0) (leaf 0)
  | cons {n g h l s u a b p x y w} :
    Evidence.Proof sig n g h l (Evidence.equal s a b) p ->
    Table n g h l u x y w ->
    Table n g h l (fork s u) (fork a x) (fork b y) (fork p w)

inductive Labels : Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | none {n g p} :
    Labels n g p (leaf 0) (leaf 0) original
  | more {n g p k q a x r v} :
    Basics.Join k g v ->
    Formulas.Query sig (Formulas.form n p v a) ->
    Labels n g p q x r ->
    Labels n g p (fork k q) (fork a x) (supplyOne a r)

inductive Instance : Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Bits -> Prop where
  | substitute {n g h p l a b q u z x y v w r c d} :
    Formulas.Query sig (Formulas.group q) ->
    Formulas.Query sig (Formulas.scope u) ->
    Formulas.Query sig (Formulas.form n q u z) ->
    Table sig n g h l u x y w ->
    Labels sig n g p q v r ->
    Traversal.Eval (act (terms (Action.append x unitEnv)) z) c ->
    Traversal.Eval (act (terms (Action.append y unitEnv)) z) d ->
    Traversal.Eval (act (replace r) c) a ->
    Traversal.Eval (act (replace r) d) b ->
    Instance n g h p l a b (fork q (fork u (fork z (fork x (fork y (fork v w))))))

def meaning : Bits -> Prop
  | .pair i t => match count i, t with
    | 0, x => Formulas.Query sig x
    | 1, x => Evidence.meaning sig x
    | 2, x => Basics.meaning x
    | 3, x => Reach Traversal.program x
    | 4, .pair n (.pair g (.pair h (.pair l (.pair u (.pair x (.pair y w)))))) =>
      Table sig n g h l u x y w
    | 5, .pair n (.pair g (.pair p (.pair q (.pair x r)))) => Labels sig n g p q x r
    | 6, .pair n (.pair g (.pair h (.pair p (.pair l (.pair a (.pair b w)))))) =>
      Instance sig n g h p l a b w
    | _, _ => False
  | _ => False

theorem closed : Closed program (meaning sig) := by
  refine .intro ((scoped_iff _ _ _).mpr (Theory.rules _ _)) (.intro
    ((scoped_iff _ _ _).mpr (Evidence.closed sig)) (.intro
    ((scoped_iff _ _ _).mpr Basics.closed) (.intro
    ((scoped_iff _ _ _).mpr (groundRules Traversal.program .free (V := []) []))
    ((Local.laws_iff _).mpr ?_))))
  exact {
    empty _ _ _ _ :=
      Table.empty
    cons _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 :=
      Table.cons r0 r1
    none _ _ _ :=
      Labels.none
    more _ _ _ _ _ _ _ _ _ r0 r1 r2 :=
      Labels.more r0 r1 r2
    substitute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 :=
      Instance.substitute r0 r1 r2 r3 r4 (Traversal.eval_iff.mp r5) (Traversal.eval_iff.mp r6) (Traversal.eval_iff.mp r7) (Traversal.eval_iff.mp r8) }

theorem inputs {x} (h : Input sig x) : meaning sig x := by
  cases h with
  | formation e => exact useEquation e
  | evidence e => exact Evidence.inputs sig e

theorem rules : Local.Laws (Query sig) :=
  (Local.laws_iff _).mp (Theory.rules program (Input sig)).2.2.2.2

variable {sig} {n g h p l u x y a b w r q : Bits}

theorem formation (t : Formulas.Query sig x) : Query sig (mark 0 x) :=
  Theory.lift 0 ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).1)
    (fun _ m => .formation m) t

theorem evidence (t : Evidence.Query sig x) : Query sig (mark 1 x) :=
  Theory.lift 1 ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).2.1)
    (fun _ m => .evidence m) t

theorem basic (t : Basics.Holds x) : Query sig (mark 2 x) :=
  (exact_iff _ _ _).mp t _ ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).2.2.1)

theorem computation (t : Traversal.Eval x y) : Query sig (compute x y) :=
  (exact_iff _ _ _).mp (Traversal.eval_iff.mpr t) _
    ((scoped_iff _ _ _).mp (Theory.rules program (Input sig)).2.2.2.1)

theorem table_iff : Query sig (table n g h l u x y w) <-> Table sig n g h l u x y w := by
  refine Iff.intro (fun d => holds_iff.mp d _ (closed sig) (fun _ => inputs sig)) ?_
  intro t
  induction t with
  | empty => exact (rules sig).empty _ _ _ _
  | cons eq _ ih =>
    exact (rules sig).cons _ _ _ _ _ _ _ _ _ _ _ _ (evidence (Evidence.proof_iff.mpr eq)) ih

theorem labels_iff : Query sig (labels n g p q x r) <-> Labels sig n g p q x r := by
  refine Iff.intro (fun d => holds_iff.mp d _ (closed sig) (fun _ => inputs sig)) ?_
  intro t
  induction t with
  | none => exact (rules sig).none _ _ _
  | more j f _ ih =>
    exact (rules sig).more _ _ _ _ _ _ _ _ _ (basic (Basics.joinProof j)) (formation f) ih

theorem instance_iff :
    Query sig (instanceOf n g h p l a b w) <-> Instance sig n g h p l a b w := by
  refine Iff.intro (fun d => holds_iff.mp d _ (closed sig) (fun _ => inputs sig)) ?_
  intro t
  cases t with
  | substitute group scope form eq sub f k z d =>
    exact (rules sig).substitute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (formation group) (formation scope) (formation form) (table_iff.mpr eq)
      (labels_iff.mpr sub) (computation f) (computation k) (computation z) (computation d)

end Logic.Reasoning.Specification.Indexed.Rewriting
