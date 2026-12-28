import Logic.Reasoning.Higher.Syntax
import Logic.Reasoning.BinderTrial.Models
import Logic.Reasoning.BinderTrial.FixedPoints

/-! Constant-domain Kripke semantics over open syntax modulo conversion.
K supplies rigid typed parameters. The interpretation of every ordinary
relation respects conversion and persists to future worlds. No proof
judgment occurs in the model or in the fixed point construction. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst FixedPoints

def Same (f g : Subst V W) := forall a i, Conv (f a i) (g a i)

theorem Same.push {f g : Subst V W} {x y : Tm W s} (h : Same f g) (e : Conv x y) :
    Same (Subst.push x f) (Subst.push y g) := by
  intro _ i
  cases i with
  | head => exact e
  | tail => exact h _ _

theorem image_conv {f g : Subst V W} (h : Same f g) (x : Tm V s) :
    Conv (image f x) (image g x) := by
  induction x generalizing W with
  | var => exact h _ _
  | atom => exact .refl _
  | app _ _ ih jh => exact .app (ih h) (jh h)
  | @lam _ a _ t ih =>
      apply Conv.lam
      apply ih (f := lift a f) (g := lift a g)
      intro b i
      cases i with
      | head => exact .refl _
      | tail _ j =>
        have eq := (h b j).act (Action.ordinary (wk a))
        change Conv (image (wk a) _) (image (wk a) _) at eq
        rw [image_wk, image_wk] at eq
        exact eq

def value (f : Subst V K) (x : Tm V s) : SyntaxValue K s :=
  Quotient.mk (conversion K s) (image f x)

theorem value_congr {f g : Subst V K} (h : Same f g) (x : Tm V s) :
    value f x = value g x := Quotient.sound (image_conv h x)

theorem value_eq (e : Subst V K) (x y : Tm V a) :
    value e x = value e y <-> Conv (image e x) (image e y) :=
  Iff.intro (fun eq => Quotient.exact eq) (fun eq => Quotient.sound eq)

/-- A name is fresh if the conversion class admits a representative
omitting that name. This also handles a beta-redex erasing an argument. -/
def Apart (x : SyntaxValue K .name) (y : SyntaxValue K s) : Prop :=
  exists n, exists u : Tm K s, x = Quotient.mk _ (.atom n) /\
    y = Quotient.mk _ u /\ Not (List.Mem n u.support)

private def defaultValue : (s : Ty) -> s.value
  | .name => (0 : Nat)
  | .obj => ()
  | .code => Bits.tip
  | .arr _ t => fun _ => defaultValue t

theorem apart_irrefl (x : SyntaxValue K .name) : Not (Apart x x) := by
  intro h
  cases h; rename_i n h
  cases h; rename_i u h
  have cu : Conv (.atom n) u := Quotient.exact (h.1.symm.trans h.2.1)
  let f : Action K K := .mk (Assignment.identity K)
    (fun i => if i = n then .atom (n + 1) else .atom i)
  have fix : f.act u = u := by
    apply Action.fixed
    next => intro _ _; rfl
    next =>
      intro i hi
      have ne : Not (i = n) := fun e => h.2.2 (by rw [<- e]; exact hi)
      exact ite_eq_right ne
  have moved := cu.act f
  rw [fix] at moved
  have movedAtom : f.act (.atom n) = .atom (n+1) := by simp [f, Action.act]
  rw [movedAtom] at moved
  have bad : Conv (Tm.atom (V := K) (n+1)) (.atom n) := moved.trans cu.symm
  exact Nat.succ_ne_self n (bad.eval (fun s _ => defaultValue s))

structure Model (K : List Ty) where
  frame : KripkeFrame
  test : {a : Ty} -> Nat -> frame.World -> SyntaxValue K a -> Prop
  future : forall {a p w v} {x : SyntaxValue K a},
    frame.le w v -> test p w x -> test p v x

variable (M : Model K)
abbrev World := M.frame.World

theorem Generic.map {P Q : Nat -> Prop} (h : BinderTrial.Generic P)
    (f : forall n, P n -> Q n) : BinderTrial.Generic Q := by
  cases h; rename_i xs all
  exact Exists.intro xs (fun n k => f n (all n k))

/-- Disjoint union of the typed arguments. Tagging by position keeps
two predicates of the same arity distinct in the simultaneous operator. -/
inductive Input (K S : List Ty) where
  | atSlot {a : Ty} (i : Var S a) (x : SyntaxValue K a)

variable {S : List Ty}

/-- Evaluate one positive body at a persistent relation. -/
def Body.holds {V : List Ty} (R : Relation M.frame (Input K S))
    (w : World M) (e : Subst V K) : Body S V -> Prop
  | .call i t => R.holds w (.atSlot i (value e t))
  | .test p t => M.test p w (value e t)
  | .eq x y => value e x = value e y
  | .guard p t d => forall v, M.frame.le w v -> M.test p v (value e t) ->
      Body.holds R v e d
  | .both l r => Body.holds R w e l /\ Body.holds R w e r
  | .either l r => Body.holds R w e l \/ Body.holds R w e r
  | .all a d => forall v, M.frame.le w v -> forall x : Tm K a,
      Body.holds R v (push x e) d
  | .ex a d => exists x : Tm K a, Body.holds R w (push x e) d
  | .nabla d => BinderTrial.Generic fun n => Body.holds R w (push (.atom n) e) d

variable {M}
namespace Body

variable {p q : Relation M.frame (Input K S)} {w v : World M}

theorem congruent (d : Body S V) (w : World M) {e f : Subst V K} (h : Same e f) :
    holds M p w e d = holds M p w f d := by
  induction d generalizing w with
  | call | test | eq => simp only [holds, value_congr h]
  | guard _ _ _ ih => simp only [holds, value_congr h, ih _ h]
  | both _ _ ih jh | either _ _ ih jh => simp only [holds, ih _ h, jh _ h]
  | all _ _ ih | ex _ _ ih | nabla _ ih =>
      simp only [holds, ih _ (h.push (.refl _))]

theorem mono (d : Body S V) (e : Subst V K) (le : M.frame.le w v) (incl : Below p q)
    (h : holds M p w e d) : holds M q v e d := by
  induction d generalizing w v with
  | call => exact q.future le (incl _ _ h)
  | test => exact M.future le h
  | eq => exact h
  | both _ _ ih jh => exact And.intro (ih e le h.1) (jh e le h.2)
  | either _ _ ih jh => exact h.elim (fun l => Or.inl (ih e le l)) (fun r => Or.inr (jh e le r))
  | guard _ _ _ ih =>
    intro u above t
    exact ih e (M.frame.refl u) (h u (M.frame.trans le above) t)
  | all _ _ ih =>
    intro u above x
    exact ih _ (M.frame.refl u) (h u (M.frame.trans le above) x)
  | ex _ _ ih =>
    cases h; rename_i x hx
    exact Exists.intro x (ih _ le hx)
  | nabla _ ih => exact Generic.map h (fun _ hn => ih _ le hn)

def eval (M : Model K) (d : Block S) (p : Relation M.frame (Input K S))
    (w : World M) : Input K S -> Prop
  | .atSlot i x =>
    Quotient.lift (fun t => holds M p w (push t empty) (d.get i))
      (fun _ _ eq => congruent (d.get i) w (Same.push (fun _ j => nomatch j) eq)) x

def operator (M : Model K) (d : Block S) : Operator M.frame (Input K S) where
  step := fun p =>
    { holds := eval M d p
      future := by
        intro w v arg
        cases arg with
        | atSlot i x =>
          induction x using Quotient.inductionOn with
          | _ t =>
            exact fun le => mono (d.get i) (push t empty) le (p := p) (q := p) (fun _ _ h => h) }
  mono := by
    intro p q inc w arg
    cases arg with
    | atSlot i x =>
      induction x using Quotient.inductionOn with
      | _ t => exact mono (d.get i) (push t empty) (M.frame.refl w) inc

def solution (M : Model K) (k : Kind) (d : Block S) : Relation M.frame (Input K S) :=
  match k with
  | .least => (operator M d).least
  | .greatest => (operator M d).greatest

theorem equation (k : Kind) (d : Block S) (w : World M) (x : Input K S) :
    (solution M k d).holds w x <->
      ((operator M d).step (solution M k d)).holds w x := by
  cases k with
  | least => exact (operator M d).least_eq w x
  | greatest => exact (operator M d).greatest_eq w x

end Body

end Logic.Reasoning.Higher
