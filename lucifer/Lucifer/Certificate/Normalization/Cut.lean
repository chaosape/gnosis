import Lucifer.Certificate.Normalization.Occurrence
import Lucifer.Certificate.Normalization.Exponential

/-! Gentzen reduction by three structural inductions: on the formula, then the
    producer, then the consumer. Promotion uses simultaneous substitution
    in the innermost induction to handle contraction. -/
namespace Lucifer.Certificate.Normalization
open Formula

namespace Reduction

/-- The desired result with a fixed producer context and formula. -/
private def Substitutes (G : Context) (A : Formula) : Type :=
  forall {D C}, Free (A :: D) C -> Free (G ++ D) C

/-- The remaining obligation when the consumer acts on the cut occurrence. -/
private def Principal (G : Context) : Formula -> Type
  -- Promoted producers use promotedCut instead of this single-use induction.
  | bang _ => Empty
  | atom _ | top => Unit
  | one => forall {D C}, Free D C -> Free (G ++ D) C
  | X ** Y => forall {D C}, Free (X :: Y :: D) C -> Free (G ++ D) C
  | X -o Y => forall {V D C}, Free V X -> Free (Y :: D) C -> Free (G ++ (V ++ D)) C
  | X & Y => Prod (Substitutes G X) (Substitutes G Y)
  | plus X Y => forall {D C}, Free (X :: D) C -> Free (Y :: D) C -> Free (G ++ D) C
  | zero => forall {D C}, Free (G ++ D) C

/-- A left rule either acts on the cut occurrence or preserves it in the
    remaining context. In the second case use one permutation for all branches. -/
private def onLeft {G W D : Context} {A X C : Formula}
    (p : (X :: W).Perm (A :: D)) (red : Principal G A)
    (main : Principal G X -> Free (G ++ W) C)
    (commute : forall {T}, W.Perm (A :: T) -> Free (X :: (G ++ T)) C) :
    Free (G ++ D) C := by
  rcases Occurrence.cons p with head | tail
  . let .intro eq q := head.down
    subst A
    exact .exchange (q.append_left G) (main red)
  . let .mk T (.intro q s) := tail
    exact .exchange (List.perm_middle.symm.trans (s.append_left G)) (commute q)

/-- Pass a cut under a rule that introduces a prefix of new assumptions. -/
private def under {G W D : Context} {A C : Formula} (L : Context)
    (ih : forall {T}, (L ++ W).Perm (A :: T) -> Free (G ++ T) C)
    (p : W.Perm (A :: D)) : Free (L ++ (G ++ D)) C :=
  .exchange (List.perm_append_comm_assoc G L D)
    (ih ((p.append_left L).trans List.perm_middle))

private def consumerAt {G A} (d : Free G A) (red : Principal G A)
    {W C} (e : Free W C) : forall {D}, W.Perm (A :: D) -> Free (G ++ D) C :=
  fun {D} => match e with
  | .id => by
    intro p
    cases p.singleton_eq
    simpa using d
  | .exchange q e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    exact fun p => ih (q.trans p)
  | .oneR => by
    intro p
    cases p.nil_eq
  | .oneL e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red (fun r => r e) (fun {_} q => .oneL (ih q))
  | .tensorR e f => by
    let ih1 := fun {D} => consumerAt d red e (D := D)
    let ih2 := fun {D} => consumerAt d red f (D := D)
    intro p
    rcases Occurrence.append p with left | right
    . let .mk T (.intro q s) := left
      apply Proof.exchange (s.append_left G)
      rw [<- List.append_assoc]
      exact .tensorR (ih1 q) f
    . let .mk T (.intro q s) := right
      exact .exchange ((List.perm_append_comm_assoc _ G _).trans (s.append_left G))
        (.tensorR e (ih2 q))
  | @Proof.tensorL _ W X Y C e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red (fun r => r e) (fun {_} q => .tensorL (under [X, Y] ih q))
  | @Proof.lolliR _ W X Y e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact .lolliR (under [X] ih p)
  | @Proof.lolliL _ V W X Y C e f => by
    let ih1 := fun {D} => consumerAt d red e (D := D)
    let ih2 := fun {D} => consumerAt d red f (D := D)
    intro p
    apply onLeft p red (fun r => r e f)
    intro T q
    rcases Occurrence.append q with left | right
    . let .mk U (.intro t u) := left
      apply Proof.exchange ((u.append_left G).cons (X -o Y))
      rw [<- List.append_assoc]
      exact .lolliL (ih1 t) f
    . let .mk U (.intro t u) := right
      apply Proof.exchange (((List.perm_append_comm_assoc V G U).trans
        (u.append_left G)).cons (X -o Y))
      exact .lolliL e (under [Y] ih2 t)
  | .withR e f => by
    let ih1 := fun {D} => consumerAt d red e (D := D)
    let ih2 := fun {D} => consumerAt d red f (D := D)
    intro p
    exact .withR (ih1 p) (ih2 p)
  | @Proof.withL1 _ W X Y C e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red (fun r => r.1 e) (fun {_} q => .withL1 (under [X] ih q))
  | @Proof.withL2 _ W X Y C e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red (fun r => r.2 e) (fun {_} q => .withL2 (under [Y] ih q))
  | .plusR1 e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    exact fun p => .plusR1 (ih p)
  | .plusR2 e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    exact fun p => .plusR2 (ih p)
  | @Proof.plusL _ W X Y C e f => by
    let ih1 := fun {D} => consumerAt d red e (D := D)
    let ih2 := fun {D} => consumerAt d red f (D := D)
    intro p
    apply onLeft p red (fun r => r e f)
    intro T q
    exact .plusL (under [X] ih1 q) (under [Y] ih2 q)
  | .topR => by
    exact fun _ => .topR
  | .zeroL => by
    intro p
    exact onLeft p red (fun r => r) (fun {_} _ => .zeroL)
  | .promote w _ => by
    intro p
    cases A <;> try (solve | exfalso; let .intro B eq := w (p.mem_iff.mpr (.head _)); cases eq)
    exact Empty.elim red
  | @Proof.derelict _ W X C e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red Empty.elim (fun {_} q => .derelict (under [X] ih q))
  | .weaken e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red Empty.elim (fun {_} q => .weaken (ih q))
  | @Proof.contract _ W X C e => by
    let ih := fun {D} => consumerAt d red e (D := D)
    intro p
    exact onLeft p red Empty.elim (fun {_} q => .contract (under [!X, !X] ih q))
  | .cut h _ _ => by
    cases h

termination_by structural e

private def consumer {G A} (d : Free G A) (red : Principal G A) : Substitutes G A :=
  fun e => consumerAt d red e .rfl

private def Admissible (A : Formula) : Type :=
  forall {G}, Free G A -> Substitutes G A

/-- Only the immediate subformulas are needed in a principal reduction. -/
private def Smaller : Formula -> Type
  | atom _ | one | top | zero => Unit
  | bang X => Admissible X
  | X ** Y | X -o Y | X & Y | plus X Y => Prod (Admissible X) (Admissible Y)

private def producer {G A} (d : Free G A) : Smaller A -> Substitutes G A :=
  match d with
  | .id => by
    intro _ D C e; exact e
  | .exchange p q => by
    let ih := producer q
    intro h D C e
    exact .exchange (p.append_right D) (ih h e)
  | .oneR => by
    intro _
    apply consumer .oneR
    intro D C e
    exact e
  | .oneL p => by
    let ih := producer p
    intro h D C e
    exact .oneL (ih h e)
  | .tensorR d1 d2 => by
    intro h
    apply consumer (.tensorR d1 d2)
    intro D C e
    -- Eliminate the second component first, then the first.
    rw [List.append_assoc]
    exact h.1 d1 (.exchange List.perm_middle (h.2 d2 (.exchange (.swap _ _ _) e)))
  | .tensorL p => by
    let ih := producer p
    intro h D C e
    exact .tensorL (ih h e)
  | @Proof.lolliR _ G X Y d => by
    intro h
    apply consumer (.lolliR d)
    intro V D C f g
    -- Supply the argument to the body, then substitute the result.
    apply Proof.exchange (List.perm_append_comm_assoc V G D)
    rw [<- List.append_assoc]
    exact h.2 (h.1 f d) g
  | .lolliL d q => by
    let ih := producer q
    intro h D C e
    simp only [List.cons_append, List.append_assoc]
    exact .lolliL d (ih h e)
  | .withR d1 d2 => by
    intro h
    -- A principal projection selects one proof with the whole context.
    exact consumer (.withR d1 d2) (Prod.mk (h.1 d1) (h.2 d2))
  | .withL1 p => by
    let ih := producer p
    intro h D C e
    exact .withL1 (ih h e)
  | .withL2 p => by
    let ih := producer p
    intro h D C e
    exact .withL2 (ih h e)
  | .plusR1 d => by
    intro h
    apply consumer (.plusR1 d)
    intro D C left _
    exact h.1 d left
  | .plusR2 d => by
    intro h
    apply consumer (.plusR2 d)
    intro D C _ right
    exact h.2 d right
  | .plusL p q => by
    let ih1 := producer p
    let ih2 := producer q
    intro h D C e
    exact .plusL (ih1 h e) (ih2 h e)
  | .topR => by
    exact fun _ => consumer .topR ()
  | .zeroL => by
    intro _ D C _
    exact .zeroL
  | .promote g d => by
    intro h D C e
    exact promotedCut g d (h d) e
  | .derelict p => by
    let ih := producer p
    intro h D C e
    exact .derelict (ih h e)
  | .weaken p => by
    let ih := producer p
    intro h D C e
    exact .weaken (ih h e)
  | .contract p => by
    let ih := producer p
    intro h D C e
    exact .contract (ih h e)
  | .cut h _ _ => by
    cases h

termination_by structural d

private def admissible (A : Formula) : Admissible A :=
  match A with
  | .atom _ | .one | .top | .zero => fun d => producer d ()
  | .bang X => fun d => producer d (admissible X)
  | .tensor X Y | .lolli X Y | .conj X Y | .plus X Y =>
    fun d => producer d (.mk (admissible X) (admissible Y))
termination_by structural A

end Reduction

/-- Substitute for one displayed occurrence. Exchange exposes any chosen position. -/
def cutAdmissible {G D A C} (d : Free G A) (e : Free (A :: D) C) :
    Free (G ++ D) C :=
  Reduction.admissible A d e

/-- Eliminate every cut, preserving the entire end sequent. -/
def cutElimination {G C} (d : Full G C) : Free G C :=
  match d with
  | .id => .id
  | .exchange p q => .exchange p (cutElimination q)
  | .oneR => .oneR
  | .oneL p => .oneL (cutElimination p)
  | .tensorR p q => .tensorR (cutElimination p) (cutElimination q)
  | .tensorL p => .tensorL (cutElimination p)
  | .lolliR p => .lolliR (cutElimination p)
  | .lolliL p q => .lolliL (cutElimination p) (cutElimination q)
  | .withR p q => .withR (cutElimination p) (cutElimination q)
  | .withL1 p => .withL1 (cutElimination p)
  | .withL2 p => .withL2 (cutElimination p)
  | .plusR1 p => .plusR1 (cutElimination p)
  | .plusR2 p => .plusR2 (cutElimination p)
  | .plusL p q => .plusL (cutElimination p) (cutElimination q)
  | .topR => .topR
  | .zeroL => .zeroL
  | .promote g p => .promote g (cutElimination p)
  | .derelict p => .derelict (cutElimination p)
  | .weaken p => .weaken (cutElimination p)
  | .contract p => .contract (cutElimination p)
  | .cut _ p q => cutAdmissible (cutElimination p) (cutElimination q)

termination_by structural d

end Lucifer.Certificate.Normalization
