import Lucifer.Derivation
import Lucifer.Metatheory.Occurrence
import Lucifer.Metatheory.Exponential

/-! Gentzen reduction by three structural inductions: on the formula, then the
    producer, then the consumer. Promotion uses simultaneous substitution
    in the innermost induction to handle contraction. -/
namespace Lucifer
open Formula

namespace Reduction

/-- The desired result with a fixed producer context and formula. -/
private def Substitutes (G : Context) (A : Formula) : Prop :=
  forall {D C}, CutFree (A :: D) C -> CutFree (G ++ D) C

/-- The remaining obligation when the consumer acts on the cut occurrence. -/
private def Principal (G : Context) : Formula -> Prop
  -- Promoted producers use promotedCut instead of this single-use induction.
  | bang _ => False
  | atom _ | top => True
  | one => forall {D C}, CutFree D C -> CutFree (G ++ D) C
  | X ** Y => forall {D C}, CutFree (X :: Y :: D) C -> CutFree (G ++ D) C
  | X -o Y => forall {V D C}, CutFree V X -> CutFree (Y :: D) C -> CutFree (G ++ (V ++ D)) C
  | X & Y => Substitutes G X /\ Substitutes G Y
  | plus X Y => forall {D C}, CutFree (X :: D) C -> CutFree (Y :: D) C -> CutFree (G ++ D) C
  | zero => forall {D C}, CutFree (G ++ D) C

/-- A left rule either acts on the cut occurrence or preserves it in the
    remaining context. In the second case use one permutation for all branches. -/
private theorem onLeft {G W D : Context} {A X C : Formula}
    (p : (X :: W).Perm (A :: D)) (red : Principal G A)
    (main : Principal G X -> CutFree (G ++ W) C)
    (commute : forall {T}, W.Perm (A :: T) -> CutFree (X :: (G ++ T)) C) :
    CutFree (G ++ D) C := by
  rcases Occurrence.cons p with head | tail
  . let .intro eq q := head
    subst A
    exact .exchange (q.append_left G) (main red)
  . let .intro T (.intro q s) := tail
    exact .exchange (List.perm_middle.symm.trans (s.append_left G)) (commute q)

/-- Pass a cut under a rule that introduces a prefix of new assumptions. -/
private theorem under {G W D : Context} {A C : Formula} (L : Context)
    (ih : forall {T}, (L ++ W).Perm (A :: T) -> CutFree (G ++ T) C)
    (p : W.Perm (A :: D)) : CutFree (L ++ (G ++ D)) C :=
  .exchange (List.perm_append_comm_assoc G L D)
    (ih ((p.append_left L).trans List.perm_middle))

private theorem consumer {G A} (d : CutFree G A) (red : Principal G A) :
    Substitutes G A := by
  suffices h : forall {W C}, CutFree W C -> forall {D}, W.Perm (A :: D) -> CutFree (G ++ D) C from
    fun {_ _} e => h e .rfl
  intro W C e
  induction e with
  | id =>
    intro D p
    cases p.singleton_eq
    simpa using d
  | exchange q _ ih => exact fun p => ih (q.trans p)
  | oneR =>
    intro D p
    cases p.nil_eq
  | oneL e ih =>
    intro D p
    exact onLeft p red (fun r => r e) (fun {_} q => .oneL (ih q))
  | tensorR e f ih1 ih2 =>
    intro D p
    rcases Occurrence.append p with left | right
    . let .intro T (.intro q s) := left
      apply Derives.exchange (s.append_left G)
      rw [<- List.append_assoc]
      exact .tensorR (ih1 q) f
    . let .intro T (.intro q s) := right
      exact .exchange ((List.perm_append_comm_assoc _ G _).trans (s.append_left G))
        (.tensorR e (ih2 q))
  | @tensorL W X Y C e ih =>
    intro D p
    exact onLeft p red (fun r => r e) (fun {_} q => .tensorL (under [X, Y] ih q))
  | @lolliR W X Y _ ih =>
    intro D p
    exact .lolliR (under [X] ih p)
  | @lolliL V W X Y C e f ih1 ih2 =>
    intro D p
    apply onLeft p red (fun r => r e f)
    intro T q
    rcases Occurrence.append q with left | right
    . let .intro U (.intro t u) := left
      apply Derives.exchange ((u.append_left G).cons (X -o Y))
      rw [<- List.append_assoc]
      exact .lolliL (ih1 t) f
    . let .intro U (.intro t u) := right
      apply Derives.exchange (((List.perm_append_comm_assoc V G U).trans
        (u.append_left G)).cons (X -o Y))
      exact .lolliL e (under [Y] ih2 t)
  | withR _ _ ih1 ih2 =>
    intro D p
    exact .withR (ih1 p) (ih2 p)
  | @withL1 W X Y C e ih =>
    intro D p
    exact onLeft p red (fun r => r.1 e) (fun {_} q => .withL1 (under [X] ih q))
  | @withL2 W X Y C e ih =>
    intro D p
    exact onLeft p red (fun r => r.2 e) (fun {_} q => .withL2 (under [Y] ih q))
  | plusR1 _ ih => exact fun p => .plusR1 (ih p)
  | plusR2 _ ih => exact fun p => .plusR2 (ih p)
  | @plusL W X Y C e f ih1 ih2 =>
    intro D p
    apply onLeft p red (fun r => r e f)
    intro T q
    exact .plusL (under [X] ih1 q) (under [Y] ih2 q)
  | topR => exact fun _ => .topR
  | zeroL =>
    intro D p
    exact onLeft p red (fun r => r) (fun {_} _ => .zeroL)
  | promote w _ _ =>
    intro D p
    let .intro B eq := w (p.mem_iff.mpr (.head _))
    subst A
    exact False.elim red
  | @derelict W X C _ ih =>
    intro D p
    exact onLeft p red False.elim (fun {_} q => .derelict (under [X] ih q))
  | weaken _ ih =>
    intro D p
    exact onLeft p red False.elim (fun {_} q => .weaken (ih q))
  | @contract W X C _ ih =>
    intro D p
    exact onLeft p red False.elim (fun {_} q => .contract (under [!X, !X] ih q))
  | cut h => cases h

private def Admissible (A : Formula) : Prop :=
  forall {G}, CutFree G A -> Substitutes G A

/-- Only the immediate subformulas are needed in a principal reduction. -/
private def Smaller : Formula -> Prop
  | atom _ | one | top | zero => True
  | bang X => Admissible X
  | X ** Y | X -o Y | X & Y | plus X Y => Admissible X /\ Admissible Y

private theorem producer {G A} (d : CutFree G A) : Smaller A -> Substitutes G A := by
  induction d with
  | id => intro _ D C e; exact e
  | exchange p _ ih =>
    intro h D C e
    exact .exchange (p.append_right D) (ih h e)
  | oneR =>
    intro _
    apply consumer .oneR
    intro D C e
    exact e
  | oneL _ ih =>
    intro h D C e
    exact .oneL (ih h e)
  | tensorR d1 d2 _ _ =>
    intro h
    apply consumer (.tensorR d1 d2)
    intro D C e
    -- Eliminate the second component first, then the first.
    rw [List.append_assoc]
    exact h.1 d1 (.exchange List.perm_middle (h.2 d2 (.exchange (.swap _ _ _) e)))
  | tensorL _ ih =>
    intro h D C e
    exact .tensorL (ih h e)
  | @lolliR G X Y d _ =>
    intro h
    apply consumer (.lolliR d)
    intro V D C f g
    -- Supply the argument to the body, then substitute the result.
    apply Derives.exchange (List.perm_append_comm_assoc V G D)
    rw [<- List.append_assoc]
    exact h.2 (h.1 f d) g
  | lolliL d _ _ ih =>
    intro h D C e
    simp only [List.cons_append, List.append_assoc]
    exact .lolliL d (ih h e)
  | withR d1 d2 _ _ =>
    intro h
    -- A principal projection selects one proof with the whole context.
    exact consumer (.withR d1 d2) (And.intro (h.1 d1) (h.2 d2))
  | withL1 _ ih =>
    intro h D C e
    exact .withL1 (ih h e)
  | withL2 _ ih =>
    intro h D C e
    exact .withL2 (ih h e)
  | plusR1 d _ =>
    intro h
    apply consumer (.plusR1 d)
    intro D C left _
    exact h.1 d left
  | plusR2 d _ =>
    intro h
    apply consumer (.plusR2 d)
    intro D C _ right
    exact h.2 d right
  | plusL _ _ ih1 ih2 =>
    intro h D C e
    exact .plusL (ih1 h e) (ih2 h e)
  | topR => exact fun _ => consumer .topR trivial
  | zeroL =>
    intro _ D C _
    exact .zeroL
  | promote g d _ =>
    intro h D C e
    exact promotedCut g d (h d) e
  | derelict _ ih =>
    intro h D C e
    exact .derelict (ih h e)
  | weaken _ ih =>
    intro h D C e
    exact .weaken (ih h e)
  | contract _ ih =>
    intro h D C e
    exact .contract (ih h e)
  | cut h => cases h

private theorem admissible (A : Formula) : Admissible A := by
  induction A with
  | atom | one | top | zero => exact fun {_} d => producer d trivial
  | bang X ih => exact fun {_} d => producer d ih
  | tensor X Y ih1 ih2 | lolli X Y ih1 ih2
  | conj X Y ih1 ih2 | plus X Y ih1 ih2 =>
    exact fun {_} d => producer d (.intro ih1 ih2)

end Reduction

/-- Substitute for one displayed occurrence. Exchange exposes any chosen position. -/
theorem cutAdmissible {G D A C} (d : CutFree G A) (e : CutFree (A :: D) C) :
    CutFree (G ++ D) C :=
  Reduction.admissible A d e

/-- Eliminate every cut, preserving the entire end sequent. -/
theorem cutElimination {G C} (d : Provable G C) : CutFree G C := by
  induction d with
  | id => exact .id
  | exchange p _ ih => exact .exchange p ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih1 ih2 => exact .tensorR ih1 ih2
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih1 ih2 => exact .lolliL ih1 ih2
  | withR _ _ ih1 ih2 => exact .withR ih1 ih2
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih1 ih2 => exact .plusL ih1 ih2
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote g _ ih => exact .promote g ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | cut _ _ _ ih1 ih2 => exact cutAdmissible ih1 ih2

end Lucifer
