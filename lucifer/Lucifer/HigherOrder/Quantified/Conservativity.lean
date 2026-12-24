import Lucifer.HigherOrder.Quantified.Transport

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}

def QuantifierFree : {G : List (Ty S.arity)} -> Formula S p G -> Prop
  | _, .atom _ | _, .one | _, .top | _, .zero => True
  | _, .tensor A B | _, .lolli A B | _, .conj A B | _, .plus A B =>
      QuantifierFree A /\ QuantifierFree B
  | _, .bang A => QuantifierFree A
  | _, .all _ _ | _, .ex _ _ => False

/-- A total projection used only with checked QuantifierFree evidence below.
    Its arbitrary value on binders is never used to translate a quantifier rule. -/
def propositionalPart : Formula S p G -> Linear.Formula S p G
  | .atom a => .atom a
  | .one => .one
  | .tensor A B => .tensor (propositionalPart A) (propositionalPart B)
  | .lolli A B => .lolli (propositionalPart A) (propositionalPart B)
  | .conj A B => .conj (propositionalPart A) (propositionalPart B)
  | .plus A B => .plus (propositionalPart A) (propositionalPart B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (propositionalPart A)
  | .all _ _ | .ex _ _ => .top

theorem propositionalPartEmbed (A : Linear.Formula S p G) : propositionalPart (embed A) = A := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [embed, propositionalPart, ih, jh]
  | bang A ih => simp only [embed, propositionalPart, ih]

theorem embedQuantifierFree (A : Linear.Formula S p G) : QuantifierFree (embed A) := by
  induction A with
  | atom | one | top | zero => trivial
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh => exact .intro ih jh
  | bang A ih => exact ih

private def ContextFree (V : Context S p G) := forall A, List.Mem A V -> QuantifierFree A

private theorem contextFreeCons {V : Context S p G} {A : Formula S p G} :
    ContextFree (A :: V) <-> QuantifierFree A /\ ContextFree V := by
  constructor
  . intro h
    exact .intro (h A (.head V)) (fun B mem => h B (.tail A mem))
  . intro h B mem
    cases mem with
    | head => exact h.1
    | tail _ mem => exact h.2 B mem

private theorem contextFreeAppend {V D : Context S p G} :
    ContextFree (V ++ D) <-> ContextFree V /\ ContextFree D := by
  constructor
  . intro h
    exact .intro (fun A mem => h A (List.mem_append_left D mem))
      (fun A mem => h A (List.mem_append_right V mem))
  . intro h A mem
    exact (List.mem_append.mp mem).elim (h.1 A) (h.2 A)

private theorem reusablePart {V : Context S p G} (h : Reusable V) :
    Labelled.Reusable (V.map propositionalPart) := by
  intro A mem
  let .intro B (.intro hb eq) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B hb
  subst B
  exact .intro (propositionalPart C) rfl

/-- In a cut-free derivation with no quantifiers at its boundary, no quantifier
    rule can occur. This also covers promotion and contraction. -/
private theorem projectCutFree {V : Context S p G} {A : Formula S p G}
    (d : CutFree V A) : ContextFree V -> QuantifierFree A ->
    Linear.Derives .free (V.map propositionalPart) (propositionalPart A) := by
  induction d with
  | id => exact fun _ _ => .id
  | exchange perm _ ih =>
    intro ctx goal
    exact .exchange (perm.map propositionalPart)
      (ih (fun A mem => ctx A (perm.mem_iff.mp mem)) goal)
  | oneR => exact fun _ _ => .oneR
  | oneL _ ih => exact fun ctx goal => .oneL (ih (contextFreeCons.mp ctx).2 goal)
  | tensorR _ _ ih jh =>
    intro ctx goal
    have hs := contextFreeAppend.mp ctx
    simpa only [List.map_append, propositionalPart] using
      Labelled.Derives.tensorR (ih hs.1 goal.1) (jh hs.2 goal.2)
  | tensorL _ ih =>
    intro ctx goal
    have hs := contextFreeCons.mp ctx
    exact .tensorL (ih (contextFreeCons.mpr (.intro hs.1.1
      (contextFreeCons.mpr (.intro hs.1.2 hs.2)))) goal)
  | lolliR _ ih =>
    intro ctx goal
    exact .lolliR (ih (contextFreeCons.mpr (.intro goal.1 ctx)) goal.2)
  | lolliL _ _ ih jh =>
    intro ctx goal
    have hs := contextFreeCons.mp ctx
    have sides := contextFreeAppend.mp hs.2
    simpa only [List.map_cons, List.map_append, List.cons_append, propositionalPart] using
      Labelled.Derives.lolliL (ih sides.1 hs.1.1)
        (jh (contextFreeCons.mpr (.intro hs.1.2 sides.2)) goal)
  | withR _ _ ih jh => exact fun ctx goal => .withR (ih ctx goal.1) (jh ctx goal.2)
  | withL1 _ ih =>
    intro ctx goal
    have hs := contextFreeCons.mp ctx
    exact .withL1 (ih (contextFreeCons.mpr (.intro hs.1.1 hs.2)) goal)
  | withL2 _ ih =>
    intro ctx goal
    have hs := contextFreeCons.mp ctx
    exact .withL2 (ih (contextFreeCons.mpr (.intro hs.1.2 hs.2)) goal)
  | plusR1 _ ih => exact fun ctx goal => .plusR1 (ih ctx goal.1)
  | plusR2 _ ih => exact fun ctx goal => .plusR2 (ih ctx goal.2)
  | plusL _ _ ih jh =>
    intro ctx goal
    have hs := contextFreeCons.mp ctx
    exact .plusL (ih (contextFreeCons.mpr (.intro hs.1.1 hs.2)) goal)
      (jh (contextFreeCons.mpr (.intro hs.1.2 hs.2)) goal)
  | topR => exact fun _ _ => .topR
  | zeroL => exact fun _ _ => .zeroL
  | promote reusable _ ih => exact fun ctx goal => .promote (reusablePart reusable) (ih ctx goal)
  | derelict _ ih =>
    intro ctx goal
    have hs := contextFreeCons.mp ctx
    exact .derelict (ih (contextFreeCons.mpr (.intro hs.1 hs.2)) goal)
  | weaken _ ih => exact fun ctx goal => .weaken (ih (contextFreeCons.mp ctx).2 goal)
  | contract _ ih =>
    intro ctx goal
    exact .contract (ih (contextFreeCons.mpr (.intro (contextFreeCons.mp ctx).1 ctx)) goal)
  | allR => exact fun _ goal => goal.elim
  | exR => exact fun _ goal => goal.elim
  | allL => exact fun ctx _ => (contextFreeCons.mp ctx).1.elim
  | exL => exact fun ctx _ => (contextFreeCons.mp ctx).1.elim
  | cut eq => cases eq

/-- Adding typed quantifiers proves no new propositional higher-order sequents,
    even if the proposed proof uses cuts and quantified intermediate formulas. -/
theorem conservative {V : Linear.Context S p G} {A : Linear.Formula S p G}
    (d : Provable (V.map embed) (embed A)) : Linear.Derives .free V A := by
  have boundary : ContextFree (V.map embed) := by
    intro B mem
    let .intro C (.intro _ eq) := List.mem_map.mp mem
    subst B
    exact embedQuantifierFree C
  have h := projectCutFree (cutElimination d) boundary (embedQuantifierFree A)
  simp only [List.map_map, Function.comp_def, propositionalPartEmbed] at h
  have eq : V.map (fun x => x) = V := List.map_id V
  rw [eq] at h
  exact h

theorem provableEmbedIff {V : Linear.Context S p G} {A : Linear.Formula S p G} :
    Provable (V.map embed) (embed A) <-> Linear.Derives .full V A :=
  .intro (fun h => (conservative h).ofCutFree .full) embedDerivation

end Lucifer.HigherOrder.Quantified
