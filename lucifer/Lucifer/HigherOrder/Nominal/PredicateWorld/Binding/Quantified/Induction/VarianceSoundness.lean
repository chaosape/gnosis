import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Variance

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Candidates
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem fixedEvaluation {P G Q H} {k : History S N Q H} (a : Inductive.Positive.Formula S N G)
    (e f : Candidates.Assignment k P G) (eq : @Eq (Substitution S G H) e.terms f.terms) :
    ((interpretation (.fixed a)).eval e) = ((interpretation (.fixed a)).eval f) := by
  cases e with
  | mk t p v r =>
    cases f with
    | mk u q w z =>
      change @Eq (Substitution S G H) @t @u at eq
      cases eq
      cases a <;> rfl

theorem slotOrder {P G Q H K} {k : History S N Q H} {mask : Mask P} {es : Context S N Q H}
    {e f : Candidates.Assignment k P G} (o : Assignment.Ordered mask es e f)
    (i : Inductive.Kernel.Predicate.Slot P K) (args : Substitution S K G) (active : mask i = true) :
    UnderContext es ((Expression.slot i args).eval e).predicate ((Expression.slot i args).eval f).predicate := by
  have result : UnderContext ((Action.arguments k (composeSubstitution args e.terms)).context
      ((Action.dropArguments k K).context es))
      ((e.values i).reindex (Action.arguments k (composeSubstitution args e.terms))).predicate
      ((f.values i).reindex (Action.arguments k (composeSubstitution args e.terms))).predicate :=
    UnderContext.reindex (o.active i active) _
  rw [Action.contextComposition, Action.dropOpen, Action.contextIdentity] at result
  change UnderContext es ((e.values i).reindex (Action.arguments k (composeSubstitution args e.terms))).predicate
      ((f.values i).reindex (Action.arguments k (composeSubstitution args f.terms))).predicate
  rw [<- o.terms]
  exact @result

theorem slotEqual {P G Q H K} {k : History S N Q H} {mask : Mask P} {es : Context S N Q H}
    {e f : Candidates.Assignment k P G} (o : Assignment.Ordered mask es e f)
    (i : Inductive.Kernel.Predicate.Slot P K) (args : Substitution S K G) (inactive : mask i = false) :
    ((Expression.slot i args).eval e) = ((Expression.slot i args).eval f) := by
  change (e.values i).reindex (Action.arguments k (composeSubstitution args e.terms)) =
    (f.values i).reindex (Action.arguments k (composeSubstitution args f.terms))
  rw [o.terms, o.inactive i inactive]

theorem nablaOrder {P G Q H s} {k : History S N Q H} (allowed : List.Mem s N)
    (a : Expression S N P (s :: G)) (e f : Candidates.Assignment k P G) (es : Context S N Q H)
    (step : forall {R J} (l : History S N R J) (m : Action k l),
      UnderContext (weakenTerm s (m.context es))
        (a.eval ((e.transport m).fresh s allowed)).predicate (a.eval ((f.transport m).fresh s allowed)).predicate) :
    UnderContext es ((a.nabla s allowed).eval e).predicate ((a.nabla s allowed).eval f).predicate := by
  apply UnderContext.closure
  intro R J l m g member
  let .intro bodies (.intro d (.intro gd hb)) := member
  subst g
  let target := a.eval ((f.transport m).fresh s allowed)
  have body := step l m (.fresh s allowed l) (Action.identity _) _ hb
  rw [Action.contextIdentity] at body
  have opened : target.predicate (.fresh s allowed l) (Action.identity _)
      (bodies ++ weakenTerm s (m.context es ++ d)) := by
    apply closedPerm target.closed target.natural _ body
    simp only [weakenTerm, List.map_append]
    have perm : ((weakenTerm s (m.context es) ++ bodies) ++ weakenTerm s d).Perm
        ((bodies ++ weakenTerm s (m.context es)) ++ weakenTerm s d) := List.perm_append_comm.append_right _
    simpa only [List.append_assoc, weakenTerm] using perm
  have raw : block s allowed a f l m (bodies.map (Formula.nabla s allowed) ++ (m.context es ++ d)) :=
    .intro bodies (.intro _ (.intro rfl opened))
  refine @closedPerm S N Q H k (close (block s allowed a f)) (closeClosed _) (closeNatural _)
    R J l m _ _ ?_ (@enter S N Q H k (block s allowed a f) (blockNatural s allowed a f) R J l m _ raw)
  have perm : ((bodies.map (Formula.nabla s allowed) ++ m.context es) ++ d).Perm
      ((m.context es ++ bodies.map (Formula.nabla s allowed)) ++ d) := List.perm_append_comm.append_right _
  simpa only [List.append_assoc] using perm

def Signed {P G} {h : History S N P G} (sign : Bool) (es : Context S N P G) (x y : Saturated h) : Prop :=
  if sign then UnderContext es x.predicate y.predicate else UnderContext es y.predicate x.predicate

/-- Signed syntax is monotone or antitone in arbitrary candidate families.
    This proof is structural, including impredicative predicate quantifiers. -/
theorem Variance.candidates {P G mask sign} {a : Formula S N P G} (v : Variance mask sign a) :
    forall {Q H} {k : History S N Q H} (e f : Candidates.Assignment k P G) (es : Context S N Q H),
      Reusable es -> Assignment.Ordered mask es e f -> Signed sign es ((interpretation a).eval e) ((interpretation a).eval f) := by
  induction v with
  | @fixed P G mask sign a =>
    intro Q H k e f es reuse o
    rw [fixedEvaluation a e f o.terms]
    cases sign <;> exact UnderContext.refl reuse _
  | @inactive P G K mask sign i args inactive =>
    intro Q H k e f es reuse o
    change Signed sign es ((Expression.slot i args).eval e) ((Expression.slot i args).eval f)
    rw [slotEqual o i args inactive]
    cases sign <;> exact UnderContext.refl reuse _
  | active i args active => intro Q H k e f es reuse o; exact slotOrder o i args active
  | @tensor P G mask sign a b _ _ ih jh =>
    intro Q H k e f es reuse o
    cases sign <;> exact UnderContext.tensor reuse (ih e f es reuse o) (jh e f es reuse o)
  | @lolli P G mask sign a b _ _ ih jh =>
    intro Q H k e f es reuse o
    cases sign <;> exact UnderContext.lolli reuse (ih e f es reuse o) (jh e f es reuse o)
  | @conj P G mask sign a b _ _ ih jh =>
    intro Q H k e f es reuse o
    cases sign <;> exact UnderContext.conj (ih e f es reuse o) (jh e f es reuse o)
  | @plus P G mask sign a b _ _ ih jh =>
    intro Q H k e f es reuse o
    cases sign <;> exact UnderContext.plus (ih e f es reuse o) (jh e f es reuse o)
  | @bang P G mask sign a _ ih =>
    intro Q H k e f es reuse o
    cases sign <;> exact UnderContext.bang reuse (ih e f es reuse o)
  | @all P G mask sign s a _ ih =>
    intro Q H k e f es reuse o
    cases sign <;> apply UnderContext.universal <;> intro R J l m t <;>
      exact ih _ _ _ (m.reusable reuse) ((o.transport m).term t)
  | @ex P G mask sign s a _ ih =>
    intro Q H k e f es reuse o
    cases sign <;> apply UnderContext.existential <;> intro R J l m t <;>
      exact ih _ _ _ (m.reusable reuse) ((o.transport m).term t)
  | @allPred P G mask sign K a _ ih =>
    intro Q H k e f es reuse o
    cases sign <;> apply UnderContext.universal <;> intro R J l m p <;>
      exact ih _ _ _ (m.reusable reuse) ((o.transport m).predicate p)
  | @exPred P G mask sign K a _ ih =>
    intro Q H k e f es reuse o
    cases sign <;> apply UnderContext.existential <;> intro R J l m p <;>
      exact ih _ _ _ (m.reusable reuse) ((o.transport m).predicate p)
  | @nabla P G mask sign s a allowed _ ih =>
    intro Q H k e f es reuse o
    have reuseFresh {R J} {l : History S N R J} (m : Action k l) : Reusable (weakenTerm s (m.context es)) := by
      have r := (Action.ofMap (.dropFresh l s allowed)).reusable (m.reusable reuse)
      rw [Action.freshContext] at r
      exact r
    cases sign <;> apply nablaOrder allowed (interpretation a) <;> intro R J l m <;>
      exact ih _ _ _ (reuseFresh m) ((o.transport m).fresh s allowed)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
