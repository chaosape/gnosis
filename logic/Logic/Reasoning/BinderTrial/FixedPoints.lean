import Logic.Reasoning.BinderTrial.Generic
import Logic.Reasoning.Model

/-! R18 semantic experiment for inductive and coinductive relations.
Use the same preorder of worlds as R. The quantification over persistent
relations below is external to R. An operator is a mathematical function
with checked monotonicity, not a syntax checker or a declaration rule. -/

namespace Logic.Reasoning.BinderTrial.FixedPoints

structure Relation (F : KripkeFrame) (X : Type) where
  holds : F.World -> X -> Prop
  future : forall {w v x}, F.le w v -> holds w x -> holds v x

variable {F : KripkeFrame} {X : Type}

def Below (p q : Relation F X) := forall w x, p.holds w x -> q.holds w x

structure Operator (F : KripkeFrame) (X : Type) where
  step : Relation F X -> Relation F X
  mono : forall {p q}, Below p q -> Below (step p) (step q)

namespace Operator

variable (op : Operator F X)

def least : Relation F X where
  holds := fun w x => forall p, Below (op.step p) p -> p.holds w x
  future := by
    intro w v x le h p closed
    exact p.future le (h p closed)

def greatest : Relation F X where
  holds := fun w x => exists p, Below p (op.step p) /\ p.holds w x
  future := by
    intro w v x le h
    cases h
    rename_i p hp
    exact Exists.intro p (And.intro hp.1 (p.future le hp.2))

theorem inductionRule (p : Relation F X) (closed : Below (op.step p) p) :
    Below op.least p := fun _ _ h => h p closed

theorem coinductionRule (p : Relation F X) (closed : Below p (op.step p)) :
    Below p op.greatest := fun _ _ h => Exists.intro p (And.intro closed h)

theorem foldLeast : Below (op.step op.least) op.least := by
  intro w x h p closed
  exact closed w x (op.mono (op.inductionRule p closed) w x h)

theorem unfoldGreatest : Below op.greatest (op.step op.greatest) := by
  intro w x h
  cases h
  rename_i p hp
  exact op.mono (op.coinductionRule p hp.1) w x (hp.1 w x hp.2)

theorem least_eq (w : F.World) (x : X) :
    op.least.holds w x <-> (op.step op.least).holds w x :=
  Iff.intro (op.inductionRule _ (op.mono op.foldLeast) w x) (op.foldLeast w x)

theorem greatest_eq (w : F.World) (x : X) :
    op.greatest.holds w x <-> (op.step op.greatest).holds w x :=
  Iff.intro (op.unfoldGreatest w x)
    (op.coinductionRule _ (op.mono op.unfoldGreatest) w x)

/-- Cofinite quantification preserves both persistence and monotonicity.
No claim that an arbitrary family is equivariant is needed here. -/
def generic (family : Nat -> Operator F X) : Operator F X where
  step := fun p =>
    { holds := fun w x => Generic (fun n => ((family n).step p).holds w x)
      future := by
        intro w v x le h
        cases h
        rename_i xs all
        exact Exists.intro xs (fun n hn =>
          ((family n).step p).future le (all n hn)) }
  mono := by
    intro p q sub w x h
    cases h
    rename_i xs all
    exact Exists.intro xs (fun n hn => (family n).mono sub w x (all n hn))

end Operator

/-- Each nonterminal state needs a permitted move and must handle
every permitted successor. The transition relation is rigid here. -/
def progress (terminal : X -> Prop) (step : X -> X -> Prop) : Operator F X where
  step := fun p =>
    { holds := fun w x => terminal x \/
        ((exists y, step x y) /\ forall y, step x y -> p.holds w y)
      future := by
        intro w v x le h
        exact h.elim Or.inl (fun live =>
          Or.inr (And.intro live.1 (fun y move => p.future le (live.2 y move)))) }
  mono := by
    intro p q sub w x h
    exact h.elim Or.inl (fun live =>
      Or.inr (And.intro live.1 (fun y move => sub w y (live.2 y move))))

def loop (F : KripkeFrame) : Operator F Unit :=
  progress (fun _ => False) (fun _ _ => True)

theorem loop_separates (w : F.World) :
    (loop F).greatest.holds w () /\ Not ((loop F).least.holds w ()) := by
  let all : Relation F Unit := { holds := fun _ _ => True, future := by intros; trivial }
  let none : Relation F Unit := { holds := fun _ _ => False, future := by intros; contradiction }
  constructor
  next =>
    apply (loop F).coinductionRule all _ w () True.intro
    intro _ _ _
    exact Or.inr (And.intro (Exists.intro () True.intro) (fun _ _ => True.intro))
  next =>
    apply (loop F).inductionRule none _ w ()
    intro _ _ h
    exact h.elim (fun absurd => absurd) (fun live => live.2 () True.intro)

/-- A negative self-dependency cannot in general be given even one
fixed point. The one-world instance of self-negation already fails. -/
theorem noNegativePoint (p : Prop) : Not (p <-> Not p) := by
  intro eq
  have neg : Not p := fun h => eq.mp h h
  exact neg (eq.mpr neg)

end Logic.Reasoning.BinderTrial.FixedPoints
