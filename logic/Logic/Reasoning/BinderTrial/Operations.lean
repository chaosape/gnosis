import Logic.Reasoning.BinderTrial.Terms

/-! A representation test for higher-order syntax. An operation accepts
one simultaneous instance of its entire scope, including any captures.
Substitution acts on free variables only. It never substitutes for an atom.
This file describes syntactic operations before quotienting by conversion. -/

namespace Logic.Reasoning.BinderTrial

variable {V W U : List Ty} {a b : Ty}

namespace Assignment

def identity (V : List Ty) : Assignment V V := fun _ i => .var i

def comp (g : Assignment W U) (f : Assignment V W) : Assignment V U :=
  fun s i => (Action.ordinary g).act (f s i)

end Assignment

/-- A function that works in every target scope, including open ones,
and commutes with ordinary simultaneous substitutions. -/
structure Operation (V : List Ty) (b : Ty) where
  run : {W : List Ty} -> Assignment V W -> Tm W b
  natural : forall {W U : List Ty} (g : Assignment W U) (f : Assignment V W),
    (Action.ordinary g).act (run f) = run (Assignment.comp g f)

namespace Operation

def quote (op : Operation V b) := op.run (Assignment.identity V)

def interpret (t : Tm V b) : Operation V b where
  run := fun f => (Action.ordinary f).act t
  natural := by intro W U g f; exact Action.act_comp _ _ _

theorem quote_interpret (t : Tm V b) : (interpret t).quote = t :=
  Action.fixed t _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem represent (op : Operation V b) (f : Assignment V W) :
    (interpret op.quote).run f = op.run f :=
  op.natural f (Assignment.identity V)

theorem interpret_quote (op : Operation V b) : interpret op.quote = op := by
  cases op with
  | mk run natural =>
      unfold interpret
      congr
      funext W f
      exact natural f (Assignment.identity V)

theorem forall_iff (p : Operation V b -> Prop) :
    (forall op, p op) <-> forall t, p (interpret t) := by
  constructor
  next => exact fun h t => h _
  next =>
    intro h op
    rw [<- interpret_quote op]
    exact h _

/-- A unary body can also depend on the older scope V. Instantiating
its formal argument fixes the captures, even for repeated sorts. -/
def call (op : Operation (a :: V) b) (x : Tm V a) : Tm V b :=
  op.run (Action.plug x).vars

theorem beta (op : Operation (a :: V) b) (x : Tm V a) :
    Conv (.app (.lam op.quote) x) (op.call x) := by
  unfold call
  rw [<- op.represent]
  exact .beta _ _

/-- A body used by the experiment only has to be natural under ordinary
substitution. Fresh declaration is a different operation. -/
theorem call_subst (op : Operation (a :: V) b) (x : Tm V a)
    (f : Assignment V W) :
    (Action.ordinary f).act (op.call x) =
      (interpret (((Action.ordinary f).lift a).act op.quote)).call
        ((Action.ordinary f).act x) := by
  unfold call
  rw [<- op.represent]
  exact Action.act_plug _ _ _

end Operation
end Logic.Reasoning.BinderTrial
