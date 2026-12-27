import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- A context that follows the actual sweep of an active hole. The surrounding
    context may contain cuts after the hole becomes cut-free. No normalization
    of those surrounding cuts is postulated. -/
structure EvaluationContext {P Q G H} (h : History S N P G) (k : History S N Q H)
    (g : Context S N P G) (d : Context S N Q H) (a : Formula S N P G) (c : Formula S N Q H) where
  apply : Tree .full h g a -> Tree .full k d c
  step : forall p, p.hasCut = true -> Next (apply p.sweep.val) (apply p)

namespace EvaluationContext

def unary {P Q G H} {h : History S N P G} {k : History S N Q H} {g d a c}
    (u : UnarySweep h k g d a c) : EvaluationContext h k g d a c :=
  .mk u.apply (fun p active => .intro ((u.hasCut p).trans active) (u.sweep p).symm)

def cutLeft {P G} {h : History S N P G} {g d a c} (q : Tree .full h (a :: d) c) :
    EvaluationContext h h g (g ++ d) a c := .mk (fun p => .cut p q) (fun p => p.cutLeftStep q)

def cutRight {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (no : p.hasCut = false) :
    EvaluationContext h h (a :: d) (g ++ d) c c :=
  .mk (fun q => .cut p q) (fun q => p.cutRightStep q no)

def compose {P Q R G H J} {h : History S N P G} {k : History S N Q H}
    {l : History S N R J} {g d e a b c}
    (outer : EvaluationContext k l d e b c) (inner : EvaluationContext h k g d a b) :
    EvaluationContext h l g e a c := by
  refine .mk (fun p => outer.apply (inner.apply p)) ?_
  intro p active
  have inside := inner.step p active
  have outside := outer.step (inner.apply p) inside.1
  exact .intro outside.1 ((congrArg outer.apply inside.2).trans outside.2)

theorem sweepTerminates_iff {P Q G H} {h : History S N P G} {k : History S N Q H}
    {g d a c} (u : EvaluationContext h k g d a c) (p : Tree .full h g a) :
    Terminates (u.apply p.sweep.val) <-> Terminates (u.apply p) := by
  cases active : p.hasCut with
  | false => rw [p.sweepCutFree active]
  | true => exact nextTerminates_iff (u.step p active)

theorem reduceTerminates_iff {P Q G H} {h : History S N P G} {k : History S N Q H}
    {g d a c} (u : EvaluationContext h k g d a c) (p : Tree .full h g a) (fuel : Nat) :
    Terminates (u.apply (p.reduce fuel).val) <-> Terminates (u.apply p) := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [p.reduceSuccessor fuel, ih]
    exact u.sweepTerminates_iff p

end EvaluationContext
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
