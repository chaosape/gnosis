import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination
namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ImpredicativeIdentity
def signature : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def nilArgs : Substitution signature [] [] := Term.var
private def atom : Formula signature [] [[]] [] := .pred .here nilArgs
/-- The quantified identity type: forall P, P -o P. -/
def poly : Formula signature [] [] [] := .allPred [] (.lolli atom atom)
abbrev Proof := Tree .full (.empty : History signature [] [] []) [] poly
def identity : Proof := .allPredR (.lolliR .id)
/-- Instantiate polymorphic identity at its own quantified type, then apply
    it to an arbitrary certificate at that type. -/
def applySelf (p : Proof) : Proof :=
  .cut identity (.allPredL poly (.lolliL p .id))
private theorem rootTerminates (p : Proof) (no : p.hasCut = false) : Terminates (applySelf p) := by
  apply (nextTerminates_iff (p := applySelf p) (.intro rfl rfl)).mp
  dsimp [applySelf, identity, poly, atom, nilArgs, Formula.instantiatePredicate,
    Formula.replace, Replacement.single, Formula.openArguments, appendSubstitution,
    Formula.substitute, weakenPredicate] at *
  rw [Tree.sweep]
  simp only [Tree.hasCut, no, Bool.or_false, Bool.false_eq_true, dite_false]
  change Terminates (Tree.cut (.lolliR .id) (.lolliL p .id))
  apply (nextTerminates_iff (p := Tree.cut (.lolliR .id) (.lolliL p .id)) (.intro rfl rfl)).mp
  dsimp [poly, atom, nilArgs, Formula.instantiatePredicate,
    Formula.replace, Replacement.single, Formula.openArguments, appendSubstitution,
    Formula.substitute, weakenPredicate] at *
  rw [Tree.sweep]
  simp only [Tree.hasCut, no, Bool.or_false, Bool.false_eq_true, dite_false]
  apply (UnarySweep.exchange _).terminates
  apply (terminatesCutRightIdentity_iff _).mpr
  apply (terminatesCutRightIdentity_iff _).mpr
  exact terminatesOfCutFree p no
/-- Actual operational termination, including evaluation of an active argument.
    This handles this particular impredicative operator, not every allPred cut. -/
theorem applySelfTerminates (p : Proof) (finite : Terminates p) : Terminates (applySelf p) := by
  have acc := terminatesAccessible p finite
  clear finite
  induction acc with
  | intro p next ih =>
    cases active : p.hasCut with
    | false => exact rootTerminates p active
    | true =>
      have consumerActive : (Tree.allPredL (a := .lolli atom atom) poly (Tree.lolliL p .id)).hasCut = true := by
        change (p.hasCut || false) = true
        rw [active]
        rfl
      have step : Next (applySelf p.sweep.val) (applySelf p) :=
        identity.cutRightStep _ rfl consumerActive
      exact (nextTerminates_iff step).mp (ih p.sweep.val (.intro active rfl))

def chain : Nat -> Proof
  | 0 => identity
  | n + 1 => applySelf (chain n)

theorem chainAccepted (n : Nat) : (chain n).check = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (true && ((chain n).check && true)) = true
    rw [ih]
    rfl

/-- Every finite chain terminates; there is no fixed fuel bound hypothesis. -/
theorem chainTerminates (n : Nat) : Terminates (chain n) := by
  induction n with
  | zero => exact terminatesOfCutFree _ rfl
  | succ n ih => exact applySelfTerminates _ ih

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ImpredicativeIdentity
