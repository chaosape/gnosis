import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Termination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDemand

private def signature : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def nilArgs : Substitution signature [] [] := fun v => nomatch v
private def arrow : Formula signature [] [] [] := .lolli (.fixed .one) (.fixed .one)
private def evidence : InstanceTree (.empty : History signature [] [] []) [] arrow arrow :=
  .substitute arrow nilArgs nilArgs (Replacement.identity [] []) (fun v => nomatch v)

def producer : Nat -> Tree .full (.empty : History signature [] [] []) [] arrow
  | 0 => .lolliR .id
  | n + 1 => .rewrite evidence (producer n)

def nested (n : Nat) : Tree .full (.empty : History signature [] [] []) [] (.fixed .one) :=
  .cut (producer n) (.lolliL .oneR .id)

theorem producerAccepted (n : Nat) : (producer n).check = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem producerCutFree (n : Nat) : (producer n).hasCut = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem nestedAccepted (n : Nat) : (nested n).check = true := by
  change ((producer n).check && true) = true
  rw [producerAccepted n]
  rfl

/-- With demand exposure only at the outer rewrite, this accepted certificate
    was an exact self-loop. Recursive demand exposure closes that case. -/
theorem nestedTerminates : Terminates (nested 2) := .intro 64 rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDemand
