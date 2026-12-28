import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Focus

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
variable {S : Signature} {N : List (Ty S.arity)} {P G}
  {h : History S N P G} {g : Context S N P G} {a b c : Formula S N P G}

/-- Count connective nodes, treating fixed leaves as atomic. Substituting
    a term or shifting a predicate index does not change this count. -/
def weight {P G} : Formula S N P G -> Nat
  | .pred _ _ | .fixed _ => 1
  | .tensor a b | .lolli a b | .conj a b | .plus a b => weight a + weight b + 1
  | .bang a | .all _ a | .ex _ a | .allPred _ a | .exPred _ a | .nabla _ _ a => weight a + 1

theorem weight_substitute {H} (sigma : Substitution S G H) (a : Formula S N P G) :
    weight (a.substitute sigma) = weight a := by
  induction a generalizing H <;> simp only [weight, Formula.substitute, *]

theorem weight_rename {Q} (rho : Renaming P Q) (a : Formula S N P G) :
    weight (a.rename rho) = weight a := by
  induction a generalizing Q <;> simp only [weight, Formula.rename, *]

def mass (g : Context S N P G) := (g.map weight).sum

theorem mass_cons : mass (a :: g) = weight a + mass g := rfl

theorem mass_term (s : Ty S.arity) (g : Context S N P G) :
    mass (weakenTerm s g) = mass g := by
  simp only [mass, weakenTerm, List.map_map, Function.comp_def, weight_substitute]

theorem mass_pred (K : List (Ty S.arity)) (g : Context S N P G) :
    mass (weakenPredicate K g) = mass g := by
  simp only [mass, weakenPredicate, List.map_map, Function.comp_def, weight_rename]

theorem mass_focus {d : Context S N P G} (f : Focus a g d) :
    mass g = weight a + mass d := by
  induction f with
  | head => rfl
  | tail _ ih => simp only [mass_cons, ih, Nat.add_left_comm]

/-- Select an occurrence by position, even if several formulas are equal. -/
inductive Scan {P G} (g : Context S N P G) where
  | clear (ok : g.any left = false)
  | found {a d} (f : Focus a g d) (active : left a = true)

def scan : (g : Context S N P G) -> Scan g
  | [] => .clear rfl
  | a :: g =>
    if yes : left a then .found .head yes
    else match scan g with
      | .clear ok => .clear (by simp [yes, ok])
      | .found f active => .found (.tail f) active

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Inversion
