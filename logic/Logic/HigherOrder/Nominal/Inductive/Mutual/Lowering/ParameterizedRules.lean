import Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
import Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Application

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
open Kernel.Predicate (Slot)
open Nested
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {Q P : List (List (Ty S.arity))}

theorem fold (source : Source S N Q P) (h : check source = true) (params : Assignment S N Q)
    {K G} (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Template.instantiate (Slots.join params (definition (family source h params))) (source i))]
      (.mu (family source h params) i args) := by
  simpa only [fill] using Mutual.fold (family source h params) i w args

theorem unfold (source : Source S N Q P) (h : check source = true) (params : Assignment S N Q)
    {K G} (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu (family source h params) i args]
      (substituteFormula args (Template.instantiate (Slots.join params (definition (family source h params))) (source i))) := by
  simpa only [fill] using Mutual.unfold (family source h params) i w args

theorem eliminate (source : Source S N Q P) (h : check source = true) (params : Assignment S N Q)
    (inv : Assignment S N P) {K G m n} (i : Slot P K) {w : World S N G}
    {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J)
      [Template.instantiate (Slots.join params inv) (source j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (.mu (family source h params) i args :: delta) c := by
  apply Derives.muL (I := inv) _ equal (Nested.eliminateCuts client)
  intro J j
  simpa only [fill] using Nested.eliminateCuts (steps j)

theorem applyFamily (source : Source S N Q P) (h : check source = true) (params : Assignment S N Q)
    (inv : Assignment S N P) {K G l m n} (i : Slot P K) {w : World S N G}
    {args args' : Substitution S K G} {gamma delta c}
    (producer : Derives l w gamma (.mu (family source h params) i args))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J)
      [Template.instantiate (Slots.join params inv) (source j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := cutAdmissible (Nested.eliminateCuts producer) (eliminate source h params inv i steps equal client)

/-- Every accepted parameter occurrence is positive; arbitrary new formulas
    may instantiate it, including family calls and dependent nested solutions. -/
theorem parameterMonotone (source : Source S N Q P) (h : check source = true)
    {a b : Assignment S N Q} (ab : Nested.Entails a b) :
    Nested.Entails (definition (family source h a)) (definition (family source h b)) :=
  Nested.innerMonotone _ ab

end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
