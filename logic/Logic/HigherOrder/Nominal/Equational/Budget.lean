import Logic.HigherOrder.Nominal.Equational.Supported
import Logic.HigherOrder.Nominal.Equational.Metatheory

namespace Logic.HigherOrder.Nominal
open Logic.Nominal.Sets

/-- Disposable ownership is supported even with a trivial resource action.
    One disposable token satisfies both one and the atom, but not !atom. -/
def budgetModel (S : Signature) (N : List (Ty S.arity)) : Scoped.SupportedModel S N where
  toScopedModel := allNameScoped S N
  resources := Logic.Budget.model 0
  action := ResourceAction.trivial (Logic.Budget.model 0)
  predicate := fun _ => Map.constant _ {
    predicate := {
      toFun := Logic.Budget.price 0 0
      finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl)) }
    stable := fun join discard own => (Logic.Budget.model 0).extend (i := 0) join discard own }

namespace Equational
variable {S : Signature} {N : List (Ty S.arity)}

theorem invalidBangFromWith {G} (hist : Scoped.History S N G) :
    Not (Valid (World.base hist) [.conj .one token] (.bang token)) := by
  intro valid
  let .intro env legal := tokenHistoryInhabited hist
  have output := valid (budgetModel S N).forget env (.intro legal (fun _ mem => nomatch mem)) ((1,0) : Logic.Budget.Stock)
  rw [Scoped.interpContextSingleton (budgetModel S N).forget (.conj .one token) env] at output
  exact Logic.Budget.notReusable 0 (output (Logic.Budget.affordable 0))

theorem invalidDuplicationFromWith {G} (hist : Scoped.History S N G) :
    Not (Valid (World.base hist) [.conj .one token] (.tensor token token)) := by
  intro valid
  let .intro env legal := tokenHistoryInhabited hist
  have output := valid (budgetModel S N).forget env (.intro legal (fun _ mem => nomatch mem)) ((1,0) : Logic.Budget.Stock)
  rw [Scoped.interpContextSingleton (budgetModel S N).forget (.conj .one token) env] at output
  exact Logic.Budget.tooFew 0 (output (Logic.Budget.affordable 0))

end Equational
end Logic.HigherOrder.Nominal
