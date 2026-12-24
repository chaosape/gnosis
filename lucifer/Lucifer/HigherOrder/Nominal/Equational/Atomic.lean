import Lucifer.HigherOrder.Nominal.Equational.Derivation

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Atomic congruence transports a derivation's conclusion without adding a
    cut. Equality hypotheses are already part of the shared reusable theory. -/
theorem convertAtom {G m} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (proof : Derives m hist Gamma C) :
    forall (p : PredicateSymbol S) (args : (i : Fin p.arity) -> Term S G (p.domain i)),
      C = .atom p args -> forall (args' : (i : Fin p.arity) -> Term S G (p.domain i)),
      AtomsEq hist p args args' -> Derives m hist Gamma (.atom p args') := by
  induction proof with
  | id => intro p args eq args' related; cases eq; exact .atomEq related
  | exchange perm _ ih => intro p args eq args' related; exact .exchange perm (ih p args eq args' related)
  | oneR => intro p args eq; cases eq
  | oneL _ ih => intro p args eq args' related; exact .oneL (ih p args eq args' related)
  | tensorR => intro p args eq; cases eq
  | tensorL _ ih => intro p args eq args' related; exact .tensorL (ih p args eq args' related)
  | lolliR => intro p args eq; cases eq
  | lolliL a _ _ ih => intro p args eq args' related; exact .lolliL a (ih p args eq args' related)
  | withR => intro p args eq; cases eq
  | withL1 _ ih => intro p args eq args' related; exact .withL1 (ih p args eq args' related)
  | withL2 _ ih => intro p args eq args' related; exact .withL2 (ih p args eq args' related)
  | plusR1 => intro p args eq; cases eq
  | plusR2 => intro p args eq; cases eq
  | plusL _ _ ih jh => intro p args eq args' related; exact .plusL (ih p args eq args' related) (jh p args eq args' related)
  | topR => intro p args eq; cases eq
  | zeroL => intro p args eq args' related; exact .zeroL
  | promote => intro p args eq; cases eq
  | derelict _ ih => intro p args eq args' related; exact .derelict (ih p args eq args' related)
  | weaken _ ih => intro p args eq args' related; exact .weaken (ih p args eq args' related)
  | contract _ ih => intro p args eq args' related; exact .contract (ih p args eq args' related)
  | allR => intro p args eq; cases eq
  | allL _ ih => intro p args eq args' related; exact .allL (ih p args eq args' related)
  | exR => intro p args eq; cases eq
  | @exL G hist Gamma s A C d ih =>
    intro p args eq args' related
    cases eq
    apply Derives.exL
    exact ih _ _ rfl _ (fun i => (World.Map.dropOrdinary s hist).transport (related i))
  | nablaR => intro p args eq; cases eq
  | @nablaL G hist Gamma s allowed A C d ih =>
    intro p args eq args' related
    cases eq
    apply Derives.nablaL
    exact ih _ _ rfl _ (fun i => (World.Map.dropFresh s allowed hist).transport (related i))
  | generic => intro p args eq; cases eq
  | blockR => intro p args eq; cases eq
  | @blockL G hist Gamma s allowed bodies C d ih =>
    intro p args eq args' related
    cases eq
    apply Derives.blockL
    exact ih _ _ rfl _ (fun i => (World.Map.dropFresh s allowed hist).transport (related i))
  | freshR => intro p args eq; cases eq
  | equalR => intro p args eq; cases eq
  | freshL _ ih => intro p args eq args' related; exact .freshL (ih p args eq args' related)
  | equalL _ ih => intro p args eq args' related; exact .equalL (ih p args eq args' related)
  | atomEq h =>
    intro p args eq args' related
    cases eq
    exact .atomEq (fun i => .trans (h i) (related i))
  | testL f _ ih =>
    intro p args eq args' related
    exact .testL f (ih p args eq args' (fun i => (related i).weaken (fun _ mem => .tail _ mem)))
  | absurd h => intro p args eq args' related; exact .absurd h
  | cut mode a _ _ ih => intro p args eq args' related; exact .cut mode a (ih p args eq args' related)

end Lucifer.HigherOrder.Nominal.Equational
