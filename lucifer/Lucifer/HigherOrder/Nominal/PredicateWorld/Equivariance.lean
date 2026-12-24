import Lucifer.HigherOrder.Nominal.PredicateWorld.Substitution

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal.Sets
open Inductive.Kernel.Predicate (Valuation valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Model parameters remain fixed while fresh declarations and all latent
    predicate supports are renamed together. -/
theorem legalPermute (M : Scoped.SupportedModel S N) {P G} (h : History S N P G)
    (rho : Valuation M P) (env : Environment M.toModel G) (legal : Legal M h rho env)
    (p : Permutation) (fixed : p.Fixes M.parameters) :
    Legal M h ((valuationSpace M P).action.act p rho) ((M.toModel.envSpace G).action.act p env) := by
  induction h with
  | empty => trivial
  | ordinary s h ih => exact ih rho env.2 legal
  | predicate K h ih => exact ih (fun i => rho (.there i)) env legal
  | fresh s allowed h ih =>
    let .intro prev (.intro a (.intro same (.intro outside fresh))) := legal
    refine .intro (ih rho env.2 prev) (.intro (p.apply a) (.intro ?_ (.intro ?_ (freshTransport fresh p))))
    . exact (congrArg ((M.types.interp s).action.act p) same).trans ((M.domain s allowed).equivariant p a).symm
    . intro mem
      have same : p.apply a = a := by
        have eq := congrArg p.unapply (fixed (p.apply a) mem)
        simpa only [p.leftInv] using eq
      rw [same] at mem
      exact outside mem

theorem legalPermuteIff (M : Scoped.SupportedModel S N) {P G} (h : History S N P G)
    (rho : Valuation M P) (env : Environment M.toModel G) (p : Permutation) (fixed : p.Fixes M.parameters) :
    Legal M h ((valuationSpace M P).action.act p rho) ((M.toModel.envSpace G).action.act p env) <->
      Legal M h rho env := by
  constructor
  . intro legal
    have inverseFixed : p.inverse.Fixes M.parameters := by
      intro a ha
      change p.unapply a = a
      exact (congrArg p.unapply (fixed a ha)).symm.trans (p.leftInv a)
    have result := legalPermute M h _ _ legal p.inverse inverseFixed
    change Legal M h ((valuationSpace M P).action.act p.inverse ((valuationSpace M P).action.act p rho))
      ((M.toModel.envSpace G).action.act p.inverse ((M.toModel.envSpace G).action.act p env)) at result
    rw [(valuationSpace M P).action.cancelLeft, (M.toModel.envSpace G).action.cancelLeft] at result
    exact result
  . intro legal
    exact legalPermute M h rho env legal p fixed

/-- Legality itself is a supported predicate, with the declared model
    parameters as a support. No chosen least supports are needed. -/
def legality (M : Scoped.SupportedModel S N) {P G} (h : History S N P G) :
    Predicate (environmentSpace M P G) where
  toFun := fun x => Legal M h x.1 x.2
  finite := .intro M.parameters (functionSupport.mpr (fun p hp x =>
    propext (legalPermuteIff M h x.1 x.2 p hp)))

end Lucifer.HigherOrder.Nominal.PredicateWorld
