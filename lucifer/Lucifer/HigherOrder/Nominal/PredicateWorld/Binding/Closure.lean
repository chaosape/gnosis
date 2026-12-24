import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Arguments
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Semantics

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Valuation)
variable {S : Signature} {N : List (Ty S.arity)}


def joinEnvironment (M : Scoped.SupportedModel S N) : (K G : List (Ty S.arity)) ->
    Environment M.toModel K -> Environment M.toModel G -> Environment M.toModel (K ++ G)
  | [], _, _, env => env
  | _ :: K, G, args, env => (args.1,joinEnvironment M K G args.2 env)

theorem joinEquivariant (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity))
    (args : Environment M.toModel K) (env : Environment M.toModel G) (p : Permutation) :
    joinEnvironment M K G ((M.toModel.envSpace K).action.act p args) ((M.toModel.envSpace G).action.act p env) =
      (M.toModel.envSpace (K ++ G)).action.act p (joinEnvironment M K G args env) := by
  induction K with
  | nil => rfl
  | cons s K ih => exact Prod.ext rfl (ih args.2)

theorem appendEnvironment (M : Scoped.SupportedModel S N) {K G H}
    (args : Substitution S K H) (capture : Substitution S G H) (env : Environment M.toModel H) :
    substituteEnvironment M.toModel (appendSubstitution args capture) env =
      joinEnvironment M K G (substituteEnvironment M.toModel args env) (substituteEnvironment M.toModel capture env) := by
  induction K with
  | nil => rfl
  | cons s K ih => exact Prod.ext rfl (ih (fun i => args (.there i)))

def closureInput (M : Scoped.SupportedModel S N) {P} (K G : List (Ty S.arity)) :
    Map ((environmentSpace M P G).product (M.toModel.envSpace K)) (environmentSpace M P (K ++ G)) where
  toFun := fun x => (x.1.1,joinEnvironment M K G x.2 x.1.2)
  finite := .intro [] (functionSupport.mpr (fun p _ x => Prod.ext rfl (joinEquivariant M K G x.2 x.1.2 p)))

theorem closureInputSupported (M : Scoped.SupportedModel S N) {P E} (K G : List (Ty S.arity)) :
    SupportedBy E (closureInput (P := P) M K G) :=
  SupportedBy.ofEquiv (fun p _ x => Prod.ext rfl (joinEquivariant M K G x.2 x.1.2 p))

def Formula.abstract (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N P (K ++ G)) :
    Map (environmentSpace M P G) (predicateSpace M K) := Map.curry ((a.meaning M).compose (closureInput M K G))

theorem Formula.abstractSupported (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {P K G}
    (a : Formula S N P (K ++ G)) : SupportedBy M.parameters (a.abstract M) :=
  ((a.supported M symbols).compose (closureInputSupported M K G)).curry

theorem Formula.abstractMeaning (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N P (K ++ G))
    (rho : Valuation M P) (env : Environment M.toModel G) (args : Environment M.toModel K) :
    (((a.abstract M).toFun (rho,env)).toFun args).predicate.toFun = a.interp M rho (joinEnvironment M K G args env) :=
  a.agreement M rho _


theorem Formula.openArgumentsMeaning (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N P (K ++ G))
    (args : Substitution S K G) (rho : Valuation M P) (env : Environment M.toModel G) :
    (a.openArguments args).interp M rho env =
      (((a.abstract M).toFun (rho,env)).toFun (substituteEnvironment M.toModel args env)).predicate.toFun := by
  rw [openArguments, Formula.interpSubstitution, appendEnvironment, Formula.abstractMeaning]
  rw [substitutionIdentity]

theorem Formula.abstractFresh (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {P K G}
    (a : Formula S N P (K ++ G)) (rho : Valuation M P) (env : Environment M.toModel G) (n : Lucifer.Nominal.Name)
    (outside : Lucifer.Nominal.Outside n M.parameters) (fresh : Fresh (environmentSpace M P G) n (rho,env)) :
    Fresh (predicateSpace M K) n ((a.abstract M).toFun (rho,env)) :=
  supportedMapFresh _ (a.abstractSupported M symbols) outside fresh

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
