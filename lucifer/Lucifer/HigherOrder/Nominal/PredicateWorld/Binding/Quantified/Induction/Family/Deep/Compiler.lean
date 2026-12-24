import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Expanded
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Transport
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Positive.StrictSemantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Semantics

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Compiler
open Inductive.Kernel.Predicate (Slot Valuation)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

def formula (a : Inductive.Mutual.Formula S N G) : Formula S N P G := embed (Inductive.Positive.Strict.embed a)

theorem proof {mode : Mode} {w : Equational.World S N G} {g c}
    (p : Inductive.Mutual.Derives mode w g c) :
    AssumedFacts.CutFree (world w) (g.map formula) (formula c) := by
  change AssumedFacts.CutFree (world w) (g.map (fun a => embed (Inductive.Positive.Strict.embed a))) (embed (Inductive.Positive.Strict.embed c))
  simpa only [context, Inductive.Positive.Strict.embedContext, List.map_map, Function.comp_def] using
    derivation (Inductive.Positive.Strict.embedDerivation p)

theorem meaning (M : Scoped.SupportedModel S N) (a : Inductive.Mutual.Formula S N G)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    (formula a).interp M rho env = Inductive.Mutual.interp M a env :=
  (embedMeaning M _ rho env).trans (Inductive.Positive.Strict.embedInterp M a env)

abbrev Output (S : Signature) (N : List (Ty S.arity)) (R P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot R K -> Formula S N P K

def result (f : Inductive.Kernel.Predicate.Family.System S N R) (h : Inductive.Mutual.Lowering.Deep.check f = true) : Output S N R P :=
  fun i => formula (Inductive.Mutual.Lowering.Deep.result f h i)

theorem resultExpanded (f : Inductive.Kernel.Predicate.Family.System S N R) (h : Inductive.Mutual.Lowering.Deep.check f = true)
    (i : Slot R K) : Expanded (result (P := P) f h i) := embedExpanded _

/-- Retain the established compiler's exact accepted domain while emitting
    deep quantified formulas. Arbitrary signed source discovery is separate. -/
def compile (f : Inductive.Kernel.Predicate.Family.System S N R) : Option (Output S N R P) :=
  if h : Inductive.Mutual.Lowering.Deep.check f = true then some (result f h) else none

theorem compileSome (f : Inductive.Kernel.Predicate.Family.System S N R) (a : Output S N R P) :
    compile f = some (@a) <-> exists h : Inductive.Mutual.Lowering.Deep.check f = true, @Eq (Output S N R P) (result f h) a := by
  unfold compile
  split
  . rename_i h
    simp only [Option.some.injEq]
    exact .intro (fun eq => .intro h eq) (fun (.intro _ eq) => eq)
  . rename_i h
    constructor
    . intro eq; cases eq
    . intro (.intro yes _); exact False.elim (h yes)

theorem compileExpanded (f : Inductive.Kernel.Predicate.Family.System S N R) (a : Output S N R P)
    (compiled : compile f = some (@a)) (i : Slot R K) : Expanded (a i) := by
  let .intro h eq := (compileSome f a).mp compiled
  have point := congrArg (fun v : Output S N R P => v i) eq
  rw [<- point]
  exact resultExpanded f h i

theorem compileSuccess (f : Inductive.Kernel.Predicate.Family.System S N R) :
    (compile (P := P) f).isSome = Inductive.Mutual.Lowering.Deep.check f := by
  unfold compile
  split
  . rename_i h; simp only [Option.isSome_some, h]
  . rename_i h; simp only [Option.isSome_none, Bool.eq_false_iff.mpr h]

theorem resultMeaning (M : Scoped.SupportedModel S N) (f : Inductive.Kernel.Predicate.Family.System S N R)
    (h : Inductive.Mutual.Lowering.Deep.check f = true) (rho : Valuation M P) (i : Slot R K) (env : Environment M.toModel K) :
    (result f h i).interp M rho env = ((f.meaning M i).toFun env).predicate.toFun := by
  rw [result, meaning]
  have eq := congrArg (fun v : Valuation M R => ((v i).toFun env).predicate.toFun) (Inductive.Mutual.Lowering.Deep.resultMeaning M f h)
  simpa only [Inductive.Mutual.Nested.assignmentMeaning, Inductive.Mutual.agreement] using eq

theorem compileMeaning (M : Scoped.SupportedModel S N) (f : Inductive.Kernel.Predicate.Family.System S N R)
    (a : Output S N R P) (compiled : compile f = some (@a))
    (rho : Valuation M P) (i : Slot R K) (env : Environment M.toModel K) :
    (a i).interp M rho env = ((f.meaning M i).toFun env).predicate.toFun := by
  let .intro h eq := (compileSome f a).mp compiled
  have point := congrArg (fun v : Output S N R P => v i) eq
  rw [<- point]
  exact resultMeaning M f h rho i env

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Compiler
