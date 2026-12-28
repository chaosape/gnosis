import Language.ApiCode
import Language.ApiLogic
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Rules

/-! Forward adequacy for the logical API transition definitions.

This module constructs actual SL derivations. It does not import a resource
model or use semantic soundness, so the derivations remain independent of the
resource-sensitive interpretation. -/

namespace Gnosis.Language.ApiDerivability
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Gnosis.Libraries.Object
open Gnosis.Language
open Gnosis.Language.ApiLogic
open Gnosis.Language.ApiCode

local notation "Src.call" => Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
local notation "Src.template" => Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template

private theorem rename_leaf {G D : List (Ty Libraries.Object.signature.arity)}
    (rho : Renaming G D) :
    Logic.HigherOrder.rename rho (Libraries.Object.leaf (G := G)) =
      Libraries.Object.leaf (G := D) := by
  simp [Libraries.Object.leaf, Logic.HigherOrder.rename]
  rfl

private theorem rename_fork {G D : List (Ty Libraries.Object.signature.arity)}
    (rho : Renaming G D)
    (left right : Term Libraries.Object.signature G Libraries.Object.U) :
    Logic.HigherOrder.rename rho (Libraries.Object.fork left right) =
      Libraries.Object.fork (Logic.HigherOrder.rename rho left)
        (Logic.HigherOrder.rename rho right) := by
  simp [Libraries.Object.fork, Logic.HigherOrder.rename]
  rfl

private theorem rename_quote {G D : List (Ty Libraries.Object.signature.arity)}
    (rho : Renaming G D) (value : Data) :
    Logic.HigherOrder.rename rho
      (Libraries.Object.quote (G := G) value) =
      Libraries.Object.quote (G := D) value := by
  induction value with
  | leaf => exact rename_leaf rho
  | fork left right il ir =>
      rw [Libraries.Object.quote.eq_2, rename_fork, il, ir,
        Libraries.Object.quote.eq_2]

private theorem subst_leaf {G H : List (Ty Libraries.Object.signature.arity)}
    (sigma : Substitution Libraries.Object.signature G H) :
    Logic.HigherOrder.subst sigma (Libraries.Object.leaf (G := G)) = Libraries.Object.leaf (G := H) := by
  simp [Libraries.Object.leaf, Logic.HigherOrder.subst]
  rfl

private theorem subst_fork {G H : List (Ty Libraries.Object.signature.arity)}
    (sigma : Substitution Libraries.Object.signature G H)
    (left right : Term Libraries.Object.signature G Libraries.Object.U) :
    Logic.HigherOrder.subst sigma (Libraries.Object.fork left right) =
      Libraries.Object.fork (Logic.HigherOrder.subst sigma left)
        (Logic.HigherOrder.subst sigma right) := by
  simp [Libraries.Object.fork, Logic.HigherOrder.subst]
  rfl

private theorem subst_quote {G H : List (Ty Libraries.Object.signature.arity)}
    (sigma : Substitution Libraries.Object.signature G H) (value : Data) :
    Logic.HigherOrder.subst sigma
      (Libraries.Object.quote (G := G) value) = Libraries.Object.quote (G := H) value := by
  induction value with
  | leaf => exact subst_leaf sigma
  | fork left right left_ih right_ih =>
      rw [Libraries.Object.quote.eq_2, subst_fork, left_ih, right_ih, Libraries.Object.quote.eq_2]

private theorem subst_quote_api {G H : List (Ty ApiLogic.signature.arity)}
    (sigma : Substitution ApiLogic.signature G H) (value : Data) :
    Logic.HigherOrder.subst sigma
      (ApiLogic.quote (G := G) value) =
      ApiLogic.quote (G := H) value := by
  simpa only [ApiLogic.quote] using subst_quote (G := G) (H := H) sigma value

private theorem subst_variable
    {G H : List (Ty ApiLogic.signature.arity)}
    (sigma : Substitution ApiLogic.signature G H)
    (index : Var G ApiLogic.U) :
    Logic.HigherOrder.subst sigma (.var index) = sigma index := by
  rfl

private theorem rename_quote_api {G D : List (Ty ApiLogic.signature.arity)}
    (sigma : Renaming G D) (value : Data) :
    Logic.HigherOrder.rename sigma
      (ApiLogic.quote (G := G) value) =
      ApiLogic.quote (G := D) value := by
  simpa only [ApiLogic.quote] using rename_quote (G := G) (D := D) sigma value

private theorem closed_equal_substitute {G H : List (Ty ApiLogic.signature.arity)}
    (sigma : Substitution ApiLogic.signature G H)
    (t u : Term ApiLogic.signature G ApiLogic.U) :
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.closed
      (P := ApiLogic.relations) (N := [])
      (Logic.HigherOrder.Nominal.Inductive.Kernel.Formula.equal t u)).substitute sigma =
      Formula.fixed (P := ApiLogic.relations) (N := [])
        (Logic.HigherOrder.Nominal.Inductive.Positive.Formula.equal
          (subst sigma t) (subst sigma u)) := by
  simp [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.closed,
    Logic.HigherOrder.Nominal.Inductive.Mutual.Single.embed,
    Logic.HigherOrder.Nominal.Inductive.Positive.Strict.embed,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.embed,
    Formula.substitute, Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]

private theorem fixed_equal_substitute {G H : List (Ty ApiLogic.signature.arity)}
    (sigma : Substitution ApiLogic.signature G H)
    (t u : Term ApiLogic.signature G ApiLogic.U) :
    (Formula.fixed (P := ApiLogic.relations) (N := [])
      (Logic.HigherOrder.Nominal.Inductive.Positive.Formula.equal t u)).substitute sigma =
      Formula.fixed (P := ApiLogic.relations) (N := [])
        (Logic.HigherOrder.Nominal.Inductive.Positive.Formula.equal
          (subst sigma t) (subst sigma u)) := by
  simp [Formula.substitute, Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]

private theorem fixed_equal_instantiateTerm {G : List (Ty ApiLogic.signature.arity)}
    (t u : Term ApiLogic.signature (ApiLogic.U :: G) ApiLogic.U)
    (w : Term ApiLogic.signature G ApiLogic.U) :
    (Formula.fixed (P := ApiLogic.relations) (N := [])
      (Logic.HigherOrder.Nominal.Inductive.Positive.Formula.equal t u)).instantiateTerm w =
      Formula.fixed (P := ApiLogic.relations) (N := [])
        (Logic.HigherOrder.Nominal.Inductive.Positive.Formula.equal
          (subst (Substitution.single w) t) (subst (Substitution.single w) u)) := by
  simp [Formula.instantiateTerm, Formula.substitute,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]

set_option pp.explicit false in
theorem allocFailureDerivation (state : ApiState) :
    CutFree (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Src.call ApiLogic.equations allocStepSlot
        (unarySubstitution (Libraries.Object.quote (ApiCode.step state (.alloc none) state)))) := by
  apply Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.introduce
    (mode := .free) ApiLogic.equations equationsAccepted
  simp only [
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_2,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_3,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_6,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_9,
    allocEquation, allocStepBody,
    Formula.replace.eq_1, Formula.replace.eq_3, Formula.replace.eq_6, Formula.replace.eq_9,
    closed_equal_substitute, Formula.substitute.eq_3, Formula.substitute.eq_6,
    Formula.substitute.eq_9,
    ApiLogic.choice, ApiLogic.exists5, ApiLogic.exists6, ApiLogic.guardAnd, ApiLogic.equality, ApiLogic.stateTerm, ApiLogic.event,
    ApiLogic.pack3, ApiLogic.nil, ApiLogic.rawNode, ApiLogic.some]
  apply Derives.plusR1
  apply Derives.exR (ApiLogic.quote (ApiCode.heap state.heap))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  simp [Logic.HigherOrder.subst, Substitution.lift,
    Logic.HigherOrder.weaken, unarySubstitution,
    ApiLogic.v0, ApiLogic.v1, ApiLogic.v2, ApiLogic.v3, ApiLogic.v4, ApiLogic.v5,
    ApiLogic.pair, ApiLogic.fork, ApiLogic.leaf, ApiLogic.tagTerm]
  apply Derives.exR (ApiLogic.quote (ApiCode.list natCode state.used))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (natCode state.nextId))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (ApiCode.option ApiCode.int32 state.openRng))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (ApiCode.list ApiCode.byte state.stdout))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  simp only [Substitution.single,
    Logic.HigherOrder.subst.eq_1, Logic.HigherOrder.subst.eq_2,
    Logic.HigherOrder.subst.eq_3, Logic.HigherOrder.subst.eq_4,
    Logic.HigherOrder.rename.eq_1, subst_quote, subst_quote_api,
    rename_quote, rename_quote_api, subst_fork, subst_leaf, Substitution.lift,
    Logic.HigherOrder.weaken]
  change Derives (S := ApiLogic.signature) (N := []) (P := []) (G := [])
    Logic.Mode.free
    (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
    (Formula.fact (P := [])
      (Equational.Fact.equal
        (ApiLogic.quote (ApiCode.step state (.alloc none) state))
        (ApiLogic.quote (ApiCode.step state (.alloc none) state))))
  apply Derives.factR
  . apply Equational.Entails.convert
    exact Logic.HigherOrder.Convert.refl
      (ApiLogic.quote (ApiCode.step state (.alloc none) state))
  . exact Derives.oneR
set_option pp.explicit false in
theorem allocSuccessCanonicalDerivation (state : ApiState) :
    CutFree (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations allocStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step state (.alloc (some ({ id := state.nextId } : Ptr)))
            { state with
              heap := (state.nextId, .raw) :: state.heap
              used := state.nextId :: state.used
              nextId := state.nextId + 1 })))) := by
  apply Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.introduce
    (mode := .free) ApiLogic.equations equationsAccepted
  simp only [
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_2,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_3,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_6,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_9,
    allocEquation, allocStepBody,
    Formula.replace.eq_1, Formula.replace.eq_3, Formula.replace.eq_6, Formula.replace.eq_9,
    closed_equal_substitute, Formula.substitute.eq_3,
    Formula.substitute.eq_6, Formula.substitute.eq_9,
    ApiLogic.choice, ApiLogic.exists5, ApiLogic.exists6, ApiLogic.guardAnd,
    ApiLogic.equality, ApiLogic.stateTerm, ApiLogic.event, ApiLogic.pack3,
    ApiLogic.nil, ApiLogic.rawNode, ApiLogic.some]
  apply Derives.plusR2
  apply Derives.exR (ApiLogic.quote (ApiCode.heap state.heap))
  apply Derives.exR (ApiLogic.quote (ApiCode.list natCode state.used))
  apply Derives.exR (ApiLogic.quote (natCode state.nextId))
  apply Derives.exR (ApiLogic.quote (ApiCode.option ApiCode.int32 state.openRng))
  apply Derives.exR (ApiLogic.quote (ApiCode.list ApiCode.byte state.stdout))
  apply Derives.exR (ApiLogic.quote (natCode state.nextId))
  apply Derives.tensorR (Gamma := []) (Delta := [])
  . simp only [Formula.substitute.eq_1,
      Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2,
      Logic.HigherOrder.subst.eq_1, Logic.HigherOrder.rename.eq_1,
      subst_quote, subst_quote_api, rename_quote, rename_quote_api,
      subst_fork, subst_leaf, Substitution.single, Substitution.lift,
      Logic.HigherOrder.weaken, unarySubstitution,
      ApiLogic.v0, ApiLogic.v1, ApiLogic.v2, ApiLogic.v3, ApiLogic.v4,
      ApiLogic.v5, ApiLogic.v6, ApiLogic.pair, ApiLogic.fork, ApiLogic.leaf,
      ApiLogic.cons, ApiLogic.tagTerm]
    change Derives (S := ApiLogic.signature) (N := []) (P := []) (G := [])
      Logic.Mode.free
      (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Formula.fact (P := [])
        (Equational.Fact.equal
          (ApiLogic.quote (ApiCode.step state
            (.alloc (some ({ id := state.nextId } : Ptr)))
            { state with
              heap := (state.nextId, .raw) :: state.heap
              used := state.nextId :: state.used
              nextId := state.nextId + 1 }))
          (ApiLogic.quote (ApiCode.step state
            (.alloc (some ({ id := state.nextId } : Ptr)))
            { state with
              heap := (state.nextId, .raw) :: state.heap
              used := state.nextId :: state.used
              nextId := state.nextId + 1 }))))
    apply Derives.factR
    . apply Equational.Entails.convert
      exact Logic.HigherOrder.Convert.refl
        (ApiLogic.quote (ApiCode.step state
          (.alloc (some ({ id := state.nextId } : Ptr)))
          { state with
            heap := (state.nextId, .raw) :: state.heap
            used := state.nextId :: state.used
            nextId := state.nextId + 1 }))
    . exact Derives.oneR

  . simp only [Formula.substitute.eq_1,
      Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2,
      Logic.HigherOrder.subst.eq_1, Logic.HigherOrder.rename.eq_1,
      subst_quote_api, rename_quote_api, Substitution.single,
      Substitution.lift, Logic.HigherOrder.weaken, ApiLogic.v0, ApiLogic.v3]
    change Derives (S := ApiLogic.signature) (N := []) (P := []) (G := [])
      Logic.Mode.free
      (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Formula.fact (P := [])
        (Equational.Fact.equal
          (ApiLogic.quote (natCode state.nextId))
          (ApiLogic.quote (natCode state.nextId))))
    apply Derives.factR
    . apply Equational.Entails.convert
      exact Logic.HigherOrder.Convert.refl
        (ApiLogic.quote (natCode state.nextId))
    . exact Derives.oneR

/-- The general forward direction of allocation adequacy.  The SL equation
    constrains the issued identity to the next identity; the remaining
    operational allocator conditions are separate concrete invariants. -/
theorem allocSuccessDerivation (state : ApiState) (pointer : Ptr)
    (monotonic : pointer.id = state.nextId) :
    CutFree (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations allocStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step state (.alloc (some pointer))
            { state with
              heap := (pointer.id, .raw) :: state.heap
              used := pointer.id :: state.used
              nextId := pointer.id + 1 })))) := by
  cases pointer with
  | mk id =>
      change id = state.nextId at monotonic
      subst id
      simpa only [ApiLogic.quote] using allocSuccessCanonicalDerivation state

theorem allocSuccessTransitionDerivation {state next} {pointer : Ptr}
    (transition : ApiStep state (.alloc (some pointer)) next) :
    CutFree (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations allocStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step state (.alloc (some pointer)) next)))) := by
  cases transition with
  | allocSuccess pointer monotonic fresh nonnull =>
      rw [<- monotonic]
      exact allocSuccessDerivation _ pointer monotonic

private def drawState (heap : List (Prod Nat Node)) (used : List Nat)
    (next : Nat) (out : List UInt8) (handle : Int32) : ApiState :=
  { heap := heap, used := used, nextId := next,
    openRng := some handle, stdout := out }

set_option pp.explicit false in
private theorem drawStepDerivationCanonical
    (heap : List (Prod Nat Node)) (used : List Nat) (next : Nat)
    (out : List UInt8) (handle : Int32) (result : DrawResult) :
    CutFree (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Src.call ApiLogic.equations ApiLogic.drawStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step (drawState heap used next out handle)
            (.draw handle result) (drawState heap used next out handle))))) := by
  let state : ApiState := drawState heap used next out handle
  apply Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.introduce
    (mode := .free) ApiLogic.equations equationsAccepted
  simp only [
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_2,
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.template.eq_9,
    drawEquation, drawStepBody,
    Formula.replace.eq_1, Formula.replace.eq_9, closed_equal_substitute,
    Formula.substitute.eq_9,
    ApiLogic.exists6, ApiLogic.equality, ApiLogic.stateTerm, ApiLogic.event,
    ApiLogic.pack3, ApiLogic.some]
  apply Derives.exR (ApiLogic.quote (ApiCode.heap state.heap))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (ApiCode.list natCode state.used))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (natCode state.nextId))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (ApiCode.list ApiCode.byte state.stdout))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (ApiCode.int32 handle))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Formula.substitute.eq_9,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  apply Derives.exR (ApiLogic.quote (ApiCode.drawResult result))
  simp only [Formula.instantiateTerm, Formula.substitute.eq_1,
    Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula.eq_2]
  dsimp only [Logic.HigherOrder.Quantified.substitute,
    Logic.HigherOrder.Quantified.liftSubstitution]
  repeat rw [Logic.HigherOrder.substComposition]
  simp only [subst_variable, subst_fork, subst_leaf, subst_quote, subst_quote_api,
    ApiLogic.v0, ApiLogic.v1, ApiLogic.v2, ApiLogic.v3, ApiLogic.v4,
    ApiLogic.v5, ApiLogic.v6, ApiLogic.pair, ApiLogic.fork, ApiLogic.leaf,
    ApiLogic.tagTerm, Substitution.single, Substitution.lift,
    Logic.HigherOrder.weaken, Logic.HigherOrder.rename.eq_1,
    rename_quote, rename_quote_api, unarySubstitution]
  change Derives (S := ApiLogic.signature) (N := []) (P := []) (G := [])
    Logic.Mode.free
    (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
    (Formula.fact (P := [])
      (Equational.Fact.equal
        (ApiLogic.quote (ApiCode.step state (.draw handle result) state))
        (ApiLogic.quote (ApiCode.step state (.draw handle result) state))))
  apply Derives.factR
  . apply Equational.Entails.convert
    exact Logic.HigherOrder.Convert.refl
      (ApiLogic.quote (ApiCode.step state (.draw handle result) state))
  . exact Derives.oneR

theorem drawStepDerivation (state : ApiState) (handle : Int32)
    (result : DrawResult) (opened : state.openRng = some handle) :
    CutFree (PredicateWorld.History.empty (S := ApiLogic.signature) (N := [])) []
      (Src.call ApiLogic.equations ApiLogic.drawStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step state (.draw handle result) state)))) := by
  cases state with
  | mk heap used next rng out =>
      cases rng with
      | none => cases opened
      | some rng =>
          cases opened
          exact drawStepDerivationCanonical heap used next out handle result
