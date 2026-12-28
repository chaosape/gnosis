import Language.ApiModel
import Language.ApiCode
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Semantics
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.FamilySemantics
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Rules
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Semantics

/-! Semantic characterization and inverse adequacy for allocation.

The allocation equation has two checked directions in the one-element object
model. `Language.ApiDerivability` constructs SL derivations from operational
steps. Below, soundness and a weak least-point invariant recover an allocation
transition from a cut-free SL derivation. Freshness and non-nullness use the
separate concrete allocator invariant. The model establishes exact transition
meaning only; it cannot establish linear ownership or a resource-sensitive
interpretation. -/

namespace Gnosis.Language.ApiAdequacy

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.Nominal.Sets
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Gnosis.Libraries.Object
open Gnosis.Language.ApiLogic
open Gnosis.Language.ApiModel
open Gnosis.Language.ApiCode

private def noPredicateValuation :
    Inductive.Kernel.Predicate.Valuation objectBooleanModel relations :=
  fun {K} _ => Map.constant (objectBooleanModel.toModel.envSpace K) truthAssertion

private def noParameterValuation :
    Inductive.Kernel.Predicate.Valuation objectBooleanModel [] :=
  fun index => nomatch index

private def dataState (heap used next rng out : Data) : Data :=
  .fork heap (.fork used (.fork next (.fork rng out)))

private def dataEvent (tag : Nat) (payload : Data) : Data :=
  .fork (tagCode tag) payload

private def dataSome (value : Data) : Data := .fork .leaf value


/-- The equation on raw tree data, before assuming that the input is a code. -/
def AllocShape (data : Data) : Prop :=
  Or
    (Exists fun heap => Exists fun used => Exists fun next =>
      Exists fun rng => Exists fun out =>
        data = .fork
          (dataState heap used next rng out)
          (.fork (dataEvent 1 .leaf)
            (dataState heap used next rng out)))
    (Exists fun heap => Exists fun used => Exists fun next =>
      Exists fun rng => Exists fun out =>
        data = .fork
          (dataState heap used next rng out)
          (.fork (dataEvent 1 (dataSome next))
            (dataState (.fork (.fork next .leaf) heap) (.fork next used)
              (.fork .leaf next) rng out)))

private def observedAssertion (property : Data -> Prop) (data : Data) :
    objectBooleanModel.action.Assertion where
  predicate := {
    toFun := fun _ => property data
    finite := .intro [] (fun _ _ => rfl) }
  stable := by
    intro _ _ _ _ _ value
    exact value

private def allocationAssertion (data : Data) :
    objectBooleanModel.action.Assertion :=
  observedAssertion AllocShape data

private def truthMapFor (K : List (Ty ApiLogic.signature.arity)) :
    Map (objectBooleanModel.toModel.envSpace K)
      objectBooleanModel.action.assertions :=
  Map.constant _ truthAssertion

private abbrev truthMap : Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
    objectBooleanModel.action.assertions :=
  truthMapFor [ApiLogic.U]

private def observedMap (property : Data -> Prop) :
    Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
    objectBooleanModel.action.assertions where
  toFun := fun args => observedAssertion property args.1
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => by
    apply ResourceAction.Assertion.ext objectBooleanModel.action
    funext r
    exact propext Iff.rfl))

private def allocationMap : Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
    objectBooleanModel.action.assertions :=
  observedMap AllocShape

private def slotCode : (n : Nat) -> {K : List (Ty ApiLogic.signature.arity)} ->
    Inductive.Kernel.Predicate.Slot (List.replicate n [ApiLogic.U]) K -> Nat
  | 0, _, index => nomatch index
  | n + 1, _, .here => n
  | n + 1, _, .there index => slotCode n index

private theorem slotCode_lt : forall (n : Nat)
    {K : List (Ty ApiLogic.signature.arity)}
    (index : Inductive.Kernel.Predicate.Slot (List.replicate n [ApiLogic.U]) K),
    slotCode n index < n := by
  intro n
  cases n with
  | zero =>
      intro K index
      nomatch index
  | succ n =>
      intro K index
      cases index with
      | here => exact Nat.lt_succ_self n
      | there rest => exact Nat.lt_trans (slotCode_lt n rest) (Nat.lt_succ_self n)

private theorem slot_type_eq_replicate : (n : Nat) ->
    {K : List (Ty ApiLogic.signature.arity)} ->
    Inductive.Kernel.Predicate.Slot (List.replicate n [ApiLogic.U]) K ->
    K = [ApiLogic.U]
  | 0, _, index => nomatch index
  | _ + 1, _, .here => rfl
  | n + 1, _, .there index => slot_type_eq_replicate n index

private theorem slot_type_eq {K : List (Ty ApiLogic.signature.arity)}
    (index : Inductive.Kernel.Predicate.Slot relations K) :
    K = [ApiLogic.U] :=
  slot_type_eq_replicate 18 index

private theorem slotCode_injective : forall (n : Nat)
    (left right : Inductive.Kernel.Predicate.Slot
      (List.replicate n [ApiLogic.U]) [ApiLogic.U]),
    slotCode n left = slotCode n right -> left = right := by
  intro n
  induction n with
  | zero =>
      intro left
      nomatch left
  | succ n ih =>
      intro left right code
      cases left with
      | here =>
          cases right with
          | here => rfl
          | there rest =>
              have bound := slotCode_lt n rest
              simp only [slotCode] at code
              omega
      | there leftRest =>
          cases right with
          | here =>
              have bound := slotCode_lt n leftRest
              simp only [slotCode] at code
              omega
          | there rightRest =>
              simp only [slotCode] at code
              rw [ih leftRest rightRest code]

/-- A deliberately abstract invariant: only the allocation slot is observed.
    All other simultaneous components are assigned truth. This is sufficient
    for a least-point argument whose target is the allocation component. -/
private def singleSlotValues (targetCode : Nat)
    (observed : Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
      objectBooleanModel.action.assertions) :
    (n : Nat) -> {K : List (Ty ApiLogic.signature.arity)} ->
    Inductive.Kernel.Predicate.Slot (List.replicate n [ApiLogic.U]) K ->
    Map (objectBooleanModel.toModel.envSpace K)
      objectBooleanModel.action.assertions
  | 0, _, index => nomatch index
  | n + 1, _, .here => if n = targetCode then observed else truthMap
  | n + 1, _, .there index => singleSlotValues targetCode observed n index

private theorem singleSlotValues_eq_truth_of_not_code (targetCode : Nat)
    (observed : Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
      objectBooleanModel.action.assertions) : forall (n : Nat)
    {K : List (Ty ApiLogic.signature.arity)}
    (index : Inductive.Kernel.Predicate.Slot (List.replicate n [ApiLogic.U]) K),
    Not (slotCode n index = targetCode) ->
      singleSlotValues targetCode observed n index = truthMapFor K := by
  intro n
  cases n with
  | zero =>
      intro K index
      nomatch index
  | succ n =>
      intro K index code
      cases index with
      | here =>
          have different : Not (n = targetCode) := by
            intro same
            apply code
            simp only [slotCode, same]
          simp only [singleSlotValues]
          split
          . rename_i same
            exact False.elim (different same)
          . rfl
      | there rest =>
          exact singleSlotValues_eq_truth_of_not_code targetCode observed n rest code

private def singleSlotInvariant (targetCode : Nat)
    (observed : Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
      objectBooleanModel.action.assertions) :
    Inductive.Kernel.Predicate.Valuation objectBooleanModel relations :=
  fun index => singleSlotValues targetCode observed 18 index

private def allocationInvariant :
    Inductive.Kernel.Predicate.Valuation objectBooleanModel relations :=
  singleSlotInvariant 11 allocationMap

private theorem template_semantics (rho : Inductive.Kernel.Predicate.Valuation
      objectBooleanModel relations) (data : Data) :
    (template allocStepBody).interp objectBooleanModel
        rho (unaryEnvironment data)
        objectBooleanModel.resources.pcm.unit <->
      AllocShape data := by
  rw [templateMeaning]
  unfold Inductive.Kernel.Predicate.Template.interp
  simp only [allocStepBody, ApiLogic.choice, ApiLogic.exists5, ApiLogic.exists6,
    ApiLogic.guardAnd, ApiLogic.equality,
    ApiLogic.stateTerm, ApiLogic.event, ApiLogic.pack3, ApiLogic.pair,
    ApiLogic.some, ApiLogic.nil, ApiLogic.cons, ApiLogic.rawNode,
    ApiLogic.fork, ApiLogic.leaf, ApiLogic.tagTerm, ApiLogic.quote,
    ApiLogic.v0, ApiLogic.v1, ApiLogic.v2, ApiLogic.v3, ApiLogic.v4, ApiLogic.v5,
    ApiLogic.v6,
    Inductive.Kernel.Predicate.Template.interp,
    Inductive.Kernel.interp,
    eval_var_eq, eval_fork_eq, eval_leaf_eq, quote_eval,
    lookup_here_eq, lookup_there_eq, unaryEnvironment,
    object_resources_pcm, object_resources_discard,
    truthPCM_unit, truthPCM_star, truthPCM_emp,
    AllocShape, dataState, dataEvent, dataSome]
  constructor
  . intro h
    cases h with
    | inl left =>
        exact Exists.elim left fun heap rest1 =>
          Exists.elim rest1 fun used rest2 =>
            Exists.elim rest2 fun next rest3 =>
              Exists.elim rest3 fun rng rest4 =>
                Exists.elim rest4 fun out body =>
                  Or.inl <| Exists.intro heap <| Exists.intro used <|
                    Exists.intro next <| Exists.intro rng <|
                      Exists.intro out body.2
    | inr right =>
        exact Exists.elim right fun heap rest1 =>
          Exists.elim rest1 fun used rest2 =>
            Exists.elim rest2 fun next rest3 =>
              Exists.elim rest3 fun rng rest4 =>
                Exists.elim rest4 fun out rest5 =>
                  Exists.elim rest5 fun allocated body => by
                    have equal := body.1.2
                    have same := body.2.2
                    rw [same] at equal
                    exact Or.inr <| Exists.intro heap <| Exists.intro used <|
                      Exists.intro next <| Exists.intro rng <|
                        Exists.intro out equal
  . intro h
    cases h with
    | inl left =>
        exact Exists.elim left fun heap rest1 =>
          Exists.elim rest1 fun used rest2 =>
            Exists.elim rest2 fun next rest3 =>
              Exists.elim rest3 fun rng rest4 =>
                Exists.elim rest4 fun out equal =>
                  Or.inl <| Exists.intro heap <| Exists.intro used <|
                    Exists.intro next <| Exists.intro rng <|
                      Exists.intro out (And.intro True.intro equal)
    | inr right =>
        exact Exists.elim right fun heap rest1 =>
          Exists.elim rest1 fun used rest2 =>
            Exists.elim rest2 fun next rest3 =>
              Exists.elim rest3 fun rng rest4 =>
                Exists.elim rest4 fun out equal =>
                  Or.inr <| Exists.intro heap <| Exists.intro used <|
                    Exists.intro next <| Exists.intro rng <|
                      Exists.intro out <| Exists.intro next <|
                        And.intro (And.intro True.intro equal)
                          (And.intro True.intro rfl)

private theorem singleSlotInvariant_prefixed (targetCode : Nat)
    (observed : Map (objectBooleanModel.toModel.envSpace [ApiLogic.U])
      objectBooleanModel.action.assertions)
    (targetCase : forall {K : List (Ty ApiLogic.signature.arity)}
      (index : Inductive.Kernel.Predicate.Slot relations K),
      slotCode 18 index = targetCode ->
      forall (args : Environment objectBooleanModel.toModel K) r,
        (equations index).interp objectBooleanModel
          (singleSlotInvariant targetCode observed) args r ->
        ((singleSlotInvariant targetCode observed index).toFun args).predicate.toFun r) :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Prefixed
      objectBooleanModel noParameterValuation objectEnvironment
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.bodies
        equations)
      (singleSlotInvariant targetCode observed) := by
  intro K index args r input
  change ((singleSlotValues targetCode observed 18 index).toFun args).predicate.toFun r
  rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.bodiesMeaning
    objectBooleanModel equations noParameterValuation objectEnvironment
    (singleSlotInvariant targetCode observed) index args] at input
  by_cases isTarget : slotCode 18 index = targetCode
  . exact targetCase index isTarget args r input
  . have plain := singleSlotValues_eq_truth_of_not_code targetCode observed 18 index isTarget
    rw [plain]
    change True
    trivial

private theorem allocationInvariant_prefixed :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Prefixed
      objectBooleanModel noParameterValuation objectEnvironment
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.bodies
        equations)
      allocationInvariant := by
  unfold allocationInvariant
  apply singleSlotInvariant_prefixed 11 allocationMap
  intro K index isAlloc args r input
  have typeEq := slot_type_eq index
  subst K
  have targetCode : slotCode 18 allocStepSlot = 11 := rfl
  have sameSlot := slotCode_injective 18 index allocStepSlot
    (isAlloc.trans targetCode.symm)
  subst index
  change AllocShape args.1
  change (template allocStepBody).interp objectBooleanModel
    allocationInvariant args r at input
  cases args with
  | mk data tail =>
    cases tail
    cases r
    exact (template_semantics allocationInvariant data).mp input

private theorem quoted_environment (value : Data) :
    substituteEnvironment objectModel
      (unarySubstitution (Libraries.Object.quote (G := []) value))
      objectEnvironment = unaryEnvironment value := by
  apply environmentExt objectModel
  intro A index
  cases index with
  | here =>
      simp only [substituteEnvironment, lookupPack, unarySubstitution,
        quote_eval, unaryEnvironment]
      rfl
  | there impossible => nomatch impossible

private theorem allocShape_of_derivation {state next : ApiState} {event : Event}
    (derivation : CutFree (PredicateWorld.History.empty
      (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        equations allocStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step state event next))))) :
    AllocShape (ApiCode.step state event next) := by
  have valid := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.soundness
    derivation
  have semantic := valid objectBooleanModel noParameterValuation objectEnvironment
    (by trivial)
  have member := semantic PUnit.unit (by
    simp only [PredicateWorld.Binding.Quantified.interpContext,
      object_resources_discard, truthPCM_emp])
  have callAt := congrFun
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.callMeaning
      objectBooleanModel equations equationsAccepted noParameterValuation
      objectEnvironment allocStepSlot
      (unarySubstitution (Libraries.Object.quote (G := [])
        (ApiCode.step state event next)))) PUnit.unit
  have systemMember := callAt.mp member
  rw [quoted_environment] at systemMember
  have invariantMember :
      ((allocationInvariant allocStepSlot).toFun
        (unaryEnvironment (ApiCode.step state event next))).predicate.toFun
          PUnit.unit := by
    apply Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.semanticLeastBelowPrefixed
      (M := objectBooleanModel) (P := []) (G := []) (K := [ApiLogic.U])
      (R := relations) (rho := noParameterValuation) (env := objectEnvironment)
      (b := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.bodies
        equations) (values := allocationInvariant)
      (closed := allocationInvariant_prefixed) (i := allocStepSlot)
      (args := unaryEnvironment (ApiCode.step state event next))
    generalize mapDef :
      Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.semanticLeast
        objectBooleanModel noParameterValuation objectEnvironment
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.bodies
          equations) allocStepSlot = map
    have mapEq : map =
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.system
          equations equationsAccepted).meaning objectBooleanModel allocStepSlot := by
      rw [<- mapDef]
      exact congrArg (fun values => values (K := [ApiLogic.U]) allocStepSlot)
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.resultMeaning
          objectBooleanModel equations equationsAccepted noParameterValuation
          objectEnvironment)
    rw [mapEq]
    exact systemMember
  change AllocShape (ApiCode.step state event next) at invariantMember
  exact invariantMember

private theorem failureEvent_of_code {event : Event}
    (equal : ApiCode.event event = (tagCode 1).fork Data.leaf) :
    event = .alloc none := by
  cases event with
  | alloc result =>
      cases result with
      | none => rfl
      | some pointer =>
          simp [ApiCode.event, tagCode, ApiCode.option, Data.fork.injEq] at equal
  | rngOpen status handle =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | draw handle result =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | storeValue cell value =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | storeNext cell pointer =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | loadValue cell value =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | loadNext cell pointer =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | release cell =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | rngClose handle status =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | stdoutWrite bytes returned =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal

private theorem successEvent_of_code {event : Event} {payload : Data}
    (equal : ApiCode.event event = (tagCode 1).fork (Data.leaf.fork payload)) :
    Exists fun pointer : Ptr =>
      event = .alloc (some pointer) /\ ApiCode.ptr pointer = payload := by
  cases event with
  | alloc result =>
      cases result with
      | none =>
          simp [ApiCode.event, tagCode, ApiCode.option, Data.fork.injEq] at equal
      | some pointer =>
          simp only [ApiCode.event, tagCode, ApiCode.option, Data.fork.injEq, true_and] at equal
          exact Exists.intro pointer (And.intro rfl equal)
  | rngOpen status handle =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | draw handle result =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | storeValue cell value =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | storeNext cell pointer =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | loadValue cell value =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | loadNext cell pointer =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | release cell =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | rngClose handle status =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal
  | stdoutWrite bytes returned =>
      simp [ApiCode.event, tagCode, Data.fork.injEq] at equal

private theorem allocationStep_of_failureState {state next : ApiState}
    {event : Event}
    (heap used nxt rng out : Data)
    (equal : ApiCode.step state event next = Data.fork
      (dataState heap used nxt rng out)
      (Data.fork (dataEvent 1 Data.leaf)
        (dataState heap used nxt rng out))) :
    ApiStep state event next := by
  simp only [ApiCode.step, ApiCode.pair, dataState, dataEvent,
    Data.fork.injEq] at equal
  have nextState := ApiCode.state_injective (equal.1.trans equal.2.2.symm)
  have eventEqual := failureEvent_of_code equal.2.1
  subst next
  subst event
  exact .allocFailure state

private theorem allocationStep_of_successState {state next : ApiState}
    {event : Event} (sound : state.allocatorSound)
    (heap used nxt rng out : Data)
    (equal : ApiCode.step state event next = Data.fork
      (dataState heap used nxt rng out)
      (Data.fork (dataEvent 1 (dataSome nxt))
        (dataState (Data.fork (Data.fork nxt Data.leaf) heap)
          (Data.fork nxt used) (Data.fork Data.leaf nxt) rng out))) :
    ApiStep state event next := by
  simp only [ApiCode.step, ApiCode.pair, dataState, dataEvent, dataSome,
    Data.fork.injEq] at equal
  cases successEvent_of_code equal.2.1 with
  | intro pointer rest =>
    cases rest with
    | intro eventEqual pointerCode =>
      subst event
      have stateFields := equal.1
      simp only [ApiCode.state, ApiCode.pair, Data.fork.injEq] at stateFields
      have pointerId : pointer.id = state.nextId :=
        ApiCode.natCode_injective
          (pointerCode.trans stateFields.2.2.1.symm)
      have nextIdentity := ApiState.next_identity_fresh state sound
      have fresh : state.used.contains pointer.id = false := by
        rw [pointerId]
        by_cases found : state.used.contains state.nextId = true
        . have member := List.contains_iff_mem.mp found
          exact False.elim (nextIdentity.2 member)
        . simpa using found
      have nonnull : pointer.isNull = false := by
        rw [Ptr.isNull, pointerId]
        exact beq_false_of_ne (Nat.ne_of_gt sound.1)
      have nextFields := equal.2.2
      simp only [ApiCode.state, ApiCode.pair, Data.fork.injEq] at nextFields
      have heapCode := nextFields.1
      rw [<- stateFields.1, <- stateFields.2.2.1] at heapCode
      have heapEqual : next.heap =
          (state.nextId, Node.raw) :: state.heap := by
        apply ApiCode.heap_injective
        simpa only [ApiCode.heap, ApiCode.list, ApiCode.node] using heapCode
      have usedCode := nextFields.2.1
      rw [<- stateFields.2.1, <- stateFields.2.2.1] at usedCode
      have usedEqual : next.used = state.nextId :: state.used := by
        apply ApiCode.list_injective ApiCode.natCode_injective
        simpa only [ApiCode.list] using usedCode
      have nextCode := nextFields.2.2.1
      rw [<- stateFields.2.2.1] at nextCode
      have successorCode :
          Data.leaf.fork (Libraries.Object.natCode state.nextId) =
            Libraries.Object.natCode (state.nextId + 1) := rfl
      rw [successorCode] at nextCode
      have nextEqualId : next.nextId = state.nextId + 1 :=
        ApiCode.natCode_injective nextCode
      have rngEqual : next.openRng = state.openRng :=
        ApiCode.option_injective ApiCode.int32_injective
          (nextFields.2.2.2.1.trans stateFields.2.2.2.1.symm)
      have outEqual : next.stdout = state.stdout :=
        ApiCode.list_injective ApiCode.byte_injective
          (nextFields.2.2.2.2.trans stateFields.2.2.2.2.symm)
      have nextEqual : next = { state with
          heap := (state.nextId, Node.raw) :: state.heap
          used := state.nextId :: state.used
          nextId := state.nextId + 1 } := by
        cases next
        simp only [ApiState.mk.injEq]
        exact And.intro heapEqual (And.intro usedEqual
          (And.intro nextEqualId (And.intro rngEqual outEqual)))
      rw [nextEqual]
      simpa only [pointerId] using
        (ApiStep.allocSuccess state pointer pointerId fresh nonnull)

private theorem allocationStep_of_shape {state next : ApiState} {event : Event}
    (sound : state.allocatorSound)
    (shape : AllocShape (ApiCode.step state event next)) :
    ApiStep state event next := by
  cases shape with
  | inl left =>
      exact Exists.elim left (fun heap rest1 =>
        Exists.elim rest1 (fun used rest2 =>
          Exists.elim rest2 (fun nxt rest3 =>
            Exists.elim rest3 (fun rng rest4 =>
              Exists.elim rest4 (fun out equal =>
                allocationStep_of_failureState heap used nxt rng out equal)))))
  | inr right =>
      exact Exists.elim right (fun heap rest1 =>
        Exists.elim rest1 (fun used rest2 =>
          Exists.elim rest2 (fun nxt rest3 =>
            Exists.elim rest3 (fun rng rest4 =>
              Exists.elim rest4 (fun out equal =>
                allocationStep_of_successState sound heap used nxt rng out equal)))))

/-- Inverse allocation adequacy. A cut-free derivation of the internal step
    relation, together with the concrete allocator invariant, yields exactly
    a Lean operational allocation transition. -/
theorem allocationStep_of_derivation {state next : ApiState} {event : Event}
    (sound : state.allocatorSound)
    (derivation : CutFree (PredicateWorld.History.empty
      (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        equations allocStepSlot
        (unarySubstitution (Libraries.Object.quote
          (ApiCode.step state event next))))) :
    ApiStep state event next := by
  exact allocationStep_of_shape sound (allocShape_of_derivation derivation)

end Gnosis.Language.ApiAdequacy
