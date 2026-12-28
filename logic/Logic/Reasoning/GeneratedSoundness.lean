import Logic.Reasoning.GeneratedDerivation
import Logic.Reasoning.Soundness

/-! Soundness for generated data induction. The embedding of ordinary R
uses unrestricted R soundness unchanged. The induction constructor is
sound only in models whose carrier for every sort is equivalent to the
described finite trees and whose constructor functions generate those
trees. This premise is explicit; it is not derived from arbitrary Kripke
model laws. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

/-- A two-sided inverse for the carrier correspondence used by the data
model.  This is stated directly so the reasoning library needs no external
equivalence library. -/
structure CarrierIso (A B : Type) where
  toFun : A -> B
  invFun : B -> A
  left_inv : forall value, invFun (toFun value) = value
  right_inv : forall value, toFun (invFun value) = value

theorem cast_trans_apply {A : S -> Type} {first middle last : S}
    (left : middle = last) (right : first = middle) (value : A first) :
    cast (congrArg A (right.trans left)) value =
      cast (congrArg A left) (cast (congrArg A right) value) := by
  cases right
  cases left
  rfl

/-- A Kripke model realizes a data description when every sort has exactly
the generated finite-tree carrier and every selected constructor evaluates
to the corresponding finite-tree node. -/
structure DataRealization (description : DataDescription S signature)
    (model : KripkeModel S signature) : Type where
  carrierEquiv : forall sort : S,
    CarrierIso (model.Carrier sort) (Data.Tree (description.grammar) sort)
  constructor_agrees : forall (constructor : description.Constructor)
    (arguments : (i : Fin (signature.functionArguments
      (description.function constructor)).length) ->
        model.Carrier ((signature.functionArguments
          (description.function constructor))[i])),
    (carrierEquiv (description.resultSort constructor)).toFun
        (model.functionInterpretation (description.function constructor)
          arguments) =
      @Data.Tree.node S (description.grammar)
        (description.resultSort constructor)
        (Subtype.mk constructor rfl)
        (fun i => (carrierEquiv _).toFun (arguments i))

namespace Env

variable {model : KripkeModel S signature} {V : List S}

/-- Forget a prefix of data variables, keeping the original environment. -/
def underPrefix (pre : List S) (environment : Env model (pre ++ V)) :
    Env model V :=
  fun sort entry => environment sort (Var.under pre entry)

/-- Extend an environment by one value for each variable in a prefix. The
values are indexed in the same left-to-right order as the prefix. -/
def extendPrefix : (pre : List S) ->
    ((i : Fin pre.length) -> model.Carrier (pre[i])) ->
    Env model V -> Env model (pre ++ V)
  | [], _, environment => environment
  | _ :: rest, values, environment =>
      Env.extend
        (extendPrefix rest (fun i => values i.succ) environment)
        (values 0)

theorem extendPrefix_underPrefix (pre : List S)
    (values : (i : Fin pre.length) -> model.Carrier (pre[i]))
    (environment : Env model V) :
    Env.underPrefix pre (Env.extendPrefix pre values environment) = environment := by
  induction pre generalizing environment with
  | nil => rfl
  | cons sort rest ih =>
      funext current entry
      change Env.underPrefix rest
        (Env.extendPrefix rest (fun i => values i.succ) environment)
          current entry = environment current entry
      rw [ih (fun i => values i.succ) environment]

theorem extendPrefix_inPrefix (pre : List S)
    (values : (i : Fin pre.length) -> model.Carrier (pre[i]))
    (environment : Env model V) (i : Fin pre.length) :
    Env.extendPrefix pre values environment (pre[i])
        (Var.inPrefix (V := V) pre i) = values i := by
  induction pre generalizing environment with
  | nil => exact nomatch i
  | cons sort rest ih =>
      cases i with
      | mk index bound =>
          cases index with
          | zero => rfl
          | succ older =>
              exact ih (fun i => values i.succ) environment
                (Fin.mk older (Nat.lt_of_succ_lt_succ bound))

end Env

namespace Term

variable {model : KripkeModel S signature} {V : List S}

/-- Evaluating a term after changing only its result sort by an equality is
the same as evaluating first and casting the resulting carrier value. -/
theorem eval_sortCast {left right : S} (equality : left = right)
    (environment : Env model V) (term : Term signature V left) :
    eval environment
        (cast (congrArg (fun sort => Term signature V sort) equality) term) =
      cast (congrArg (fun sort => model.Carrier sort) equality)
        (eval environment term) := by
  cases equality
  rfl

/-- Evaluation of a described constructor is its signature function applied
to the values of the displayed fields. -/
theorem eval_constructorTerm (description : DataDescription S signature)
    (constructor : description.Constructor)
    (environment : Env model (signature.functionArguments
      (description.function constructor) ++ V))
    (arguments : (i : Fin (signature.functionArguments
      (description.function constructor)).length) ->
        model.Carrier ((signature.functionArguments
          (description.function constructor))[i]))
    (lookup : forall i, environment
      ((signature.functionArguments
        (description.function constructor))[i])
      (Var.inPrefix (V := V)
        (signature.functionArguments (description.function constructor)) i) =
      arguments i) :
    eval environment (Form.constructorTerm description constructor) =
      model.functionInterpretation (description.function constructor)
        arguments := by
  unfold Form.constructorTerm
  dsimp only
  simp only [Term.eval]
  have inner : model.functionInterpretation
      (description.function constructor)
        (fun i => environment
          ((signature.functionArguments
            (description.function constructor))[i])
          (Var.inPrefix (V := V)
            (signature.functionArguments
              (description.function constructor)) i)) =
      model.functionInterpretation (description.function constructor)
        arguments := by
    exact congrArg (model.functionInterpretation
      (description.function constructor)) (funext lookup)
  rw [inner]

end Term

namespace Form

variable {model : KripkeModel S signature} {V : List S}

/-- Opening a motive under a freshly introduced prefix respects the
correspondence between the full environment and the original variables. -/
theorem forces_instantiateUnder (pre : List S) {sort : S}
    (head : Term signature (pre ++ V) sort)
    (formula : Form signature (sort :: V))
    (world : model.frame.World) (environment : Env model (pre ++ V)) :
    Forces model world environment
        (instantiateUnder pre head formula) <->
      Forces model world
        (Env.extend (Env.underPrefix pre environment)
          (Term.eval environment head)) formula := by
  unfold instantiateUnder
  rw [forces_open, forces_rename]
  apply forces_env_congr
  intro current entry
  cases entry with
  | head _ => rfl
  | tail _ older => rfl

/-- Apply a quantified prefix of fields to arbitrary field values, at any
future world. -/
theorem forces_quantifyFields_apply (pre : List S)
    (body : Form signature (pre ++ V))
    (world : model.frame.World) (environment : Env model V)
    (holds : Forces model world environment (quantifyFields pre body))
    (future : model.frame.World) (order : model.frame.le world future)
    (values : (i : Fin pre.length) -> model.Carrier (pre[i])) :
    Forces model future (Env.extendPrefix pre values environment) body := by
  revert body world environment holds future order values
  induction pre with
  | nil =>
      intro body world environment holds future order values
      exact forces_mono body world future environment order holds
  | cons sort rest ih =>
      intro body world environment holds future order values
      have restHolds := ih (.all sort body)
        world environment holds future order
        (fun (i : Fin rest.length) => values i.succ)
      exact restHolds future (model.frame.refl future) (values 0)

/-- A right-associated implication chain is forced exactly when forcing all
of its displayed antecedents entails its conclusion. Forcing is persistent,
so the implication is checked at every future world. -/
theorem forces_foldr_imp (formulas : List (Form signature V))
    (target : Form signature V)
    (world : model.frame.World) (environment : Env model V) :
    Forces model world environment (formulas.foldr Form.imp target) <->
      (forall future : model.frame.World,
        model.frame.le world future ->
        (forall formula, List.Mem formula formulas ->
          Forces model future environment formula) ->
        Forces model future environment target) := by
  induction formulas generalizing world with
  | nil =>
      constructor
      case mp =>
        intro holds future order _
        exact forces_mono target world future environment order holds
      case mpr =>
        intro holds
        exact holds world (model.frame.refl world)
          (by intro formula member; cases member)
  | cons formula rest ih =>
      constructor
      case mp =>
        intro holds future order allFuture
        have holdsFuture := holds future order
          (allFuture formula (List.Mem.head _))
        exact (ih future).mp holdsFuture future (model.frame.refl future) (by
          intro other member
          exact allFuture other (List.Mem.tail formula member))
      case mpr =>
        intro allHold future order formulaHolds
        exact (ih future).mpr (by
          intro later laterOrder restHolds
          apply allHold later (model.frame.trans order laterOrder)
          intro current member
          cases member with
          | head _ =>
              exact forces_mono formula future later environment laterOrder
                formulaHolds
          | tail _ older => exact restHolds current older)

end Form

namespace GeneratedDerives

variable (description : DataDescription S signature)

/-- Soundness of generated induction in models realizing its finite-tree
carriers. Core R proofs use unrestricted soundness and gain no assumption. -/
theorem soundness {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    forall (model : KripkeModel S signature),
      DataRealization description model ->
      forall (world : model.frame.World) (environment : Env model V),
        Satisfies model world environment H ->
        Form.Forces model world environment formula := by
  induction proof with
  | core ordinary =>
      intro model realized world environment satisfied
      exact ordinary.soundness model world environment satisfied
  | induct motive cases target casesIH =>
      intro model realized world environment satisfied
      unfold Form.Forces
      intro future order value
      let property : forall sort : S,
          Data.Tree description.grammar sort -> Prop :=
        fun sort tree =>
          forall (environment : Env model V),
            Satisfies model world environment H ->
              Form.Forces model world
                (Env.extend environment
                  ((realized.carrierEquiv sort).invFun tree))
                (motive sort)
      have allTrees : forall {sort : S}
          (tree : Data.Tree description.grammar sort), property sort tree := by
        apply Data.Tree.induction (grammar := description.grammar) property
        intro sort constructor children ih environment satisfiedHere
        have nodeSound : Form.Forces model world
            (Env.extend environment
              ((realized.carrierEquiv sort).invFun
                (Data.Tree.node constructor children)))
            (motive sort) := by
          cases constructor with
          | mk entry equality =>
              cases equality
              change Form.Forces model world
                (Env.extend environment
                  ((realized.carrierEquiv
                    (description.resultSort entry)).invFun
                    (Data.Tree.node
                      ({ val := entry, property := rfl } :
                        description.grammar.Constructor
                          (description.resultSort entry)) children)))
                (motive (description.resultSort entry))
              let function := description.function entry
              let fields := signature.functionArguments function
              let arguments : (i : Fin fields.length) -> model.Carrier fields[i] :=
                fun i => (realized.carrierEquiv fields[i]).invFun (children i)
              let fieldEnvironment := Env.extendPrefix fields arguments environment
              let hypotheses : List (Form signature (fields ++ V)) :=
                (List.finRange fields.length).map
                  (fun i => Form.constructorHypothesis description motive entry i)
              let targetFormula : Form signature (fields ++ V) :=
                Form.instantiateUnder fields
                  (Form.constructorTerm description entry)
                  (motive (description.resultSort entry))
              have caseHolds := casesIH entry model realized world environment
                satisfiedHere
              rw [Form.inductionCase_eq] at caseHolds
              change Form.Forces model world environment
                (Form.quantifyFields fields (hypotheses.foldr Form.imp targetFormula))
                at caseHolds
              have bodyHolds := Form.forces_quantifyFields_apply fields
                (hypotheses.foldr Form.imp targetFormula)
                world environment caseHolds world (model.frame.refl world) arguments
              have targetHolds := (Form.forces_foldr_imp hypotheses targetFormula
                world fieldEnvironment).mp bodyHolds world (model.frame.refl world)
                (by
                  intro hypothesis member
                  cases List.mem_map.mp member with
                  | intro i rest =>
                      cases rest with
                      | intro _ equality =>
                          rw [<- equality]
                          change Form.Forces model world fieldEnvironment
                            (Form.instantiateUnder fields
                              (.var (Var.inPrefix (V := V) fields i))
                              (motive (fields[i])))
                          rw [Form.forces_instantiateUnder fields
                            (.var (Var.inPrefix (V := V) fields i))
                            (motive (fields[i])) world fieldEnvironment]
                          rw [Env.extendPrefix_underPrefix fields arguments environment]
                          have evalVar : Term.eval fieldEnvironment
                              (.var (Var.inPrefix (V := V) fields i)) = arguments i :=
                            Env.extendPrefix_inPrefix fields arguments environment i
                          rw [evalVar]
                          change Form.Forces model world (Env.extend environment
                            ((realized.carrierEquiv (fields[i])).invFun (children i)))
                            (motive (fields[i]))
                          exact ih i environment satisfiedHere)
              rw [Form.forces_instantiateUnder fields
                (Form.constructorTerm description entry)
                (motive (description.resultSort entry)) world fieldEnvironment]
                at targetHolds
              rw [Env.extendPrefix_underPrefix fields arguments environment]
                at targetHolds
              rw [Term.eval_constructorTerm description entry fieldEnvironment
                arguments (by
                  intro i
                  exact Env.extendPrefix_inPrefix fields arguments environment i)]
                at targetHolds
              have agreement := realized.constructor_agrees entry arguments
              dsimp [DataDescription.grammar] at agreement
              have childMap :
                  (fun i : Fin (signature.functionArguments
                      (description.function entry)).length =>
                    (realized.carrierEquiv (signature.functionArguments
                      (description.function entry))[i.val]).toFun
                      (arguments i)) = children := by
                funext i
                exact (realized.carrierEquiv (signature.functionArguments
                  (description.function entry))[i]).right_inv (children i)
              rw [childMap] at agreement
              have inverse :
                  (realized.carrierEquiv (description.resultSort entry)).invFun
                      (Data.Tree.node
                        ({ val := entry, property := rfl } :
                          description.grammar.Constructor
                            (description.resultSort entry)) children) =
                    model.functionInterpretation (description.function entry)
                      arguments := by
                rw [<- agreement]
                exact (realized.carrierEquiv
                  (description.resultSort entry)).left_inv _
              rw [inverse]
              exact targetHolds
        exact nodeSound
      have current := allTrees ((realized.carrierEquiv target).toFun value)
        environment satisfied
      rw [(realized.carrierEquiv target).left_inv value] at current
      exact Form.forces_mono (motive target) world future
        (Env.extend environment value) order current

end GeneratedDerives

end Logic.Reasoning
