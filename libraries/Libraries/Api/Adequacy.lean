import Libraries.Api.Forward
import Libraries.ObjectModel
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.FamilySemantics

/-!
All slots are interpreted at once by finite clause evaluations. In
particular a recursive call has to supply the corresponding subrun.
The equations are pure tests. At any PCM they hold exactly at the
unit, leaving other ownership to separate atoms.
-/
namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

open Logic.Nominal.Sets
open Gnosis.Libraries.ObjectModel hiding signature U
variable {G : Scope} {R : Slots}

private def read (env : Environment objectModel G) : Inputs G :=
  fun i => lookup objectModel i env

private theorem readSingle (d : Data) : read (unaryEnvironment d) = single d := by
  funext i
  cases i with
  | here => rfl
  | there k => nomatch k

private theorem readBind (env : Environment objectModel G) (d : Data) :
    read (G := U :: G) (d, env) = bind (read env) d := by
  funext i
  cases i <;> rfl

private theorem get_eq (x : Expr G) (env : Environment objectModel G) :
    eval objectModel x.term env = x.get (read env) := by
  induction x with
  | var i => rfl
  | leaf => rfl
  | fork a b ha hb =>
    change Data.fork (eval objectModel a.term env) (eval objectModel b.term env) = _
    rw [ha, hb]
    rfl

private theorem unaryEnv (t : Term signature G U) (env : Environment objectModel G) :
    substituteEnvironment objectModel (unarySubstitution t) env =
      unaryEnvironment (eval objectModel t env) := by
  apply environmentExt objectModel
  intro A i
  cases i with
  | here =>
    simp only [substituteEnvironment, lookupPack, unarySubstitution]
    rfl
  | there k => nomatch k

/-- The partial monoid carries linear resources. Each predicate name
denotes an exact holding. Its arguments are ignored in this model. -/
structure World where
  pcm : Logic.PartialModel
  claim : Nat -> pcm.Resource

namespace World
variable (W : World)

private def assertion (P : W.pcm.Pred) :
    (ResourceAction.trivial W.pcm.asResource).Assertion where
  predicate := { toFun := P, finite := .intro [] (fun _ _ => rfl) }
  stable := by
    intro x y r join discard value
    change x = W.pcm.unit at discard
    subst x
    rw [(W.pcm.leftId y r).mp join]
    exact value

def model : Scoped.SupportedModel signature [] where
  toScopedModel := objectScopedModel
  resources := W.pcm.asResource
  action := ResourceAction.trivial _
  predicate := fun sym => Map.constant _ (W.assertion (fun r => r = W.claim sym.name))

def emptyValuation : Inductive.Kernel.Predicate.Valuation W.model [] :=
  fun i => nomatch i

def denotes (a : Formula signature [] [] []) : W.pcm.Pred :=
  a.interp W.model W.emptyValuation objectEnvironment

private def valuation (p : Program R) :
    Inductive.Kernel.Predicate.Valuation W.model R :=
  fun i => {
    toFun := fun env => W.assertion (fun r =>
      r = W.pcm.unit /\ Run p (read env) (p.body i))
    finite := .intro [] (functionSupport.mpr (fun perm _ env => by
      apply ResourceAction.Assertion.ext W.model.action
      funext r
      have fixed : read ((objectModel.envSpace _).action.act perm env) = read env := by
        funext x
        exact lookupEquivariant objectModel x perm env
      change (r = W.pcm.unit /\
          Run p (read ((objectModel.envSpace _).action.act perm env)) (p.body i)) =
        (r = W.pcm.unit /\ Run p (read env) (p.body i))
      rw [fixed])) }

private theorem reflectBody (p : Program R) (a : Body R G)
    (env : Environment objectModel G) (r : W.pcm.Resource)
    (h : a.compile.interp W.model (W.valuation p) env r) :
    r = W.pcm.unit /\ Run p (read env) a := by
  induction a generalizing r with
  | yes => exact .intro h .yes
  | no => exact False.elim h
  | equal x y =>
    refine .intro h.1 (.equal ?_)
    rw [<- get_eq, <- get_eq]
    exact h.2
  | both a b ia ib =>
    let .intro x (.intro y (.intro join (.intro ha hb))) := h
    let .intro hx left := ia env x ha
    let .intro hy right := ib env y hb
    subst x y
    exact .intro ((W.pcm.leftId _ _).mp join) (.both left right)
  | either a b ia ib =>
    cases h with
    | inl left => exact (ia env r left).imp_right Run.left
    | inr right => exact (ib env r right).imp_right Run.right
  | someValue a ih =>
    cases h with
    | intro d hd =>
      have sub := ih (d, env) r hd
      rw [readBind env d] at sub
      exact sub.imp_right (.witness d)
  | call i x =>
    change r = W.pcm.unit /\
      Run p (read (substituteEnvironment objectModel (unarySubstitution x.term) env))
        (p.body i) at h
    rw [unaryEnv, readSingle (eval objectModel x.term env), get_eq] at h
    exact h.imp_right Run.call

private theorem invariant (p : Program R) :
    Family.Prefixed W.model W.emptyValuation objectEnvironment
      (Source.bodies p.equations) (W.valuation p) := by
  intro K i env r h
  rw [Source.bodiesMeaning W.model p.equations W.emptyValuation
    objectEnvironment (W.valuation p) i env] at h
  exact W.reflectBody p (p.body i) env r h

theorem atUnit {p : Program R} {i : Slot R [U]} {d : Data} {mode : Logic.Mode}
    (proof : Derives mode (PredicateWorld.History.empty (S := signature) (N := [])) []
      (Source.call p.equations i (unarySubstitution (Object.quote d)))) :
    W.denotes (Source.call p.equations i (unarySubstitution (Object.quote d))) W.pcm.unit :=
  PredicateWorld.Binding.Quantified.soundness proof W.model
    W.emptyValuation objectEnvironment trivial W.pcm.unit rfl

theorem meaning (p : Program R) (i : Slot R [U]) (d : Data) (r : W.pcm.Resource) :
    W.denotes (Source.call p.equations i (unarySubstitution (Object.quote d))) r <->
      r = W.pcm.unit /\ Holds p i d := by
  constructor
  . intro member
    have atCall := congrFun (Source.callMeaning W.model p.equations p.accepted
      W.emptyValuation objectEnvironment i (unarySubstitution (Object.quote d))) r
    have actual := atCall.mp member
    have pack : substituteEnvironment W.model.toModel
        (unarySubstitution (Object.quote d)) objectEnvironment = unaryEnvironment d := by
      exact (unaryEnv _ objectEnvironment).trans (congrArg unaryEnvironment (quote_eval d _))
    rw [pack] at actual
    have step := Family.semanticLeastBelowPrefixed (M := W.model)
      (b := Source.bodies p.equations) (values := W.valuation p)
      (closed := W.invariant p) (i := i) (args := unaryEnvironment d) (r := r)
    have maps := congrArg (fun v : Inductive.Kernel.Predicate.Valuation W.model R =>
      v (K := [U]) i)
      (Source.resultMeaning W.model p.equations p.accepted
        W.emptyValuation objectEnvironment)
    rw [maps] at step
    have result := step actual
    change r = W.pcm.unit /\ Run p (read (unaryEnvironment d)) (p.body i) at result
    rw [readSingle] at result
    exact result
  . intro h
    rw [h.1]
    exact W.atUnit (forward h.2)

end World

/-- Allowing internal cuts does not change any closed API answer.
Use the same semantic argument for arbitrary input derivations. -/
theorem adequateMode (mode : Logic.Mode) (p : Program R) (i : Slot R [U]) (d : Data) :
    Derives mode (PredicateWorld.History.empty (S := signature) (N := [])) []
      (Source.call p.equations i (unarySubstitution (Object.quote d))) <-> Holds p i d := by
  constructor
  . intro proof
    let W : World := { pcm := truthPCM, claim := fun _ => PUnit.unit }
    exact ((W.meaning p i d _).mp (W.atUnit proof)).2
  . intro run
    exact Derives.ofCutFree (forward run) mode

theorem inverse {p : Program R} {i : Slot R [U]} {d : Data}
    (proof : Provable p i d) : Holds p i d :=
  (adequateMode .free p i d).mp proof

/-- Exact agreement at every packed argument and every unary slot,
including recursive helpers and the finite-trace predicate. -/
theorem adequate (p : Program R) (i : Slot R [U]) (d : Data) :
    Provable p i d <-> Holds p i d := Iff.intro inverse forward

end Gnosis.Libraries.Api
