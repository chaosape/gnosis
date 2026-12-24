import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.Nominal.Sets

/-- Heterogeneous finite products indexed by the same slots as object syntax. -/
abbrev Slot.productSpace {A : Type} (P : List A) (X : A -> Space.{0}) : Space where
  Carrier := {a : A} -> Slot P a -> (X a).Carrier
  action := {
    act := fun p v {a} i => (X a).action.act p (v i)
    identity := fun v => by funext a i; exact (X a).action.identity (v i)
    compose := fun p q v => by funext a i; exact (X a).action.compose p q (v i) }
  finite := by
    intro v
    induction P with
    | nil => exact .intro [] (fun _ _ => by funext a i; nomatch i)
    | cons a P ih =>
      let .intro E he := (X a).finite (v .here)
      let .intro F hf := ih (fun i => v (.there i))
      refine .intro (E ++ F) (fun p hp => ?_)
      have both := Permutation.fixesAppend.mp hp
      funext b i
      cases i with
      | here => exact he p both.left
      | there i => exact congrArg (fun v => @v b i) (hf p both.right)

abbrev Slot.sumSpace {A : Type} (P : List A) (X : A -> Space.{0}) : Space where
  Carrier := Sigma (fun a => Prod (Slot P a) (X a).Carrier)
  action := {
    act := fun p v => .mk v.1 (v.2.1, (X v.1).action.act p v.2.2)
    identity := by intro v; cases v; simp only [Action.identity]
    compose := by intro p q v; cases v; simp only [Action.compose] }
  finite := by
    intro v
    cases v with
    | mk a ix =>
      cases ix with
      | mk i x =>
        let .intro E h := (X a).finite x
        exact .intro E (fun p hp => congrArg (fun y : (X a).Carrier => (Sigma.mk a (i,y) : Sigma (fun a => Prod (Slot P a) (X a).Carrier))) (h p hp))

def Slot.project {A : Type} {P : List A} (X : A -> Space.{0}) {a} (i : Slot P a) :
    Map (Slot.productSpace P X) (X a) where
  toFun := fun v => v i
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def Slot.inject {A : Type} {P : List A} (X : A -> Space.{0}) {a} (i : Slot P a) :
    Map (X a) (Slot.sumSpace P X) where
  toFun := fun x => .mk a (i,x)
  finite := .intro [] (functionSupport.mpr (by intro p _ x; rfl))

def Slot.tuple {A : Type} {P : List A} {Y : Space.{0}} (X : A -> Space.{0})
    (fs : {a : A} -> Slot P a -> Map Y (X a)) : Map Y (Slot.productSpace P X) where
  toFun := fun y {a} i => (fs i).toFun y
  finite := by
    let .intro E h := (Slot.productSpace P (fun a => Y.arrow (X a))).finite fs
    refine .intro E (functionSupport.mpr ?_)
    intro p hp y
    funext a i
    have support : (functionAction Y (X a)).Supports E (fs i).toFun := by
      intro q hq
      exact congrArg (fun fs => (@fs a i).toFun) (h q hq)
    exact functionSupport.mp support p hp y

variable {S : Signature} {N : List (Ty S.arity)}

abbrev valuationSpace (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) : Space :=
  Slot.productSpace P (predicateSpace M)

abbrev argumentSpace (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) : Space :=
  Slot.sumSpace P M.toModel.envSpace

def packValuation (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) :
    Map (valuationSpace M P) (M.action.relations (argumentSpace M P)) where
  toFun := fun v => {
    toFun := fun x => (v x.2.1).toFun x.2.2
    finite := by
      let .intro E h := (valuationSpace M P).finite v
      refine .intro E (functionSupport.mpr ?_)
      intro p hp x
      have support : (functionAction (M.toModel.envSpace x.1) M.action.assertions).Supports E (v x.2.1).toFun := by
        intro q hq
        exact congrArg (fun v => (@v x.1 x.2.1).toFun) (h q hq)
      exact functionSupport.mp support p hp x.2.2 }
  finite := .intro [] (functionSupport.mpr (by
    intro p _ v
    apply Map.ext
    funext x
    cases x
    rfl))

def unpackValuation (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) :
    Map (M.action.relations (argumentSpace M P)) (valuationSpace M P) where
  toFun := fun v {K} i => v.compose (Slot.inject M.toModel.envSpace i)
  finite := .intro [] (functionSupport.mpr (by
    intro p _ v
    funext K i
    apply Map.ext
    rfl))

theorem unpackPackValuation (M : Scoped.SupportedModel S N) {P} (v : Valuation M P) :
    @Eq (Valuation M P) ((unpackValuation M P).toFun ((packValuation M P).toFun v)) v := by
  funext K i
  apply Map.ext
  rfl

theorem packUnpackValuation (M : Scoped.SupportedModel S N) {P}
    (v : (M.action.relations (argumentSpace M P)).Carrier) :
    (packValuation M P).toFun ((unpackValuation M P).toFun v) = v := by
  apply Map.ext
  funext x
  cases x with
  | mk K v => cases v; rfl

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
