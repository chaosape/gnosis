import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/- Closed means independent of the external predicate signature, not closed
   in ordinary term variables or in the definition's own recursive argument. -/
mutual
  def closed {G} (a : Kernel.Predicate.Template S N P G) : Bool :=
    match a with
    | .hole _ _ => false
    | .fixed _ => true
    | .tensor a b | .lolli a b | .conj a b | .plus a b => closed a && closed b
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => closed a
    | .mu b _ => bodyClosed b
  def bodyClosed {K G} (a : Kernel.Predicate.Definition S N P K G) : Bool :=
    match a with
    | .recur _ => true
    | .fixed a => closed a
    | .tensor a b | .conj a b | .plus a b => bodyClosed a && bodyClosed b
    | .lolli a b => closed a && bodyClosed b
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => bodyClosed a
end

/-- The direct lowering fragment has strict-positive external occurrences.
    Local fixed points are permitted when independent of these occurrences.
    A positive variance result alone is not an acceptance certificate. -/
def accepted {G} (a : Kernel.Predicate.Template S N P G) : Bool :=
  match a with
  | .hole _ _ | .fixed _ => true
  | .tensor a b | .conj a b | .plus a b => accepted a && accepted b
  | .lolli a b => closed a && accepted b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => accepted a
  | .mu b _ => bodyClosed b

mutual
  theorem closedInstantiate {G} (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
      (rho eta : Assignment S N P) : Template.instantiate rho a = Template.instantiate eta a := by
    match a with
    | .hole _ _ => cases h
    | .fixed _ => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      have both := Bool.and_eq_true_iff.mp h
      simp only [Template.instantiate, closedInstantiate a both.1 rho eta, closedInstantiate b both.2 rho eta]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [Template.instantiate, closedInstantiate a h rho eta]
    | .mu b args => simp only [Template.instantiate, bodyClosedInstantiate b h rho eta]
  theorem bodyClosedInstantiate {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodyClosed b = true)
      (rho eta : Assignment S N P) : Template.instantiateBody rho b = Template.instantiateBody eta b := by
    match b with
    | .recur _ => rfl
    | .fixed a => simp only [Template.instantiateBody, closedInstantiate a h rho eta]
    | .tensor a b | .conj a b | .plus a b =>
      have both := Bool.and_eq_true_iff.mp h
      simp only [Template.instantiateBody, bodyClosedInstantiate a both.1 rho eta, bodyClosedInstantiate b both.2 rho eta]
    | .lolli a b =>
      have both := Bool.and_eq_true_iff.mp h
      simp only [Template.instantiateBody, closedInstantiate a both.1 rho eta, bodyClosedInstantiate b both.2 rho eta]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [Template.instantiateBody, bodyClosedInstantiate a h rho eta]
end

/-- Closed leaves can be evaluated with any assignment. Choosing zero here
    is executable and does not add a zero assumption to any sequent. -/
def closedFormula {G} (a : Kernel.Predicate.Template S N P G) : Formula S N G :=
  Template.instantiate (fun _ => .zero) a

def lower {G} (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : Body S N P G :=
  match a with
  | .hole i args => .recur i args
  | .fixed a => .fixed (Single.embed a)
  | .tensor a b => .tensor (lower a (Bool.and_eq_true_iff.mp h).1) (lower b (Bool.and_eq_true_iff.mp h).2)
  | .conj a b => .conj (lower a (Bool.and_eq_true_iff.mp h).1) (lower b (Bool.and_eq_true_iff.mp h).2)
  | .plus a b => .plus (lower a (Bool.and_eq_true_iff.mp h).1) (lower b (Bool.and_eq_true_iff.mp h).2)
  | .lolli a b => .lolli (closedFormula a) (lower b (Bool.and_eq_true_iff.mp h).2)
  | .bang a => .bang (lower a h)
  | .all s a => .all s (lower a h)
  | .ex s a => .ex s (lower a h)
  | .nabla s allowed a => .nabla s allowed (lower a h)
  | .mu b args => .fixed (closedFormula (.mu b args))

/-- A total executable compiler. Rejection is explicit, with no fallback
    that treats an unsupported recursive occurrence as a fixed formula. -/
def compile {G} (a : Kernel.Predicate.Template S N P G) : Option (Body S N P G) :=
  if h : accepted a = true then some (lower a h) else none

theorem lowerFill {G} (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) (rho : Assignment S N P) :
    (lower a h).fill rho = Template.instantiate rho a := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [lower, Body.fill, Template.instantiate,
      lowerFill a (Bool.and_eq_true_iff.mp h).1 rho, lowerFill b (Bool.and_eq_true_iff.mp h).2 rho]
  | .lolli a b =>
    simp only [lower, Body.fill, Template.instantiate, closedFormula,
      lowerFill b (Bool.and_eq_true_iff.mp h).2 rho, closedInstantiate a (Bool.and_eq_true_iff.mp h).1 (fun _ => .zero) rho]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [lower, Body.fill, Template.instantiate, lowerFill a h rho]
  | .mu b args => exact closedInstantiate (.mu b args) h (fun _ => .zero) rho
termination_by structural a

theorem compileSome {G} (a : Kernel.Predicate.Template S N P G) (b : Body S N P G) :
    compile a = some b <-> exists h : accepted a = true, lower a h = b := by
  unfold compile
  split <;> simp_all

theorem compileNone {G} (a : Kernel.Predicate.Template S N P G) : compile a = none <-> accepted a = false := by
  unfold compile
  split <;> simp_all

theorem compileCorrect {G} {a : Kernel.Predicate.Template S N P G} {b : Body S N P G}
    (compiled : compile a = some b) (rho : Assignment S N P) : b.fill rho = Template.instantiate rho a := by
  let .intro h eq := (compileSome a b).mp compiled
  subst b
  exact lowerFill a h rho

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
