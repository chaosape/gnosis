import Prover.LinearSyntax
import Prover.Exchange

/-! Typed binder operations share the kernel's substitutions and history.
Occurrence selection has explicit exchange evidence. -/
namespace Prover.Linear
open Logic.Reasoning.Adequacy.Quantified
open Logic.HigherOrder Logic.HigherOrder.Nominal Logic.HigherOrder.Nominal.PredicateWorld
open Binding.Quantified

def introduce (e : File.Expected) : Result Step := do
  let c := e.claim
  let g := raw c.assumptions
  match c.goal with
  | .all s b =>
    let child := Claim.mk c.nominal c.mode _ _ (.ordinary s c.history)
      (weakenTerm s c.assumptions) b
    return unary (.linear (.mk e.table child)) (node 20 [raw s,g,raw b])
  | .allPred k b =>
    let child := Claim.mk c.nominal c.mode _ _ (.predicate k c.history)
      (weakenPredicate k c.assumptions) b
    return unary (.linear (.mk e.table child)) (node 24 [raw k,g,raw b])
  | _ => throw "expected universal quantification"

def supply (e : File.Expected) (arg : Arg) : Result Step := do
  let c := e.claim
  let g := raw c.assumptions
  let ask := fun a => Goal.linear (.mk e.table {c with goal := a})
  match c.goal with
  | .ex s b =>
    let t <- witness e.table.signature c.terms s arg
    return unary (ask (b.instantiateTerm t)) (node 22 [raw s,g,raw b,raw t])
  | .exPred k b =>
    let f <- formula e.table.signature c.nominal c.predicates (k ++ c.terms) arg
    return unary (ask (b.instantiatePredicate f)) (node 26 [raw k,g,raw b,raw f])
  | _ => throw "expected existential quantification"

def specialize (e : File.Expected) (index : Nat) (arg : Option Arg) : Result Step := do
  let c := e.claim
  let a <- parameter c.assumptions index
  let ids := rest c.assumptions.length [index]
  let ys <- select c.assumptions ids
  let g := raw ys
  let z := raw c.goal
  let ask := fun h => Goal.linear (.mk e.table {c with assumptions := h :: ys})
  let back <- shuffle (c.assumptions.map raw) z (index :: ids)
  match a,arg with
  | .all s b,some x =>
    let t <- witness e.table.signature c.terms s x
    return (unary (ask (b.instantiateTerm t)) (node 21 [raw s,g,raw b,z,raw t])).wrap back
  | .allPred k b,some x =>
    let f <- formula e.table.signature c.nominal c.predicates (k ++ c.terms) x
    return (unary (ask (b.instantiatePredicate f)) (node 25 [raw k,g,raw b,z,raw f])).wrap back
  | .ex s b,none =>
    let child := Claim.mk c.nominal c.mode _ _ (.ordinary s c.history) (b :: weakenTerm s ys)
      (c.goal.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))
    return (unary (.linear (.mk e.table child)) (node 23 [raw s,g,raw b,z])).wrap back
  | .exPred k b,none =>
    let child := Claim.mk c.nominal c.mode _ _ (.predicate k c.history) (b :: weakenPredicate k ys)
      (c.goal.rename (fun i => .there i))
    return (unary (.linear (.mk e.table child)) (node 27 [raw k,g,raw b,z])).wrap back
  | _,_ => throw "use instantiate for all or cases for ex"

def generic (e : File.Expected) (chosen : List Arg) (right : Bool) : Result Step := do
  let c := e.claim
  let ns <- indices chosen c.assumptions.length
  let selected <- select c.assumptions ns
  let ids := rest c.assumptions.length ns
  let ys <- select c.assumptions ids
  let back <- shuffle (c.assumptions.map raw) (raw c.goal) (ns ++ ids)
  let source <- if right then pure c.goal else need selected.head? "expected a generic resource"
  let .nabla s allowed b := source | throw "expected nabla"
  let bodies <- selected.mapM fun f => do
    let .nabla t _ body := f | throw "selected resource is not generic"
    require (raw t == raw s) "different nominal sorts"
    typed (Binding.Formula e.table.signature c.nominal c.predicates (s :: c.terms))
      (raw body) "invalid generic body"
  let goal := if right then b else
    c.goal.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)
  let child := Claim.mk c.nominal c.mode _ _ (.fresh s allowed c.history)
    (bodies ++ weakenTerm s ys) goal
  let make := node (if right then 28 else 29)
    [raw s,raw bodies,raw ys,if right then raw b else raw c.goal]
  return (unary (.linear (.mk e.table child)) make).wrap back

end Prover.Linear
