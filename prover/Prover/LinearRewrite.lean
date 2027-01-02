import Prover.Binders

/-! A linear rewrite selects one equality by position. The child
retains all other resources and the certificate records the exchange. -/
namespace Prover.Linear
open Logic.Reasoning.Adequacy.Quantified
open Logic.HigherOrder Logic.HigherOrder.Nominal Logic.HigherOrder.Nominal.PredicateWorld
open Binding.Quantified Binding.Quantified.Certificate

private def instanceCode {S : Signature} {N P G s} (h : History S N P G)
    (f : Equational.Fact S N G) (body : Binding.Formula S N P (s :: G))
    (x y : Term S G s) (eq : FactTree h.terms [f] (.equal x y)) : W :=
  let evidence : {a : Ty S.arity} -> (v : Var (s :: G) a) ->
      FactTree h.terms [f] (.equal (Substitution.single x v) (Substitution.single y v)) :=
    fun {_} v => match v with
      | .here => eq
      | .there i => .convert (.var i) (.var i)
  raw (InstanceTree.substitute (h := h) (fs := [f]) body (Substitution.single x)
    (Substitution.single y) (Binding.Replacement.identity P G) evidence)

def rewriteAt (e : File.Expected) (i : Nat) (motive : Arg) (back : Bool) : Result Step := do
  let c := e.claim
  let .fixed (.equal (s := s) x y) <- parameter c.assumptions i
    | throw "rewrite requires an equality occurrence"
  let f := Equational.Fact.equal (N := c.nominal) x y
  let body <- formula e.table.signature c.nominal c.predicates (s :: c.terms) motive
  let src := if back then y else x
  let dst := if back then x else y
  require (raw (body.instantiateTerm src) == raw c.goal) "rewrite motive does not reconstruct the goal"
  let child := body.instantiateTerm dst
  require (raw child != raw c.goal) "rewrite did not change the goal"
  let cert := if back then instanceCode c.history f body x y (.hyp .head)
    else instanceCode c.history f body y x (.symm (.hyp .head))
  let order := rest c.assumptions.length [i]
  let keep <- select c.assumptions order
  let restore <- shuffle (c.assumptions.map raw) (raw c.goal) (i :: order)
  let goal := Goal.linear (.mk e.table {c with assumptions := keep, goal := child})
  return (unary goal (node 36 [raw [f],raw keep,raw child,raw c.goal,cert])).wrap restore

def conversion (e : File.Expected) : Result Step := do
  let c := e.claim
  let .fixed (.equal x y) := c.goal | throw "expected an equality goal"
  let f := Equational.Fact.equal (N := c.nominal) x y
  let evidence : FactTree c.history.terms [] f := .convert x y
  require evidence.check "terms are not beta/eta convertible"
  let make := node 31 [raw c.assumptions,raw f,raw evidence]
  if c.assumptions.isEmpty then return leaf (make (num 0))
  let unit := Goal.linear (.mk e.table {c with goal := .fixed .one})
  return unary unit make

end Prover.Linear
