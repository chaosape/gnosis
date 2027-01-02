import Prover.Rewrite
import Prover.LinearRewrite

/-! These tactics propose ordinary proof trees. Work.refine checks each
finished subtree and the root against the original independent claim. -/
namespace Prover
open Logic.Reasoning

namespace R
open Higher Higher.Wire

def premise (hs : List String) (a : Arg) : Result Nat := do
  let k <- a.word
  if let some n := hs.idxOf? k then return n
  throw s!"no hypothesis named {k}"

def tactic (c : Claim) (hs : List String) (cmd : List Arg) : Result Step := do
  let mk := fun h g => Goal.reasoning (.mk c.mode c.scope h g)
  let ask := mk c.assumptions
  let hyp := fun (x : Arg) => do parameter c.assumptions (<- premise hs x)
  let g := formula c.goal
  match cmd, c.goal with
  | [.atom "assumption"], _ => return leaf (pair (num 0) g)
  | [.atom "exact",x], _ =>
    require (decide ((<- hyp x) = c.goal)) "hypothesis differs from the goal"
    return leaf (pair (num 0) g)
  | [.atom "intro"], .imp a b =>
    return unary (mk (a :: c.assumptions) b) (node 8 [formula a,formula b])
  | [.atom "intro"], .all s b =>
    return unary (.reasoning (.mk c.mode _ (raise s c.assumptions) b))
      (node 10 [ty s, formula b])
  | [.atom "intro"], .nabla b =>
    return unary (.reasoning (.mk c.mode _ (assumeFresh [] c.assumptions) b))
      (node 14 [num 0,formula b])
  | [.atom "split"], .conj a b =>
    return binary (ask a) (ask b) fun p q => node 2 [formula a,formula b,p] q
  | [.atom "left"], .disj a b => return unary (ask a) (node 5 [formula a,formula b])
  | [.atom "right"], .disj a b => return unary (ask b) (node 6 [formula a,formula b])
  | [.atom "reflexivity"], .eq x _ => return leaf (tree (.same _ x))
  | [.atom "beta"], .eq (.app (.lam t) x) _ => return leaf (tree (.beta _ _ t x))
  | [.atom "eta"], .eq (a := .arr s a) _ f => return leaf (tree (.eta s a f))
  | [.atom "rewrite",h], _ => Rewrite.tactic c (<- hyp h) false none
  | [.atom "rewriteBack",h], _ => Rewrite.tactic c (<- hyp h) true none
  | [.atom "rewrite",h,d], _ => Rewrite.tactic c (<- hyp h) false (some d)
  | [.atom "rewriteBack",h,d], _ => Rewrite.tactic c (<- hyp h) true (some d)
  | [.atom "witness",a], .ex s b =>
    let x <- need (getTerm c.scope s (<- expr a)) "ill-typed witness"
    return unary (ask (Formula.openAt x b)) (node 12 [ty s,formula b,term x])
  | [.atom "generalize",s,x], _ => Rewrite.generalizeGoal c s x
  | [.atom "cases",h], _ =>
    let fact <- hyp h
    let p := tree (.hyp fact)
    match fact with
    | .disj a b =>
      return binary (mk (a :: c.assumptions) c.goal) (mk (b :: c.assumptions) c.goal)
        fun l r => node 7 [formula a,formula b,g,p,l] r
    | .conj a b =>
      -- Close over the two new hypotheses and apply both projections.
      let ab := formula (Formula.imp a c.goal)
      let l := tree (.first a b (.hyp (.conj a b)))
      let r := tree (.second a b (.hyp (.conj a b)))
      return unary (mk (a :: b :: c.assumptions) c.goal) fun u =>
        let body := node 8 [formula b,ab] (node 8 [formula a,g] u)
        node 9 [formula a,g,node 9 [formula b,ab,body] r] l
    | .ex s body =>
      let next := Goal.reasoning (.mk c.mode _ (body :: raise s c.assumptions) (Formula.up s c.goal))
      return unary next (node 13 [ty s,formula body,g,p])
    | .nabla body =>
      let next := Goal.reasoning (.mk c.mode _ (body :: assumeFresh [] c.assumptions)
        (Formula.up .name c.goal))
      return unary next (node 15 [num 0,formula body,g,p])
    | _ => throw "cases requires a conjunction, disjunction, existential or generic hypothesis"
  | [.atom "apply",h], _ =>
    let .imp a b <- hyp h | throw "expected an implication"
    require (decide (b = c.goal)) "conclusion differs from the goal"
    return unary (ask a) (node 9 [formula a,g,tree (.hyp (.imp a b))])
  | [.atom "instantiate",h,x], _ =>
    let .all s b <- hyp h | throw "expected a universal"
    let t <- need (getTerm c.scope s (<- expr x)) "ill-typed instance"
    return leaf (tree (.allE s b t (.hyp (.all s b))))
  | [.atom "first",h], _ | [.atom "second",h], _ =>
    let .conj a b <- hyp h | throw "expected a conjunction"
    let .atom k :: _ := cmd | throw "expected a projection"
    return leaf (node (if k == "first" then 3 else 4) [formula a,formula b]
      (tree (.hyp (.conj a b))))
  | [.atom "absurd"], _ => return unary (ask .bot) (node 1 [g])
  | [.atom k,ts,ds,inv], _ =>
    require (k == "induction" || k == "coinduction") "expected an induction rule"
    let law <- R.principle (k == "coinduction") ts ds inv
    let .imp a b := (Formula.closed law.law : Formula c.scope) | throw "invalid induction law"
    require (decide (b = c.goal)) "invariant family does not imply this goal"
    return unary (ask a) (node 9 [formula a,g,pair (num 22) (Wire.principle law)])
  | _,_ => throw "inapplicable R tactic"

end R

namespace Linear
open Adequacy.Quantified

private def sub (e : File.Expected) (xs : List W) (c : W) : Result Goal := do
  let g := e.claim
  let z := fields [raw g.nominal, num (match g.mode with | .free => 0 | .full => 1),
    raw g.predicates,raw g.terms,raw g.history,vec xs] c
  return .linear (.mk e.table (<- typed (Claim e.table.signature) z "invalid subgoal"))

def tactic (e : File.Expected) (cmd : List Arg) : Result Step := do
  let xs := e.claim.assumptions.map raw
  let c := raw e.claim.goal
  let g := vec xs
  match cmd,c with
  | [.atom "id"], _ => return leaf (pair (num 1) c)
  | [.atom "convert"], _ => conversion e
  | [.atom "rewrite",i,d], _ => rewriteAt e (<- i.nat) d false
  | [.atom "rewriteBack",i,d], _ => rewriteAt e (<- i.nat) d true
  | [.atom "one"], _ => return leaf (num 0)
  | [.atom "top"], _ => return leaf (pair (num 14) g)
  | [.atom "intro"], .pair (.num 3) (.pair a b) =>
    return unary (<- sub e (a :: xs) b) (node 6 [g,a,b])
  | [.atom "intro"], _ => introduce e
  | [.atom "witness",x], _ => supply e x
  | [.atom "instantiate",i,x], _ => specialize e (<- i.nat) (some x)
  | [.atom "open",.group positions], _ => generic e positions true
  | [.atom "openLeft",.group positions], _ => generic e positions false
  | [.atom "apply",i,.group used], _ =>
    let n <- i.nat
    let .pair (.num 3) (.pair a b) <- parameter xs n | throw "expected a linear implication"
    let ns <- indices used xs.length
    require (!ns.contains n) "cannot also use the implication in its premise"
    let rs := rest xs.length (n :: ns)
    let l <- select xs ns
    let r <- select xs rs
    let step := binary (<- sub e l a) (<- sub e (b :: r) c)
      (fun p q => node 7 [vec l,vec r,a,b,c,p] q)
    return step.wrap (<- shuffle xs c (n :: ns ++ rs))
  | [.atom "cut",arg,.group used], _ =>
    let .full := e.claim.mode | throw "cut requires full mode"
    let a <- form e.table.signature e.claim.predicates e.claim.terms arg
    let ns <- indices used xs.length
    let rs := rest xs.length ns
    let l <- select xs ns
    let r <- select xs rs
    let step := binary (<- sub e l a) (<- sub e (a :: r) c)
      (fun p q => node 30 [vec l,vec r,a,c,p] q)
    return step.wrap (<- shuffle xs c (ns ++ rs))
  | [.atom "promote"], .pair (.num 6) a =>
    return unary (<- sub e xs a) (node 16 [g,a])
  | [.atom "left"], .pair (.num 5) (.pair a b) =>
    return unary (<- sub e xs a) (node 11 [g,a,b])
  | [.atom "right"], .pair (.num 5) (.pair a b) =>
    return unary (<- sub e xs b) (node 12 [g,a,b])
  | [.atom "split"], .pair (.num 4) (.pair a b) =>
    return binary (<- sub e xs a) (<- sub e xs b) fun p q => node 8 [g,a,b,p] q
  | [.atom "split",.group used,.group shared], .pair (.num 2) (.pair a b) =>
    let left <- indices used xs.length
    let both <- indices shared xs.length
    require (!left.any both.contains) "shared and exclusive occurrences overlap"
    let (copies,contract) <- duplicate c xs both
    let expanded := copies ++ xs
    let ns := (List.range both.length).reverse ++ left.map (fun i => both.length + i)
    let rs := rest expanded.length ns
    let l <- select expanded ns
    let r <- select expanded rs
    let step := binary (<- sub e l a) (<- sub e r b)
      (fun p q => node 4 [vec l,vec r,a,b,p] q)
    return (step.wrap (<- shuffle expanded c (ns ++ rs))).wrap contract
  | [.atom "split",.group used], .pair (.num 2) (.pair a b) =>
    let ns <- indices used xs.length
    let rs := rest xs.length ns
    let l <- select xs ns
    let r <- select xs rs
    let step := binary (<- sub e l a) (<- sub e r b)
      (fun p q => node 4 [vec l,vec r,a,b,p] q)
    return step.wrap (<- shuffle xs c (ns ++ rs))
  | [.atom "exchange",.group order], _ =>
    let ns <- indices order xs.length
    require (ns.length == xs.length) "expected every occurrence exactly once"
    return unary (<- sub e (<- select xs ns) c) (<- shuffle xs c ns)
  | [.atom k,i], _ =>
    let n <- i.nat
    let a <- parameter xs n
    let ids := rest xs.length [n]
    let ys <- select xs ids
    let d := vec ys
    let reindex <- shuffle xs c (n :: ids)
    let step <- match k,a with
      | "cases", .pair (.num 8) _ | "cases", .pair (.num 11) _ =>
        return <- specialize e n none
      | "cases", .pair (.num 0) (.num 11) => pure (unary (<- sub e ys c) (node 3 [d,c]))
      | "cases", .pair (.num 0) (.num 13) => pure (leaf (node 15 [d] c))
      | "cases", .pair (.num 2) (.pair p q) =>
        pure (unary (<- sub e (p :: q :: ys) c) (node 5 [d,p,q,c]))
      | "cases", .pair (.num 5) (.pair p q) =>
        pure (binary (<- sub e (p :: ys) c) (<- sub e (q :: ys) c)
          (fun l r => node 13 [d,p,q,c,l] r))
      | "first", .pair (.num 4) (.pair p q) =>
        pure (unary (<- sub e (p :: ys) c) (node 9 [d,p,q,c]))
      | "second", .pair (.num 4) (.pair p q) =>
        pure (unary (<- sub e (q :: ys) c) (node 10 [d,p,q,c]))
      | "derelict", .pair (.num 6) p =>
        pure (unary (<- sub e (p :: ys) c) (node 17 [d,p,c]))
      | "weaken", .pair (.num 6) p => pure (unary (<- sub e ys c) (node 18 [d,p,c]))
      | "contract", .pair (.num 6) p =>
        pure (unary (<- sub e (a :: a :: ys) c) (node 19 [d,p,c]))
      | _,_ => throw "rule does not apply to this occurrence"
    return step.wrap reindex
  | _,_ => throw "inapplicable SL tactic"
end Linear
end Prover
