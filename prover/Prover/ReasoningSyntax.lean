import Prover.Core

/-! Text is elaborated through the existing R decoder. A block supplies
one closed equation per slot. Its terms can use only the formal parameter
and local binders. -/
namespace Prover.R
open Logic.Reasoning Logic.Reasoning.Higher
open Wire (Claim)
open BinderTrial (Ty)

def sort : Arg -> Result W
  | .atom "name" => pure (num 0)
  | .atom "obj" => pure (num 1)
  | .atom "code" => pure (num 2)
  | .group [s,.atom "->",t] => do return pair (<- sort s) (<- sort t)
  | _ => throw "expected name, obj, code or (S -> T)"

def expr : Arg -> Result W
  | .atom w => do
    if w.startsWith "v" then return num (<- subscript w)
    require (w.startsWith "n") "use v0 for a bound variable or n0 for a name"
    return pair (num 0) (num (<- subscript w))
  | .group [.atom "lam",x] => do return pair (num 2) (<- expr x)
  | .group [.atom "app",s,f,x] => do return node 1 [<- sort s, <- expr f] (<- expr x)
  | _ => throw "expected a typed term"

-- Recursive calls can occur in positive bodies only. The R decoder
-- validates every formal argument, including references to sibling slots.
def body : Arg -> Result W
  | .group [.atom "call",s,i,x] => do return node 0 [<- sort s,num (<- i.nat)] (<- expr x)
  | .group [.atom "test",s,p,x] => do return node 1 [<- sort s,num (<- p.nat)] (<- expr x)
  | .group [.atom "eq",s,x,y] => do return node 2 [<- sort s,<- expr x] (<- expr y)
  | .group [.atom "guard",s,p,x,q] => do
    return node 3 [<- sort s,num (<- p.nat),<- expr x] (<- body q)
  | .group [.atom "nabla",q] => do return pair (num 8) (<- body q)
  | .group [.atom k,s,b] => do
    require (k == "all" || k == "ex") "unknown positive binder"
    return node (if k == "all" then 6 else 7) [<- sort s] (<- body b)
  | .group [l,.atom k,r] => do
    require (k == "and" || k == "or") "only positive recursion is supported"
    return node (if k == "and" then 4 else 5) [<- body l] (<- body r)
  | _ => throw "expected a positive equation"

def block (types eqs : Arg) : Result (Prod W W) := do
  let ts <- types.items
  let ds <- eqs.items
  require (!ts.isEmpty && ts.length == ds.length) "one equation per slot is required"
  return (vec (<- ts.mapM sort),vec (<- ds.mapM body))

def form : Arg -> Result W
  | .atom "bottom" => pure (num 0)
  | .atom a => do return node 1 [num 0,num (<- atomId a)] (pair (num 0) (num 0))
  | .group [.atom "rel",s,p,x] => do return node 1 [<- sort s,num (<- p.nat)] (<- expr x)
  | .group [.atom "eq",s,x,y] => do return node 2 [<- sort s,<- expr x] (<- expr y)
  | .group [.atom "fresh",s,x,y] => do return node 3 [<- sort s,<- expr x] (<- expr y)
  | .group [.atom "nabla",x] => do return pair (num 9) (<- form x)
  | .group [.atom k,ts,ds,i,x] => do
    require (k == "mu" || k == "nu") "expected mu or nu"
    let (types,eqs) <- block ts ds
    let a <- parameter (<- ts.items) (<- i.nat)
    return node 10 [types,num (if k == "mu" then 0 else 1),eqs,<- sort a,num (<- i.nat)] (<- expr x)
  | .group [l,.atom "and",r] => do return node 4 [<- form l] (<- form r)
  | .group [l,.atom "or",r] => do return node 5 [<- form l] (<- form r)
  | .group [l,.atom "->",r] => do return node 6 [<- form l] (<- form r)
  | .group [.atom k,s,b] => do
    require (k == "all" || k == "ex") "expected all or ex"
    return node (if k == "all" then 7 else 8) [<- sort s] (<- form b)
  | _ => throw "expected an R formula"

def principle (co : Bool) (ts ds inv : Arg) : Result Principle := do
  let (types,eqs) <- block ts ds
  let z := node (if co then 4 else 3) [types,eqs] (vec (<- (<- inv.items).mapM form))
  need (Wire.getPrinciple z) "invalid block or invariant family"

def start (m : String) (scope hyps : List Arg) (goal : Arg) : Result Claim := do
  let conclusion <- match goal with
    | .group [.atom k,ts,ds,inv] => do
      if k == "induction" || k == "coinduction" then
        let .imp _ c := (<- principle (k == "coinduction") ts ds inv).law | throw "invalid principle"
        pure (Wire.formula c)
      else form goal
    | _ => form goal
  let z := fields [num (<- mode m),vec (<- scope.mapM sort),vec (<- hyps.mapM form)] conclusion
  need (Wire.getClaim z) "ill-typed R claim, variable out of scope or invalid mutual block"

end Prover.R
