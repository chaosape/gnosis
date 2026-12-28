import Prover.Input

/-! ASCII inputs for quantified SL tactics. Variable v0 and predicate
P0 always denote the nearest binder in the respective scope. -/
namespace Prover.Linear
open Logic.Reasoning.Adequacy.Quantified
open Logic.HigherOrder Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open File

variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}

def raw {X : Type} [Codec X] (x : X) : W := toRaw (put x)

def typed (X : Type) [Codec X] (w : W) (detail : String) : Result X := do
  let x <- need (get (X := X) (fromRaw w)) detail
  require (raw x == w) detail
  return x

partial def typ (scheme : Bool) : Arg -> Result W
  | .atom s => do
    if scheme && s.startsWith "$" then return pair (num 0) (num (<- subscript s))
    return num (<- decimal s)
  | .group [x, .atom "->", y] => do
    return node (if scheme then 1 else 0) [<- typ scheme x] (<- typ scheme y)
  | .group (.atom s :: args) => do
    require (s.startsWith "T") "use (T0 ...) for type constructors"
    let k <- subscript s
    return pair (num (k + if scheme then 2 else 1)) (vec (<- args.mapM (typ scheme)))
  | _ => throw "expected a type"

def parseTy (a : Nat -> Nat) (x : Arg) : Result (Ty a) := do
  typed _ (<- typ false x) "wrong constructor arity or type"

def parseTys (a : Nat -> Nat) (x : Arg) : Result (List (Ty a)) := do
  (<- x.items).mapM (parseTy a)

def empty : Presentation := .mk [] []

def presentation (args : List Arg) : Result Presentation := do
  let mut arities := []
  let mut defs : List (Prod Nat W) := []
  let mut supplied := false
  for x in args do
    match x with
    | .group (.atom "types" :: xs) =>
      require (!supplied) "two constructor tables"
      arities <- xs.mapM Arg.nat
      supplied := true
    | .group [.atom "const", n, body] =>
      defs := (<- n.nat, <- typ true body) :: defs
    | _ => pure ()
  let constants <- defs.reverse.mapM fun (n, body) =>
    typed (Scheme (arity arities)) (pair (num n) body) "ill-formed type scheme"
  return .mk arities constants

abbrev TypedTerm (S : Signature) (G : List (Ty S.arity)) :=
  Sigma (fun a => Term S G a)

def constant (S : Signature) (G : List (Ty S.arity)) (c : Nat) (ts : List Arg) :
    Result (TypedTerm S G) := do
  let types <- ts.mapM (parseTy S.arity)
  let f <- typed (Fin (S.parameters c) -> Ty S.arity) (raw types)
    "wrong number of constant type arguments"
  return Sigma.mk _ (.const c f)

partial def term (S : Signature) (G : List (Ty S.arity)) : Arg -> Result (TypedTerm S G)
  | .atom w => do
    if w.startsWith "c" then return <- constant S G (<- subscript w) []
    require (w.startsWith "v") "use v0 for a variable or c0 for a constant"
    let i <- subscript w
    let s <- parameter G i
    return Sigma.mk s (.var (<- typed (Var G s) (pos i) "escaped variable"))
  | .group [.atom "lam", a, body] => do
    let s <- parseTy S.arity a
    let Sigma.mk t x <- term S (s :: G) body
    return Sigma.mk (.arrow s t) (.lam x)
  | .group [.atom "app", f, x] => do
    match <- term S G f with
    | Sigma.mk (.arrow a b) fn =>
      let Sigma.mk _ arg <- term S G x
      let u <- typed (Term S G a) (raw arg) "wrong argument type"
      return Sigma.mk b (.app fn u)
    | _ => throw "application of a non-function"
  | .group (.atom c :: ts) => do
    require (c.startsWith "c") "expected (c0 TYPES...), (lam TYPE TERM), or (app F X)"
    constant S G (<- subscript c) ts
  | _ => throw "expected a term"

def witness (S : Signature) (G : List (Ty S.arity)) (a : Ty S.arity) (x : Arg) :
    Result (Term S G a) := do
  let Sigma.mk _ t <- term S G x
  typed _ (raw t) "wrong witness type"

def op : String -> Option Nat
  | "**" => some 2
  | "-o" => some 3
  | "&" => some 4
  | "+" => some 5
  | _ => none

def infixForm (xs : List Arg) : Option (Prod Nat (Prod Arg Arg)) := do
  let [x, .atom s, y] := xs | none
  let n <- op s
  return (n, x, y)

def call (S : Signature) (P : List (List (Ty S.arity))) (G : List (Ty S.arity))
    (name : String) (xs : List Arg) : Result W := do
  let terms <- xs.mapM (term S G)
  let ts := terms.map fun x => raw x.fst
  let args := vec (terms.map fun x => raw x.snd)
  if name.startsWith "P" then
    let i <- subscript name
    let shape <- parameter P i
    require (raw shape == vec ts) "predicate arguments have the wrong types"
    return node 1 [raw shape, pos i] args
  let p <- atomId name
  return pair (num 0) (node 0 [node p [num xs.length] (vec ts)] args)

partial def form (S : Signature) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) :
    Arg -> Result W
  | .atom "one" => return pair (num 0) (num 11)
  | .atom "top" => return pair (num 0) (num 12)
  | .atom "zero" => return pair (num 0) (num 13)
  | .atom w => do
    if w.startsWith "!" then
      let name := (w.drop 1).toString
      require (!name.isEmpty) "write (! FORMULA)"
      return pair (num 6) (<- form S P G (.atom name))
    call S P G w []
  | .group xs => do
    if let some (tag, x, y) := infixForm xs then
      return node tag [<- form S P G x] (<- form S P G y)
    match xs with
    | [.atom "!", x] => return pair (num 6) (<- form S P G x)
    | [.atom k, t, x] =>
      if ["all", "ex", "nabla"].contains k then
        let s <- parseTy S.arity t
        let n := if k == "all" then 7 else if k == "ex" then 8 else 9
        return node n [raw s] (<- form S P (s :: G) x)
      if k == "allP" || k == "exP" then
        let shape <- parseTys S.arity t
        return node (if k == "allP" then 10 else 11) [raw shape] (<- form S (shape :: P) G x)
      if k == "=" || k == "fresh" then
        let Sigma.mk a u <- term S G t
        let Sigma.mk b v <- term S G x
        if k == "=" then
          require (raw a == raw b) "equality requires matching types"
          return pair (num 0) (node 1 [raw a, raw u] (raw v))
        return pair (num 0) (node 2 [raw a, raw b, raw u] (raw v))
      call S P G k [t,x]
    | .atom k :: args => call S P G k args
    | _ => throw "expected (A ** B), (! A), (all TYPE A), or a predicate"

def formula (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity)))
    (G : List (Ty S.arity)) (x : Arg) : Result (Binding.Formula S N P G) := do
  typed _ (<- form S P G x) "ill-formed formula or unpermitted nominal sort"

def start (m : String) (env ctx : List Arg) (c : Arg) : Result Expected := do
  let p <- presentation env
  let S := p.signature
  let mut n := []
  let mut g := []
  let mut labels := []
  let mut h := num 0
  for entry in env do
    match entry with
    | .group (.atom "types" :: _) | .group [.atom "const", _, _] => pure ()
    | .group [.atom "pred", args] =>
      let k <- parseTys S.arity args
      h := node 3 [vec labels, raw k] h
      labels := raw k :: labels
    | .group [.atom k, t] =>
      require (["var","fresh","name"].contains k) "unknown declaration"
      let a := raw (<- parseTy S.arity t)
      if k != "var" && !n.contains a then n := a :: n
      if k != "name" then
        h := node (if k == "var" then 1 else 2) [vec g, a] h
        g := a :: g
    | _ => throw "expected (name T), (fresh T), (var T), (pred [T ...]), (types ...), or (const N T)"
  let P <- typed (List (List (Ty S.arity))) (vec labels) "invalid predicate context"
  let G <- typed (List (Ty S.arity)) (vec g) "invalid term context"
  let xs <- ctx.mapM (form S P G)
  let goal <- form S P G c
  let z := fields [vec n, num (<- mode m), vec labels, vec g, h, vec xs] goal
  let a <- typed (Claim S) z "invalid scope, nominal permission, or claim"
  return .mk p a

end Prover.Linear
