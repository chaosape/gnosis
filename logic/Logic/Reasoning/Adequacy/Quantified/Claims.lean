import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessTree

/-! Serialize a complete expected quantified claim at a fixed signature.
Signature tables can be infinite, so the caller supplies them separately.
The history records the interleaving of all three kinds of declaration. -/

namespace Logic.Reasoning.Adequacy.Quantified

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

variable {S : Logic.HigherOrder.Signature} {N : List (Ty S.arity)}
  {P : List (List (Ty S.arity))} {G : List (Ty S.arity)}

def fit {P' G'} (P : List (List (Ty S.arity))) (G : List (Ty S.arity))
    (h : History S N P' G') : Option (History S N P G) := do
  let k <- align (F := fun p => History S N p G') P' P h
  align (F := History S N P) G' G k

def putMixed {P G} : History S N P G -> Code
  | .empty => .nat 0
  | .ordinary (G := g) s h => .pair (.nat 1) (.pair (put g) (.pair (put s) (putMixed h)))
  | .fresh (G := g) s _ h => .pair (.nat 2) (.pair (put g) (.pair (put s) (putMixed h)))
  | .predicate (P := p) k h => .pair (.nat 3) (.pair (put p) (.pair (put k) (putMixed h)))

def getMixed (S : Logic.HigherOrder.Signature) (N : List (Ty S.arity))
    (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) :
    Code -> Option (History S N P G)
  | .nat 0 => fit P G .empty
  | .pair (.nat 1) (.pair zg (.pair zs zh)) => do
    let g <- get (X := List (Ty S.arity)) zg
    let s <- get (X := Ty S.arity) zs
    let h <- getMixed S N P g zh
    fit P G (.ordinary s h)
  | .pair (.nat 2) (.pair zg (.pair zs zh)) => do
    let g <- get (X := List (Ty S.arity)) zg
    let s <- get (X := Ty S.arity) zs
    let allowed <- permission s N
    let h <- getMixed S N P g zh
    fit P G (.fresh s allowed.down h)
  | .pair (.nat 3) (.pair zp (.pair zk zh)) => do
    let p <- get (X := List (List (Ty S.arity))) zp
    let k <- get (X := List (Ty S.arity)) zk
    let h <- getMixed S N p G zh
    fit P G (.predicate k h)
  | _ => none

theorem mixedRoundTrip (h : History S N P G) : getMixed S N P G (putMixed h) = some h := by
  induction h <;> simp [putMixed, getMixed, fit, aligned, roundTrip, permissionOfMem, *]

instance : Codec (History S N P G) where
  put := putMixed
  get := getMixed S N P G
  roundTrip := mixedRoundTrip

structure Claim (S : Logic.HigherOrder.Signature) where
  nominal : List (Ty S.arity)
  mode : Logic.Mode
  predicates : List (List (Ty S.arity))
  terms : List (Ty S.arity)
  history : History S nominal predicates terms
  assumptions : Binding.Quantified.Context S nominal predicates terms
  goal : Binding.Formula S nominal predicates terms

def putMode : Logic.Mode -> Code
  | .free => .nat 0
  | .full => .nat 1

def getMode : Code -> Option Logic.Mode
  | .nat 0 => some .free
  | .nat 1 => some .full
  | _ => none

def putClaim (c : Claim S) : Code :=
  .pair (put c.nominal) (.pair (putMode c.mode) (.pair (put c.predicates) (.pair (put c.terms)
    (.pair (put c.history) (.pair (put c.assumptions) (put c.goal))))))

def getClaim (S : Logic.HigherOrder.Signature) : Code -> Option (Claim S)
  | .pair zn (.pair zm (.pair zp (.pair zg (.pair zh (.pair za zc))))) => do
    let n <- get (X := List (Ty S.arity)) zn
    let m <- getMode zm
    let p <- get (X := List (List (Ty S.arity))) zp
    let g <- get (X := List (Ty S.arity)) zg
    let h <- get (X := History S n p g) zh
    let a <- get (X := Binding.Quantified.Context S n p g) za
    let c <- get (X := Binding.Formula S n p g) zc
    return .mk n m p g h a c
  | _ => none

theorem claimRoundTrip (c : Claim S) : getClaim S (putClaim c) = some c := by
  cases c; rename_i n m p g h a b
  cases m <;> simp [putClaim, getClaim, putMode, getMode, roundTrip]

instance : Codec (Claim S) where
  put := putClaim
  get := getClaim S
  roundTrip := claimRoundTrip

end Logic.Reasoning.Adequacy.Quantified
