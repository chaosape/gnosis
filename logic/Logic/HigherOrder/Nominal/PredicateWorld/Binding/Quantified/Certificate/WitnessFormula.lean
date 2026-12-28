import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessPositive

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- The fixed leaves are encoded in full, even when the proof treats them
    as opaque. This lets exchange and rewriting compare literal indices. -/
def putFormula {P G} : Formula S N P G -> Code
  | .fixed x => .pair (.nat 0) (put x)
  | .pred (K := K) i args =>
    .pair (.nat 1) (.pair (put K) (.pair (put i) (put (X := Substitution S K _) (@args))))
  | .tensor x y => .pair (.nat 2) (.pair (putFormula x) (putFormula y))
  | .lolli x y => .pair (.nat 3) (.pair (putFormula x) (putFormula y))
  | .conj x y => .pair (.nat 4) (.pair (putFormula x) (putFormula y))
  | .plus x y => .pair (.nat 5) (.pair (putFormula x) (putFormula y))
  | .bang x => .pair (.nat 6) (putFormula x)
  | .all s x => .pair (.nat 7) (.pair (put s) (putFormula x))
  | .ex s x => .pair (.nat 8) (.pair (put s) (putFormula x))
  | .nabla s _ x => .pair (.nat 9) (.pair (put s) (putFormula x))
  | .allPred K x => .pair (.nat 10) (.pair (put K) (putFormula x))
  | .exPred K x => .pair (.nat 11) (.pair (put K) (putFormula x))

def getFormula (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity)))
    (G : List (Ty S.arity)) : Code -> Option (Formula S N P G)
  | .pair (.nat 0) zx => do
    let x <- get zx
    some (.fixed x)
  | .pair (.nat 1) (.pair zK (.pair zi zargs)) => do
    let K <- get (X := List (Ty S.arity)) zK
    let i <- get (X := Slot P K) zi
    let args <- get (X := Substitution S K G) zargs
    some (.pred i args)
  | .pair (.nat 2) (.pair zx zy) => do
    let x <- getFormula S N P G zx
    let y <- getFormula S N P G zy
    some (.tensor x y)
  | .pair (.nat 3) (.pair zx zy) => do
    let x <- getFormula S N P G zx
    let y <- getFormula S N P G zy
    some (.lolli x y)
  | .pair (.nat 4) (.pair zx zy) => do
    let x <- getFormula S N P G zx
    let y <- getFormula S N P G zy
    some (.conj x y)
  | .pair (.nat 5) (.pair zx zy) => do
    let x <- getFormula S N P G zx
    let y <- getFormula S N P G zy
    some (.plus x y)
  | .pair (.nat 6) zx => do
    let x <- getFormula S N P G zx
    some (.bang x)
  | .pair (.nat 7) (.pair zs zx) => do
    let s <- get (X := Ty S.arity) zs
    let x <- getFormula S N P (s :: G) zx
    some (.all s x)
  | .pair (.nat 8) (.pair zs zx) => do
    let s <- get (X := Ty S.arity) zs
    let x <- getFormula S N P (s :: G) zx
    some (.ex s x)
  | .pair (.nat 9) (.pair zs zx) => do
    let s <- get (X := Ty S.arity) zs
    let allowed <- permission s N
    let x <- getFormula S N P (s :: G) zx
    some (.nabla s allowed.down x)
  | .pair (.nat 10) (.pair zK zx) => do
    let K <- get (X := List (Ty S.arity)) zK
    let x <- getFormula S N (K :: P) G zx
    some (.allPred K x)
  | .pair (.nat 11) (.pair zK zx) => do
    let K <- get (X := List (Ty S.arity)) zK
    let x <- getFormula S N (K :: P) G zx
    some (.exPred K x)
  | _ => none

instance {P G} : Codec (Formula S N P G) where
  put := putFormula
  get := getFormula S N P G
  roundTrip x := by
    induction x <;> simp [putFormula, getFormula, permissionOfMem, roundTrip, *]

def putFact {G} : Equational.Fact S N G -> Code
  | .equal (s := s) x y => .pair (.nat 0) (.pair (put s) (.pair (put x) (put y)))
  | .fresh (s := s) (t := t) _ x y => .pair (.nat 1) (.pair (put s) (.pair (put t) (.pair (put x) (put y))))

def getFact (S : Signature) (N G : List (Ty S.arity)) : Code -> Option (Equational.Fact S N G)
  | .pair (.nat 0) (.pair zs (.pair zx zy)) => do
    let s <- get (X := Ty S.arity) zs
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G s) zy
    some (.equal x y)
  | .pair (.nat 1) (.pair zs (.pair zt (.pair zx zy))) => do
    let s <- get (X := Ty S.arity) zs
    let t <- get (X := Ty S.arity) zt
    let allowed <- permission s N
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G t) zy
    some (.fresh allowed.down x y)
  | _ => none

instance {G} : Codec (Equational.Fact S N G) where
  put := putFact
  get := getFact S N G
  roundTrip x := by cases x <;> simp [putFact, getFact, permissionOfMem, roundTrip, *]

def putHistory {G} : Scoped.History S N G -> Code
  | .empty => .nat 0
  | .ordinary (G := H) s g => .pair (.nat 1) (.pair (put H) (.pair (put s) (putHistory g)))
  | .fresh (G := H) s _ g => .pair (.nat 2) (.pair (put H) (.pair (put s) (putHistory g)))

def getHistory (S : Signature) (N G : List (Ty S.arity)) : Code -> Option (Scoped.History S N G)
  | .nat 0 => align (F := Scoped.History S N) [] G .empty
  | .pair (.nat 1) (.pair zH (.pair zs zg)) => do
    let H <- get (X := List (Ty S.arity)) zH
    let s <- get (X := Ty S.arity) zs
    let g <- getHistory S N H zg
    align (F := Scoped.History S N) (s :: H) G (.ordinary s g)
  | .pair (.nat 2) (.pair zH (.pair zs zg)) => do
    let H <- get (X := List (Ty S.arity)) zH
    let s <- get (X := Ty S.arity) zs
    let allowed <- permission s N
    let g <- getHistory S N H zg
    align (F := Scoped.History S N) (s :: H) G (.fresh s allowed.down g)
  | _ => none

instance {G} : Codec (Scoped.History S N G) where
  put := putHistory
  get := getHistory S N G
  roundTrip x := by
    induction x <;> simp [putHistory, getHistory, permissionOfMem, roundTrip, aligned, *]

scoped instance {P G} : DecidableEq (Formula S N P G) := equality
scoped instance {G} : DecidableEq (Equational.Fact S N G) := equality
scoped instance {G} : DecidableEq (Scoped.History S N G) := equality

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
