import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessFacts

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Keep the supplied mixed history fixed. Every rule reconstructs its
    own conclusion. Check both indices before returning any certificate. -/
def fitTree {m P G} {h : History S N P G} {g c} (target : Context S N P G)
    (goal : Formula S N P G) (p : Tree m h g c) : Option (Tree m h target goal) :=
  align (F := fun i : Prod (Context S N P G) (Formula S N P G) => Tree m h i.1 i.2)
    (g, c) (target, goal) p

set_option maxHeartbeats 2400000 in
def putTree {m P G} {h : History S N P G} {g c} : Tree m h g c -> Code
  | .oneR => .nat 0
  | .id (A := a) => .pair (.nat 1) (put a)
  | .exchange (Gamma := g) (Delta := d) (C := c) e p =>
    .pair (.nat 2) (.pair (put g) (.pair (put d) (.pair (put c) (.pair (put e) (putTree p)))))
  | .oneL (Gamma := g) (C := c) p => .pair (.nat 3) (.pair (put g) (.pair (put c) (putTree p)))
  | .tensorR (Gamma := g) (Delta := d) (A := a) (B := b) p q =>
    .pair (.nat 4) (.pair (put g) (.pair (put d) (.pair (put a) (.pair (put b)
      (.pair (putTree p) (putTree q))))))
  | .tensorL (Gamma := g) (A := a) (B := b) (C := c) p =>
    .pair (.nat 5) (.pair (put g) (.pair (put a) (.pair (put b) (.pair (put c) (putTree p)))))
  | .lolliR (Gamma := g) (A := a) (B := b) p =>
    .pair (.nat 6) (.pair (put g) (.pair (put a) (.pair (put b) (putTree p))))
  | .lolliL (Gamma := g) (Delta := d) (A := a) (B := b) (C := c) p q =>
    .pair (.nat 7) (.pair (put g) (.pair (put d) (.pair (put a) (.pair (put b)
      (.pair (put c) (.pair (putTree p) (putTree q)))))))
  | .withR (Gamma := g) (A := a) (B := b) p q =>
    .pair (.nat 8) (.pair (put g) (.pair (put a) (.pair (put b) (.pair (putTree p) (putTree q)))))
  | .withL1 (Gamma := g) (A := a) (B := b) (C := c) p =>
    .pair (.nat 9) (.pair (put g) (.pair (put a) (.pair (put b) (.pair (put c) (putTree p)))))
  | .withL2 (Gamma := g) (A := a) (B := b) (C := c) p =>
    .pair (.nat 10) (.pair (put g) (.pair (put a) (.pair (put b) (.pair (put c) (putTree p)))))
  | .plusR1 (Gamma := g) (A := a) (B := b) p =>
    .pair (.nat 11) (.pair (put g) (.pair (put a) (.pair (put b) (putTree p))))
  | .plusR2 (Gamma := g) (A := a) (B := b) p =>
    .pair (.nat 12) (.pair (put g) (.pair (put a) (.pair (put b) (putTree p))))
  | .plusL (Gamma := g) (A := a) (B := b) (C := c) p q =>
    .pair (.nat 13) (.pair (put g) (.pair (put a) (.pair (put b)
      (.pair (put c) (.pair (putTree p) (putTree q))))))
  | .topR (Gamma := g) => .pair (.nat 14) (put g)
  | .zeroL (Gamma := g) (C := c) => .pair (.nat 15) (.pair (put g) (put c))
  | .promote (Gamma := g) (A := a) p => .pair (.nat 16) (.pair (put g) (.pair (put a) (putTree p)))
  | .derelict (Gamma := g) (A := a) (C := c) p =>
    .pair (.nat 17) (.pair (put g) (.pair (put a) (.pair (put c) (putTree p))))
  | .weaken (Gamma := g) (A := a) (C := c) p =>
    .pair (.nat 18) (.pair (put g) (.pair (put a) (.pair (put c) (putTree p))))
  | .contract (Gamma := g) (A := a) (C := c) p =>
    .pair (.nat 19) (.pair (put g) (.pair (put a) (.pair (put c) (putTree p))))
  | .allR (s := s) (g := g) (a := A) p =>
    .pair (.nat 20) (.pair (put s) (.pair (put g) (.pair (put A) (putTree p))))
  | .allL (s := s) (g := g) (a := A) (c := c) x p =>
    .pair (.nat 21) (.pair (put s) (.pair (put g) (.pair (put A) (.pair (put c) (.pair (put x) (putTree p))))))
  | .exR (s := s) (g := g) (a := A) x p =>
    .pair (.nat 22) (.pair (put s) (.pair (put g) (.pair (put A) (.pair (put x) (putTree p)))))
  | .exL (s := s) (g := g) (a := A) (c := c) p =>
    .pair (.nat 23) (.pair (put s) (.pair (put g) (.pair (put A) (.pair (put c) (putTree p)))))
  | .allPredR (K := K) (g := g) (a := B) p =>
    .pair (.nat 24) (.pair (put K) (.pair (put g) (.pair (put B) (putTree p))))
  | .allPredL (K := K) (g := g) (a := B) (c := c) value p =>
    .pair (.nat 25) (.pair (put K) (.pair (put g) (.pair (put B)
      (.pair (put c) (.pair (put value) (putTree p))))))
  | .exPredR (K := K) (g := g) (a := B) value p =>
    .pair (.nat 26) (.pair (put K) (.pair (put g) (.pair (put B) (.pair (put value) (putTree p)))))
  | .exPredL (K := K) (g := g) (a := B) (c := c) p =>
    .pair (.nat 27) (.pair (put K) (.pair (put g) (.pair (put B) (.pair (put c) (putTree p)))))
  | .blockR (s := s) (bodies := bodies) (g := g) (b := D) p =>
    .pair (.nat 28) (.pair (put s) (.pair (put bodies) (.pair (put g) (.pair (put D) (putTree p)))))
  | .blockL (s := s) (bodies := bodies) (g := g) (c := c) p =>
    .pair (.nat 29) (.pair (put s) (.pair (put bodies) (.pair (put g) (.pair (put c) (putTree p)))))
  | .cut (g := g) (d := d) (a := a) (c := c) p q =>
    .pair (.nat 30) (.pair (put g) (.pair (put d) (.pair (put a)
      (.pair (put c) (.pair (putTree p) (putTree q))))))
  | .factR (g := g) (f := f) e p => .pair (.nat 31) (.pair (put g) (.pair (put f) (.pair (put e) (putTree p))))
  | .factL (g := g) (c := c) f p => .pair (.nat 32) (.pair (put g) (.pair (put c) (.pair (put f) (putTree p))))
  | .contractFact (g := g) (c := c) f p =>
    .pair (.nat 33) (.pair (put g) (.pair (put c) (.pair (put f) (putTree p))))
  | .facts (fs := fs) (f := f) e => .pair (.nat 34) (.pair (put fs) (.pair (put f) (put e)))
  | .absurdFacts (fs := fs) (g := g) (c := c) e =>
    .pair (.nat 35) (.pair (put fs) (.pair (put g) (.pair (put c) (put e))))
  | .rewrite (fs := fs) (g := g) (a := a) (b := b) e p =>
    .pair (.nat 36) (.pair (put fs) (.pair (put g) (.pair (put a) (.pair (put b) (.pair (put e) (putTree p))))))

set_option maxHeartbeats 4800000 in
def getTree (m : Mode) {P G} (h : History S N P G) (target : Context S N P G)
    (goal : Formula S N P G) : Code -> Option (Tree m h target goal)
  | .nat 0 => fitTree target goal (.oneR)
  | .pair (.nat 1) za => do
    let a <- get (X := Formula S N P G) za
    fitTree target goal (.id (A := a))
  | .pair (.nat 2) (.pair zg (.pair zd (.pair zc (.pair ze zp)))) => do
    let g <- get (X := Context S N P G) zg
    let d <- get (X := Context S N P G) zd
    let c <- get (X := Formula S N P G) zc
    let e <- get (X := Permutation g d) ze
    let p <- getTree m h g c zp
    fitTree target goal (.exchange (Gamma := g) (Delta := d) (C := c) e p)
  | .pair (.nat 3) (.pair zg (.pair zc zp)) => do
    let g <- get (X := Context S N P G) zg
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h g c zp
    fitTree target goal (.oneL (Gamma := g) (C := c) p)
  | .pair (.nat 4) (.pair zg (.pair zd (.pair za (.pair zb (.pair zp zq))))) => do
    let g <- get (X := Context S N P G) zg
    let d <- get (X := Context S N P G) zd
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let p <- getTree m h g a zp
    let q <- getTree m h d b zq
    fitTree target goal (.tensorR (Gamma := g) (Delta := d) (A := a) (B := b) p q)
  | .pair (.nat 5) (.pair zg (.pair za (.pair zb (.pair zc zp)))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h (a :: b :: g) c zp
    fitTree target goal (.tensorL (Gamma := g) (A := a) (B := b) (C := c) p)
  | .pair (.nat 6) (.pair zg (.pair za (.pair zb zp))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let p <- getTree m h (a :: g) b zp
    fitTree target goal (.lolliR (Gamma := g) (A := a) (B := b) p)
  | .pair (.nat 7) (.pair zg (.pair zd (.pair za (.pair zb (.pair zc (.pair zp zq)))))) => do
    let g <- get (X := Context S N P G) zg
    let d <- get (X := Context S N P G) zd
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h g a zp
    let q <- getTree m h (b :: d) c zq
    fitTree target goal (.lolliL (Gamma := g) (Delta := d) (A := a) (B := b) (C := c) p q)
  | .pair (.nat 8) (.pair zg (.pair za (.pair zb (.pair zp zq)))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let p <- getTree m h g a zp
    let q <- getTree m h g b zq
    fitTree target goal (.withR (Gamma := g) (A := a) (B := b) p q)
  | .pair (.nat 9) (.pair zg (.pair za (.pair zb (.pair zc zp)))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h (a :: g) c zp
    fitTree target goal (.withL1 (Gamma := g) (A := a) (B := b) (C := c) p)
  | .pair (.nat 10) (.pair zg (.pair za (.pair zb (.pair zc zp)))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h (b :: g) c zp
    fitTree target goal (.withL2 (Gamma := g) (A := a) (B := b) (C := c) p)
  | .pair (.nat 11) (.pair zg (.pair za (.pair zb zp))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let p <- getTree m h g a zp
    fitTree target goal (.plusR1 (Gamma := g) (A := a) (B := b) p)
  | .pair (.nat 12) (.pair zg (.pair za (.pair zb zp))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let p <- getTree m h g b zp
    fitTree target goal (.plusR2 (Gamma := g) (A := a) (B := b) p)
  | .pair (.nat 13) (.pair zg (.pair za (.pair zb (.pair zc (.pair zp zq))))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h (a :: g) c zp
    let q <- getTree m h (b :: g) c zq
    fitTree target goal (.plusL (Gamma := g) (A := a) (B := b) (C := c) p q)
  | .pair (.nat 14) zg => do
    let g <- get (X := Context S N P G) zg
    fitTree target goal (.topR (Gamma := g))
  | .pair (.nat 15) (.pair zg zc) => do
    let g <- get (X := Context S N P G) zg
    let c <- get (X := Formula S N P G) zc
    fitTree target goal (.zeroL (Gamma := g) (C := c))
  | .pair (.nat 16) (.pair zg (.pair za zp)) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let p <- getTree m h g a zp
    fitTree target goal (.promote (Gamma := g) (A := a) p)
  | .pair (.nat 17) (.pair zg (.pair za (.pair zc zp))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h (a :: g) c zp
    fitTree target goal (.derelict (Gamma := g) (A := a) (C := c) p)
  | .pair (.nat 18) (.pair zg (.pair za (.pair zc zp))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h g c zp
    fitTree target goal (.weaken (Gamma := g) (A := a) (C := c) p)
  | .pair (.nat 19) (.pair zg (.pair za (.pair zc zp))) => do
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h (.bang a :: .bang a :: g) c zp
    fitTree target goal (.contract (Gamma := g) (A := a) (C := c) p)
  | .pair (.nat 20) (.pair zs (.pair zg (.pair zA zp))) => do
    let s <- get (X := Ty S.arity) zs
    let g <- get (X := Context S N P G) zg
    let A <- get (X := Formula S N P (s :: G)) zA
    let p <- getTree m (.ordinary s h) (weakenTerm s g) A zp
    fitTree target goal (.allR (s := s) (g := g) (a := A) p)
  | .pair (.nat 21) (.pair zs (.pair zg (.pair zA (.pair zc (.pair zx zp))))) => do
    let s <- get (X := Ty S.arity) zs
    let g <- get (X := Context S N P G) zg
    let A <- get (X := Formula S N P (s :: G)) zA
    let c <- get (X := Formula S N P G) zc
    let x <- get (X := Term S G s) zx
    let p <- getTree m h (A.instantiateTerm x :: g) c zp
    fitTree target goal (.allL (s := s) (g := g) (a := A) (c := c) x p)
  | .pair (.nat 22) (.pair zs (.pair zg (.pair zA (.pair zx zp)))) => do
    let s <- get (X := Ty S.arity) zs
    let g <- get (X := Context S N P G) zg
    let A <- get (X := Formula S N P (s :: G)) zA
    let x <- get (X := Term S G s) zx
    let p <- getTree m h g (A.instantiateTerm x) zp
    fitTree target goal (.exR (s := s) (g := g) (a := A) x p)
  | .pair (.nat 23) (.pair zs (.pair zg (.pair zA (.pair zc zp)))) => do
    let s <- get (X := Ty S.arity) zs
    let g <- get (X := Context S N P G) zg
    let A <- get (X := Formula S N P (s :: G)) zA
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m (.ordinary s h) (A :: weakenTerm s g) (c.substitute (weakeningSubstitution s)) zp
    fitTree target goal (.exL (s := s) (g := g) (a := A) (c := c) p)
  | .pair (.nat 24) (.pair zK (.pair zg (.pair zB zp))) => do
    let K <- get (X := List (Ty S.arity)) zK
    let g <- get (X := Context S N P G) zg
    let B <- get (X := Formula S N (K :: P) G) zB
    let p <- getTree m (.predicate K h) (weakenPredicate K g) B zp
    fitTree target goal (.allPredR (K := K) (g := g) (a := B) p)
  | .pair (.nat 25) (.pair zK (.pair zg (.pair zB (.pair zc (.pair zvalue zp))))) => do
    let K <- get (X := List (Ty S.arity)) zK
    let g <- get (X := Context S N P G) zg
    let B <- get (X := Formula S N (K :: P) G) zB
    let c <- get (X := Formula S N P G) zc
    let value <- get (X := Formula S N P (K ++ G)) zvalue
    let p <- getTree m h (B.instantiatePredicate value :: g) c zp
    fitTree target goal (.allPredL (K := K) (g := g) (a := B) (c := c) value p)
  | .pair (.nat 26) (.pair zK (.pair zg (.pair zB (.pair zvalue zp)))) => do
    let K <- get (X := List (Ty S.arity)) zK
    let g <- get (X := Context S N P G) zg
    let B <- get (X := Formula S N (K :: P) G) zB
    let value <- get (X := Formula S N P (K ++ G)) zvalue
    let p <- getTree m h g (B.instantiatePredicate value) zp
    fitTree target goal (.exPredR (K := K) (g := g) (a := B) value p)
  | .pair (.nat 27) (.pair zK (.pair zg (.pair zB (.pair zc zp)))) => do
    let K <- get (X := List (Ty S.arity)) zK
    let g <- get (X := Context S N P G) zg
    let B <- get (X := Formula S N (K :: P) G) zB
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m (.predicate K h) (B :: weakenPredicate K g) (c.rename (fun i => .there i)) zp
    fitTree target goal (.exPredL (K := K) (g := g) (a := B) (c := c) p)
  | .pair (.nat 28) (.pair zs (.pair zbodies (.pair zg (.pair zD zp)))) => do
    let s <- get (X := Ty S.arity) zs
    let bodies <- get (X := Context S N P (s :: G)) zbodies
    let g <- get (X := Context S N P G) zg
    let D <- get (X := Formula S N P (s :: G)) zD
    let allowed <- permission s N
    let p <- getTree m (.fresh s allowed.down h) (bodies ++ weakenTerm s g) D zp
    fitTree target goal (.blockR (s := s) (bodies := bodies) (g := g) (b := D) (allowed := allowed.down) p)
  | .pair (.nat 29) (.pair zs (.pair zbodies (.pair zg (.pair zc zp)))) => do
    let s <- get (X := Ty S.arity) zs
    let bodies <- get (X := Context S N P (s :: G)) zbodies
    let g <- get (X := Context S N P G) zg
    let c <- get (X := Formula S N P G) zc
    let allowed <- permission s N
    let p <- getTree m (.fresh s allowed.down h) (bodies ++ weakenTerm s g) (c.substitute (weakeningSubstitution s)) zp
    fitTree target goal (.blockL (s := s) (bodies := bodies) (g := g) (c := c) (allowed := allowed.down) p)
  | .pair (.nat 30) (.pair zg (.pair zd (.pair za (.pair zc (.pair zp zq))))) => do
    let g <- get (X := Context S N P G) zg
    let d <- get (X := Context S N P G) zd
    let a <- get (X := Formula S N P G) za
    let c <- get (X := Formula S N P G) zc
    let p <- getTree m h g a zp
    let q <- getTree m h (a :: d) c zq
    fitTree target goal (.cut (g := g) (d := d) (a := a) (c := c) p q)
  | .pair (.nat 31) (.pair zg (.pair zf (.pair ze zp))) => do
    let g <- get (X := Context S N P G) zg
    let f <- get (X := Equational.Fact S N G) zf
    let e <- get (X := FactTree h.terms [] f) ze
    let p <- getTree m h g (.fixed .one) zp
    fitTree target goal (.factR (g := g) (f := f) e p)
  | .pair (.nat 32) (.pair zg (.pair zc (.pair zf zp))) => do
    let g <- get (X := Context S N P G) zg
    let c <- get (X := Formula S N P G) zc
    let f <- get (X := Equational.Fact S N G) zf
    let p <- getTree m h g c zp
    fitTree target goal (.factL (g := g) (c := c) f p)
  | .pair (.nat 33) (.pair zg (.pair zc (.pair zf zp))) => do
    let g <- get (X := Context S N P G) zg
    let c <- get (X := Formula S N P G) zc
    let f <- get (X := Equational.Fact S N G) zf
    let p <- getTree m h (.fact f :: .fact f :: g) c zp
    fitTree target goal (.contractFact (g := g) (c := c) f p)
  | .pair (.nat 34) (.pair zfs (.pair zf ze)) => do
    let fs <- get (X := List (Equational.Fact S N G)) zfs
    let f <- get (X := Equational.Fact S N G) zf
    let e <- get (X := FactTree h.terms fs f) ze
    fitTree target goal (.facts (fs := fs) (f := f) e)
  | .pair (.nat 35) (.pair zfs (.pair zg (.pair zc ze))) => do
    let fs <- get (X := List (Equational.Fact S N G)) zfs
    let g <- get (X := Context S N P G) zg
    let c <- get (X := Formula S N P G) zc
    let e <- get (X := ConflictTree h.terms fs) ze
    fitTree target goal (.absurdFacts (fs := fs) (g := g) (c := c) e)
  | .pair (.nat 36) (.pair zfs (.pair zg (.pair za (.pair zb (.pair ze zp))))) => do
    let fs <- get (X := List (Equational.Fact S N G)) zfs
    let g <- get (X := Context S N P G) zg
    let a <- get (X := Formula S N P G) za
    let b <- get (X := Formula S N P G) zb
    let e <- get (X := InstanceTree h fs a b) ze
    let p <- getTree m h g a zp
    fitTree target goal (.rewrite (fs := fs) (g := g) (a := a) (b := b) e p)
  | _ => none

set_option maxHeartbeats 4800000 in
theorem treeRoundTrip {m P G} {h : History S N P G} {g c} (p : Tree m h g c) :
    getTree m h g c (putTree p) = some p := by
  induction p <;> simp [putTree, getTree, roundTrip, permissionOfMem, fitTree, aligned, *]

instance {m P G} {h : History S N P G} {g c} : Codec (Tree m h g c) where
  put := putTree
  get := getTree m h g c
  roundTrip := treeRoundTrip

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
