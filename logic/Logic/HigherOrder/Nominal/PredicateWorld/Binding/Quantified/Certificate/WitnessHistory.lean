import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessFormula

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
variable {S : Signature} {N : List (Ty S.arity)}

/-- Maps can have hidden intermediate worlds. Check both endpoints,
    including the declaration order, before returning the map. -/
def fitMap {G H J K} (g : Scoped.History S N G) (h : Scoped.History S N H)
    (j : Scoped.History S N J) (k : Scoped.History S N K)
    (m : g.Map h) : Option (j.Map k) :=
  align (I := Prod (Sigma (Scoped.History S N)) (Sigma (Scoped.History S N)))
    (F := fun x => x.1.2.Map x.2.2) (.mk (.mk G g) (.mk H h)) (.mk (.mk J j) (.mk K k)) m

def putMap {G H} {g : Scoped.History S N G} {h : Scoped.History S N H} : g.Map h -> Code
  | .id (G := G) g => .pair (.nat 0) (.pair (put G) (put g))
  | .assignVar (G := G) (H := H) (s := s) (g := g) (h := h) x m =>
    .pair (.nat 1) (.pair (put G) (.pair (put H) (.pair (put g) (.pair (put h)
      (.pair (put s) (.pair (put x) (putMap m)))))))
  | .dropOrdinary (G := G) s g => .pair (.nat 2) (.pair (put G) (.pair (put g) (put s)))
  | .dropFresh (G := G) s _ g => .pair (.nat 3) (.pair (put G) (.pair (put g) (put s)))
  | .liftOrdinary (G := G) (H := H) (g := g) (h := h) s m =>
    .pair (.nat 4) (.pair (put G) (.pair (put H) (.pair (put g) (.pair (put h) (.pair (put s) (putMap m))))))
  | .liftFresh (G := G) (H := H) (g := g) (h := h) s _ m =>
    .pair (.nat 5) (.pair (put G) (.pair (put H) (.pair (put g) (.pair (put h) (.pair (put s) (putMap m))))))
  | .comp (G := G) (H := H) (K := K) (g := g) (h := h) (k := k) m n =>
    .pair (.nat 6) (.pair (put G) (.pair (put H) (.pair (put g) (.pair (put h)
      (.pair (put K) (.pair (put k) (.pair (putMap m) (putMap n))))))))

def getMap {J K} (src : Scoped.History S N J) (dst : Scoped.History S N K) :
    Code -> Option (src.Map dst)
  | .pair (.nat 0) (.pair zG zg) => do
    let G <- get (X := List (Ty S.arity)) zG
    let g <- get (X := Scoped.History S N G) zg
    fitMap g g src dst (.id g)
  | .pair (.nat 1) (.pair zG (.pair zH (.pair zg (.pair zh (.pair zs (.pair zx zm)))))) => do
    let G <- get (X := List (Ty S.arity)) zG
    let H <- get (X := List (Ty S.arity)) zH
    let g <- get (X := Scoped.History S N G) zg
    let h <- get (X := Scoped.History S N H) zh
    let s <- get (X := Ty S.arity) zs
    let x <- get (X := Term S H s) zx
    let m <- getMap g h zm
    fitMap (.ordinary s g) h src dst (.assignVar x m)
  | .pair (.nat 2) (.pair zG (.pair zg zs)) => do
    let G <- get (X := List (Ty S.arity)) zG
    let g <- get (X := Scoped.History S N G) zg
    let s <- get (X := Ty S.arity) zs
    fitMap g (.ordinary s g) src dst (.dropOrdinary s g)
  | .pair (.nat 3) (.pair zG (.pair zg zs)) => do
    let G <- get (X := List (Ty S.arity)) zG
    let g <- get (X := Scoped.History S N G) zg
    let s <- get (X := Ty S.arity) zs
    let allowed <- permission s N
    fitMap g (.fresh s allowed.down g) src dst (.dropFresh s allowed.down g)
  | .pair (.nat 4) (.pair zG (.pair zH (.pair zg (.pair zh (.pair zs zm))))) => do
    let G <- get (X := List (Ty S.arity)) zG
    let H <- get (X := List (Ty S.arity)) zH
    let g <- get (X := Scoped.History S N G) zg
    let h <- get (X := Scoped.History S N H) zh
    let s <- get (X := Ty S.arity) zs
    let m <- getMap g h zm
    fitMap (.ordinary s g) (.ordinary s h) src dst (.liftOrdinary s m)
  | .pair (.nat 5) (.pair zG (.pair zH (.pair zg (.pair zh (.pair zs zm))))) => do
    let G <- get (X := List (Ty S.arity)) zG
    let H <- get (X := List (Ty S.arity)) zH
    let g <- get (X := Scoped.History S N G) zg
    let h <- get (X := Scoped.History S N H) zh
    let s <- get (X := Ty S.arity) zs
    let allowed <- permission s N
    let m <- getMap g h zm
    fitMap (.fresh s allowed.down g) (.fresh s allowed.down h) src dst (.liftFresh s allowed.down m)
  | .pair (.nat 6) (.pair zG (.pair zH (.pair zg (.pair zh (.pair zK (.pair zk (.pair zm zn))))))) => do
    let G <- get (X := List (Ty S.arity)) zG
    let H <- get (X := List (Ty S.arity)) zH
    let g <- get (X := Scoped.History S N G) zg
    let h <- get (X := Scoped.History S N H) zh
    let K <- get (X := List (Ty S.arity)) zK
    let k <- get (X := Scoped.History S N K) zk
    let m <- getMap g h zm
    let n <- getMap h k zn
    fitMap g k src dst (.comp m n)
  | _ => none

instance {G H} {g : Scoped.History S N G} {h : Scoped.History S N H} : Codec (g.Map h) where
  put := putMap
  get := getMap g h
  roundTrip m := by
    induction m <;> simp [putMap, getMap, roundTrip, permissionOfMem, fitMap, aligned, *]

def putApart {G s t} {g : Scoped.History S N G} {allowed : List.Mem s N}
    {n : Term S G s} {v : Term S G t} : ApartTree g allowed n v -> Code
  | .newest (G := H) _ h x => .pair (.nat 0) (.pair (put H) (.pair (put h) (put x)))
  | .transport (G := H) (g := h) (name := a) (value := b) m p =>
    .pair (.nat 1) (.pair (put H) (.pair (put h) (.pair (put a) (.pair (put b) (.pair (put m) (putApart p))))))

def fitApart {G H s t} {allowed : List.Mem s N} {g : Scoped.History S N G} {h : Scoped.History S N H}
    {a : Term S G s} {b : Term S G t} {x : Term S H s} {y : Term S H t}
    (p : ApartTree g allowed a b) : Option (ApartTree h allowed x y) :=
  align (I := Sigma fun J => Prod (Scoped.History S N J) (Prod (Term S J s) (Term S J t)))
    (F := fun w => ApartTree w.2.1 allowed w.2.2.1 w.2.2.2)
    (.mk G (g, a, b)) (.mk H (h, x, y)) p

def getApart {G s t} (g : Scoped.History S N G) (allowed : List.Mem s N)
    (n : Term S G s) (v : Term S G t) : Code -> Option (ApartTree g allowed n v)
  | .pair (.nat 0) (.pair zH (.pair zh zx)) => do
    let H <- get zH
    let h : Scoped.History S N H <- get zh
    let x : Term S H t <- get zx
    fitApart (.newest allowed h x)
  | .pair (.nat 1) (.pair zH (.pair zh (.pair za (.pair zb (.pair zm zp))))) => do
    let H <- get zH
    let h : Scoped.History S N H <- get zh
    let a : Term S H s <- get za
    let b : Term S H t <- get zb
    let m : h.Map g <- get zm
    fitApart (.transport m (<- getApart h allowed a b zp))
  | _ => none

instance {G s t} {g : Scoped.History S N G} {allowed : List.Mem s N}
    {n : Term S G s} {v : Term S G t} : Codec (ApartTree g allowed n v) where
  put := putApart
  get := getApart g allowed n v
  roundTrip p := by
    induction p <;> simp [putApart, getApart, roundTrip, fitApart, aligned, *]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
