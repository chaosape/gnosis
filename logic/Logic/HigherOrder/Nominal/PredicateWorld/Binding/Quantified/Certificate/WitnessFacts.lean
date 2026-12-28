import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessHistory

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
variable {S : Signature} {N : List (Ty S.arity)}

section
variable {X : Type} [Codec X]

def putMember {a : X} {xs} : Member a xs -> Code
  | .head (xs := ys) => .pair (.nat 0) (put ys)
  | .tail (b := b) (xs := ys) p => .pair (.nat 1) (.pair (put b) (.pair (put ys) (putMember p)))

def getMember [DecidableEq X] (a : X) (xs : List X) : Code -> Option (Member a xs)
  | .pair (.nat 0) yz => do
    let ys <- get yz
    align (F := Member a) (a :: ys) xs .head
  | .pair (.nat 1) (.pair zb (.pair yz zp)) => do
    let b <- get zb
    let ys <- get yz
    align (F := Member a) (b :: ys) xs (.tail (<- getMember a ys zp))
  | _ => none

instance [DecidableEq X] {a : X} {xs} : Codec (Member a xs) where
  put := putMember
  get := getMember a xs
  roundTrip p := by
    induction p <;> simp [putMember, getMember, roundTrip, aligned, *]

def putPerm {xs ys : List X} : Permutation xs ys -> Code
  | .nil => .nat 0
  | .cons (xs := us) (ys := vs) x p =>
    .pair (.nat 1) (.pair (put x) (.pair (put us) (.pair (put vs) (putPerm p))))
  | .swap x y us => .pair (.nat 2) (.pair (put x) (.pair (put y) (put us)))
  | .trans (ys := vs) p q => .pair (.nat 3) (.pair (put vs) (.pair (putPerm p) (putPerm q)))

def getPerm [DecidableEq X] (xs ys : List X) : Code -> Option (Permutation xs ys)
  | .nat 0 => align (F := fun i : Prod (List X) (List X) => Permutation i.1 i.2) ([], []) (xs, ys) .nil
  | .pair (.nat 1) (.pair zx (.pair zu (.pair zv zp))) => do
    let x <- get zx
    let us <- get zu
    let vs <- get zv
    align (F := fun i : Prod (List X) (List X) => Permutation i.1 i.2)
      (x :: us, x :: vs) (xs, ys) (.cons x (<- getPerm us vs zp))
  | .pair (.nat 2) (.pair zx (.pair zy zu)) => do
    let x <- get zx
    let y <- get zy
    let us <- get zu
    align (F := fun i : Prod (List X) (List X) => Permutation i.1 i.2)
      (y :: x :: us, x :: y :: us) (xs, ys) (.swap x y us)
  | .pair (.nat 3) (.pair zv (.pair zp zq)) => do
    let vs <- get zv
    return .trans (<- getPerm xs vs zp) (<- getPerm vs ys zq)
  | _ => none

instance [DecidableEq X] {xs ys : List X} : Codec (Permutation xs ys) where
  put := putPerm
  get := getPerm xs ys
  roundTrip p := by
    induction p <;> simp [putPerm, getPerm, roundTrip, aligned, *]
end

variable {G : List (Ty S.arity)} {hist : Scoped.History S N G} {facts : List (Equational.Fact S N G)}

def putEvidence {f} : FactTree hist facts f -> Code
  | .hyp (f := f) i => .pair (.nat 0) (.pair (put f) (put i))
  | .convert (s := s) x y => .pair (.nat 1) (.pair (put s) (.pair (put x) (put y)))
  | .symm (s := s) (t := x) (u := y) p =>
    .pair (.nat 2) (.pair (put s) (.pair (put x) (.pair (put y) (putEvidence p))))
  | .trans (s := s) (t := x) (u := y) (v := z) p q =>
    .pair (.nat 3) (.pair (put s) (.pair (put x) (.pair (put y) (.pair (put z)
      (.pair (putEvidence p) (putEvidence q))))))
  | .congr (s := s) (t := t) (x := x) (y := y) body p =>
    .pair (.nat 4) (.pair (put s) (.pair (put t) (.pair (put x) (.pair (put y)
      (.pair (put body) (putEvidence p))))))
  | .history (s := s) (t := t) (n := x) (v := y) p =>
    .pair (.nat 5) (.pair (put s) (.pair (put t) (.pair (put x) (.pair (put y) (put p)))))
  | .freshCongr (s := s) (t := t) (n := a) (n' := b) (v := x) (v' := y) p q u =>
    .pair (.nat 6) (.pair (put s) (.pair (put t) (.pair (put a) (.pair (put b)
      (.pair (put x) (.pair (put y) (.pair (putEvidence p) (.pair (putEvidence q) (putEvidence u)))))))))

def getEvidence (h : Scoped.History S N G) (fs : List (Equational.Fact S N G))
    (target : Equational.Fact S N G) : Code -> Option (FactTree h fs target)
  | .pair (.nat 0) (.pair zf zi) => do
    let f <- get (X := Equational.Fact S N G) zf
    let i <- get (X := Member f fs) zi
    align (F := FactTree h fs) _ target (.hyp i)
  | .pair (.nat 1) (.pair zs (.pair zx zy)) => do
    let s <- get (X := Ty S.arity) zs
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G s) zy
    align (F := FactTree h fs) _ target (.convert x y)
  | .pair (.nat 2) (.pair zs (.pair zx (.pair zy zp))) => do
    let s <- get (X := Ty S.arity) zs
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G s) zy
    let p <- getEvidence h fs (.equal x y) zp
    align (F := FactTree h fs) _ target (.symm p)
  | .pair (.nat 3) (.pair zs (.pair zx (.pair zy (.pair zz (.pair zp zq))))) => do
    let s <- get (X := Ty S.arity) zs
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G s) zy
    let z <- get (X := Term S G s) zz
    let p <- getEvidence h fs (.equal x y) zp
    let q <- getEvidence h fs (.equal y z) zq
    align (F := FactTree h fs) _ target (.trans p q)
  | .pair (.nat 4) (.pair zs (.pair zt (.pair zx (.pair zy (.pair zbody zp))))) => do
    let s <- get (X := Ty S.arity) zs
    let t <- get (X := Ty S.arity) zt
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G s) zy
    let body <- get (X := Term S (s :: G) t) zbody
    let p <- getEvidence h fs (.equal x y) zp
    align (F := FactTree h fs) _ target (.congr body p)
  | .pair (.nat 5) (.pair zs (.pair zt (.pair zx (.pair zy zp)))) => do
    let s <- get (X := Ty S.arity) zs
    let t <- get (X := Ty S.arity) zt
    let allowed <- permission s N
    let x <- get (X := Term S G s) zx
    let y <- get (X := Term S G t) zy
    let p <- get (X := ApartTree h allowed.down x y) zp
    align (F := FactTree h fs) _ target (.history p)
  | .pair (.nat 6) (.pair zs (.pair zt (.pair za (.pair zb (.pair zx (.pair zy (.pair zp (.pair zq zu)))))))) => do
    let s <- get (X := Ty S.arity) zs
    let t <- get (X := Ty S.arity) zt
    let allowed <- permission s N
    let a <- get (X := Term S G s) za
    let b <- get (X := Term S G s) zb
    let x <- get (X := Term S G t) zx
    let y <- get (X := Term S G t) zy
    let p <- getEvidence h fs (.equal a b) zp
    let q <- getEvidence h fs (.equal x y) zq
    let u <- getEvidence h fs (.fresh allowed.down a x) zu
    align (F := FactTree h fs) _ target (.freshCongr p q u)
  | _ => none

instance {f} : Codec (FactTree hist facts f) where
  put := putEvidence
  get := getEvidence hist facts f
  roundTrip p := by
    induction p <;> simp [putEvidence, getEvidence, permissionOfMem, aligned, roundTrip, *]

instance : Codec (ConflictTree hist facts) where
  put p := .pair (put p.sort) (.pair (put p.term) (put p.evidence))
  get
    | .pair zs (.pair zx zp) => do
      let s <- get zs
      let ok <- permission s N
      let x : Term S G s <- get zx
      return .mk s ok.down x (<- get zp)
    | _ => none
  roundTrip p := by cases p; simp [roundTrip, permissionOfMem, *]

variable {P : List (List (Ty S.arity))} {h : History S N P G}

/-- Reconstruct both substitutions and every entry of the dependent
    equality table before testing the two instantiated endpoints. -/
def putInstance {a b} : InstanceTree h facts a b -> Code
  | .substitute (Q := Q) (H := H) body sigma tau labels eq =>
    .pair (put Q) (.pair (put H) (.pair (put body)
      (.pair (put (X := Substitution S H G) (@sigma)) (.pair (put (X := Substitution S H G) (@tau))
        (.pair (put (X := Replacement S N Q P G) (@labels))
          (put (X := VarTable H (fun v => FactTree h.terms facts (.equal (sigma v) (tau v)))) (@eq)))))))

def getInstance (h : History S N P G) (fs : List (Equational.Fact S N G))
    (a b : Formula S N P G) : Code -> Option (InstanceTree h fs a b)
  | .pair zQ (.pair zH (.pair zb (.pair zs (.pair zt (.pair zl ze))))) => do
    let Q <- get zQ
    let H <- get zH
    let body : Formula S N Q H <- get zb
    let sigma : Substitution S H G <- get zs
    let tau : Substitution S H G <- get zt
    let labels : Replacement S N Q P G <- get zl
    let eq : VarTable H (fun v => FactTree h.terms fs (.equal (sigma v) (tau v))) <- get ze
    align (F := fun i : Prod (Formula S N P G) (Formula S N P G) => InstanceTree h fs i.1 i.2)
      ((body.substitute sigma).replace labels, (body.substitute tau).replace labels)
      (a, b) (.substitute body sigma tau labels eq)
  | _ => none

instance {a b} : Codec (InstanceTree h facts a b) where
  put := putInstance
  get := getInstance h facts a b
  roundTrip p := by cases p; simp [putInstance, getInstance, roundTrip, aligned]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
