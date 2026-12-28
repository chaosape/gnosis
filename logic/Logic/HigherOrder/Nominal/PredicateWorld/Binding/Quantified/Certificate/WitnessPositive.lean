import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessTerms

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

open Inductive.Positive (Pattern)

def permission {X : Type} [DecidableEq X] (s : X) (N : List X) : Option (PLift (List.Mem s N)) :=
  if h : Membership.mem N s then some (.up h) else none

theorem permissionOfMem {X : Type} [DecidableEq X] {s : X} {N : List X} (h : List.Mem s N) :
    permission s N = some (.up h) := by simp [permission, show Membership.mem N s from h]

/- Recursive families are finite tables. The selected slot, all bodies
   (including negative domains), and the actual arguments are retained. -/
mutual
  def putPositive {G} : Inductive.Positive.Formula S N G -> Code
    | .atom p args => .pair (.nat 0) (.pair (put p) (put args))
    | .equal (s := s) x y => .pair (.nat 1) (.pair (put s) (.pair (put x) (put y)))
    | .fresh (t := t) s _ x y => .pair (.nat 2) (.pair (put s) (.pair (put t) (.pair (put x) (put y))))
    | .tensor x y => .pair (.nat 3) (.pair (putPositive x) (putPositive y))
    | .lolli x y => .pair (.nat 4) (.pair (putPositive x) (putPositive y))
    | .conj x y => .pair (.nat 5) (.pair (putPositive x) (putPositive y))
    | .plus x y => .pair (.nat 6) (.pair (putPositive x) (putPositive y))
    | .bang x => .pair (.nat 7) (putPositive x)
    | .all s x => .pair (.nat 8) (.pair (put s) (putPositive x))
    | .ex s x => .pair (.nat 9) (.pair (put s) (putPositive x))
    | .nabla s _ x => .pair (.nat 10) (.pair (put s) (putPositive x))
    | .one => .nat 11
    | .top => .nat 12
    | .zero => .nat 13
    | .mu (P := P) (K := K) bodies i args =>
      .pair (.nat 14) (.pair (put P) (.pair (put K)
        (.pair (packSlots P (fun i => putPattern (bodies i))) (.pair (put i) (put (X := Substitution S K _) (@args))))))

  def putPattern {P b G} : Pattern S N P b G -> Code
    | .recur (K := K) i args =>
      .pair (.nat 0) (.pair (put K) (.pair (put i) (put (X := Substitution S K _) (@args))))
    | .fixed x => .pair (.nat 1) (putPositive x)
    | .tensor x y => .pair (.nat 2) (.pair (putPattern x) (putPattern y))
    | .lolli x y => .pair (.nat 3) (.pair (putPattern x) (putPattern y))
    | .conj x y => .pair (.nat 4) (.pair (putPattern x) (putPattern y))
    | .plus x y => .pair (.nat 5) (.pair (putPattern x) (putPattern y))
    | .bang x => .pair (.nat 6) (putPattern x)
    | .all s x => .pair (.nat 7) (.pair (put s) (putPattern x))
    | .ex s x => .pair (.nat 8) (.pair (put s) (putPattern x))
    | .nabla s _ x => .pair (.nat 9) (.pair (put s) (putPattern x))
end

mutual
  def getPositive (S : Signature) (N G : List (Ty S.arity)) :
      Code -> Option (Inductive.Positive.Formula S N G)
    | .pair (.nat 0) (.pair zp zargs) => do
      let p <- get (X := Scoped.PredicateSymbol S) zp
      let args <- get (X := (i : Fin p.arity) -> Term S G (p.domain i)) zargs
      some (.atom p args)
    | .pair (.nat 1) (.pair zs (.pair zx zy)) => do
      let s <- get zs
      let x <- get (X := Term S G s) zx
      let y <- get (X := Term S G s) zy
      some (.equal x y)
    | .pair (.nat 2) (.pair zs (.pair zt (.pair zx zy))) => do
      let s <- get (X := Ty S.arity) zs
      let t <- get zt
      let allowed <- permission s N
      let x <- get (X := Term S G s) zx
      let y <- get (X := Term S G t) zy
      some (.fresh s allowed.down x y)
    | .pair (.nat 3) (.pair zx zy) => do
      let x <- getPositive S N G zx
      let y <- getPositive S N G zy
      some (.tensor x y)
    | .pair (.nat 4) (.pair zx zy) => do
      let x <- getPositive S N G zx
      let y <- getPositive S N G zy
      some (.lolli x y)
    | .pair (.nat 5) (.pair zx zy) => do
      let x <- getPositive S N G zx
      let y <- getPositive S N G zy
      some (.conj x y)
    | .pair (.nat 6) (.pair zx zy) => do
      let x <- getPositive S N G zx
      let y <- getPositive S N G zy
      some (.plus x y)
    | .pair (.nat 7) zx => do
      let x <- getPositive S N G zx
      some (.bang x)
    | .pair (.nat 8) (.pair zs zx) => do
      let s <- get (X := Ty S.arity) zs
      let x <- getPositive S N (s :: G) zx
      some (.all s x)
    | .pair (.nat 9) (.pair zs zx) => do
      let s <- get (X := Ty S.arity) zs
      let x <- getPositive S N (s :: G) zx
      some (.ex s x)
    | .pair (.nat 10) (.pair zs zx) => do
      let s <- get (X := Ty S.arity) zs
      let allowed <- permission s N
      let x <- getPositive S N (s :: G) zx
      some (.nabla s allowed.down x)
    | .nat 11 => some .one
    | .nat 12 => some .top
    | .nat 13 => some .zero
    | .pair (.nat 14) (.pair zP (.pair zK (.pair zbodies (.pair zi zargs)))) => do
      let P <- get zP
      let K <- get zK
      let bodies <- getBodies S N P P zbodies
      let i <- get (X := Slot P K) zi
      let args <- get (X := Substitution S K G) zargs
      some (.mu bodies i args)
    | _ => none

  def getPattern (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity)))
      (b : Bool) (G : List (Ty S.arity)) : Code -> Option (Pattern S N P b G)
    | .pair (.nat 0) (.pair zK (.pair zi zargs)) => do
      let K <- get zK
      let i <- get (X := Slot P K) zi
      let args <- get (X := Substitution S K G) zargs
      align (F := fun t => Pattern S N P t G) true b (.recur i args)
    | .pair (.nat 1) zx => do
      let x <- getPositive S N G zx
      some (.fixed x)
    | .pair (.nat 2) (.pair zx zy) => do
      let x <- getPattern S N P b G zx
      let y <- getPattern S N P b G zy
      some (.tensor x y)
    | .pair (.nat 3) (.pair zx zy) => do
      let x <- getPattern S N P (!b) G zx
      let y <- getPattern S N P b G zy
      some (.lolli x y)
    | .pair (.nat 4) (.pair zx zy) => do
      let x <- getPattern S N P b G zx
      let y <- getPattern S N P b G zy
      some (.conj x y)
    | .pair (.nat 5) (.pair zx zy) => do
      let x <- getPattern S N P b G zx
      let y <- getPattern S N P b G zy
      some (.plus x y)
    | .pair (.nat 6) zx => do
      let x <- getPattern S N P b G zx
      some (.bang x)
    | .pair (.nat 7) (.pair zs zx) => do
      let s <- get (X := Ty S.arity) zs
      let x <- getPattern S N P b (s :: G) zx
      some (.all s x)
    | .pair (.nat 8) (.pair zs zx) => do
      let s <- get (X := Ty S.arity) zs
      let x <- getPattern S N P b (s :: G) zx
      some (.ex s x)
    | .pair (.nat 9) (.pair zs zx) => do
      let s <- get (X := Ty S.arity) zs
      let allowed <- permission s N
      let x <- getPattern S N P b (s :: G) zx
      some (.nabla s allowed.down x)
    | _ => none

  def getBodies (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) :
      (Q : List (List (Ty S.arity))) -> Code -> Option (SlotTable Q (fun {J} _ => Pattern S N P true J))
    | [], _ => some (fun i => nomatch i)
    | _ :: _, .nat _ => none
    | K :: Q, .pair x xs => do
      let a <- getPattern S N P true K x
      let rest <- getBodies S N P Q xs
      return fun v => match v with | .here => a | .there i => rest i
end

theorem bodiesRoundTrip {P} (Q : List (List (Ty S.arity)))
    (f : SlotTable Q (fun {J} _ => Pattern S N P true J))
    (ok : forall {J} (i : Slot Q J), getPattern S N P true J (putPattern (f i)) = some (f i)) :
    getBodies S N P Q (packSlots Q (fun i => putPattern (f i))) = some (@f) := by
  induction Q with
  | nil =>
    apply congrArg some
    funext t i
    cases i
  | cons s Q ih =>
    have tail := ih (fun i => f (.there i)) (fun i => ok (.there i))
    simp only [packSlots, getBodies, ok, tail, Option.pure_def]
    apply congrArg some
    funext t i
    cases i <;> rfl

set_option maxHeartbeats 1600000 in
theorem positiveRoundTrip {G} (x : Inductive.Positive.Formula S N G) :
    getPositive S N G (putPositive x) = some x := by
  induction x using Inductive.Positive.Formula.rec
    (motive_2 := fun P b G y => getPattern S N P b G (putPattern y) = some y) with
  | mu bodies i args ih =>
    simp [putPositive, getPositive, roundTrip, bodiesRoundTrip _ bodies ih]
  | _ => intros; simp [permissionOfMem, putPositive, putPattern, getPositive, getPattern, roundTrip, aligned, *]

instance {G} : Codec (Inductive.Positive.Formula S N G) where
  put := putPositive
  get := getPositive S N G
  roundTrip := positiveRoundTrip

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
