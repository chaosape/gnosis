import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

/-- Finite search keys. There is no interpretation of arbitrary functions,
    signature tables or proofs as natural numbers. -/
inductive Code where
  | nat (n : Nat)
  | pair (x y : Code)
  deriving DecidableEq

class Codec (X : Type) where
  put : X -> Code
  get : Code -> Option X
  roundTrip (x : X) : get (put x) = some x

export Codec (put get roundTrip)

def equality {X : Type} [Codec X] (x y : X) : Decidable (x = y) :=
  decidable_of_iff (put x = put y) (Iff.intro (fun h =>
    Option.some.inj (by rw [<- roundTrip x, <- roundTrip y, h])) (congrArg put))

/-- Cast only after deciding literal equality of the inferred and requested
    indices. The proof carried by a successful decision is erased. -/
def align {I : Type} [DecidableEq I] {F : I -> Type} (i j : I) (x : F i) : Option (F j) :=
  if e : i = j then some (cast (congrArg F e) x) else none

theorem aligned {I : Type} [DecidableEq I] {F : I -> Type} {i : I} (x : F i) :
    align (F := F) i i x = some x := by simp [align]

def putList {X : Type} [Codec X] : List X -> Code
  | [] => .nat 0
  | x :: xs => .pair (put x) (putList xs)

def getList {X : Type} [Codec X] : Code -> Option (List X)
  | .nat _ => some []
  | .pair a b => do return (<- get a) :: (<- getList b)

instance {X : Type} [Codec X] : Codec (List X) where
  put := putList
  get := getList
  roundTrip xs := by
    induction xs <;> simp [putList, getList, roundTrip, *]

def packFin : (n : Nat) -> (Fin n -> Code) -> Code
  | 0, _ => .nat 0
  | n+1, f => .pair (f 0) (packFin n (fun i => f i.succ))

def readFin : (n : Nat) -> (F : Fin n -> Type) ->
    ((i : Fin n) -> Code -> Option (F i)) -> Code -> Option ((i : Fin n) -> F i)
  | 0, _, _, _ => some (fun i => Fin.elim0 i)
  | _+1, _, _, .nat _ => none
  | n+1, F, r, .pair x xs => do
    let a <- r 0 x
    let rest <- readFin n (fun i => F i.succ) (fun i => r i.succ) xs
    return Fin.cases a rest

theorem readPackFin (n : Nat) (F : Fin n -> Type) (r : (i : Fin n) -> Code -> Option (F i))
    (f : (i : Fin n) -> F i) (codes : Fin n -> Code)
    (ok : forall i, r i (codes i) = some (f i)) :
    readFin n F r (packFin n codes) = some f := by
  induction n with
  | zero =>
    apply congrArg some
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [packFin, readFin, ok, ih _ _ (fun i => f i.succ) _ (fun i => ok i.succ),
      Option.pure_def]
    apply congrArg some
    funext i
    cases i using Fin.cases <;> rfl

instance {n : Nat} {F : Fin n -> Type} [forall i, Codec (F i)] : Codec ((i : Fin n) -> F i) where
  put f := packFin n (fun i => put (f i))
  get := readFin n F (fun _ => get)
  roundTrip f := readPackFin n F _ f _ (fun i => roundTrip (f i))

variable {a : Nat -> Nat}

def putTy : Ty a -> Code
  | .param i => Fin.elim0 i
  | .base s => .nat s
  | .arrow x y => .pair (.nat 0) (.pair (putTy x) (putTy y))
  | .con c f => .pair (.nat (c+1)) (packFin _ (fun i => putTy (f i)))

mutual
  def getTy (a : Nat -> Nat) : Code -> Option (Ty a)
    | .nat s => some (.base s)
    | .pair (.nat 0) (.pair x y) => do return .arrow (<- getTy a x) (<- getTy a y)
    | .pair (.nat (c+1)) xs => do return .con c (<- getTypes a (a c) xs)
    | _ => none

  def getTypes (a : Nat -> Nat) : (n : Nat) -> Code -> Option (Fin n -> Ty a)
    | 0, _ => some (fun i => Fin.elim0 i)
    | n+1, .pair x xs => do return Fin.cases (<- getTy a x) (<- getTypes a n xs)
    | _, _ => none
end

theorem typesRoundTrip (n : Nat) (f : Fin n -> Ty a)
    (ok : forall i, getTy a (putTy (f i)) = some (f i)) :
    getTypes a n (packFin n (fun i => putTy (f i))) = some f := by
  induction n with
  | zero =>
    apply congrArg some
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [packFin, getTypes, ok, ih (fun i => f i.succ) (fun i => ok i.succ),
      Option.pure_def]
    apply congrArg some
    funext i
    cases i using Fin.cases <;> rfl

instance : Codec (Ty a) where
  put := putTy
  get := getTy a
  roundTrip x := by
    induction x with
    | param i => exact Fin.elim0 i
    | base => rfl
    | arrow x y hx hy => simp [putTy, getTy, hx, hy]
    | con c f ih => simp [putTy, getTy, typesRoundTrip _ f ih]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
