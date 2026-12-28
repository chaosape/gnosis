import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessCode

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature}

/- Tables enumerate the finite typed positions of their source list. This
   also handles dependent rewrite evidence, where each entry has its own type. -/
section
variable {a : Nat -> Nat} {G : List (Ty a)} {s : Ty a}

def putVar {G : List (Ty a)} : Var G s -> Code
  | .here => .nat 0
  | .there v => .pair (.nat 1) (putVar v)

def getVar (s : Ty a) : (G : List (Ty a)) -> Code -> Option (Var G s)
  | [], _ => none
  | t :: G, .nat _ => align (F := Var (t :: G)) t s .here
  | _ :: G, .pair _ x => do return .there (<- getVar s G x)

instance : Codec (Var G s) where
  put := putVar
  get := getVar s G
  roundTrip v := by
    induction v <;> simp [putVar, getVar, aligned, *]

abbrev VarTable (G : List (Ty a)) (F : {t : Ty a} -> Var G t -> Type) :=
  {t : Ty a} -> (v : Var G t) -> F v

def packVars : (G : List (Ty a)) -> ({t : Ty a} -> Var G t -> Code) -> Code
  | [], _ => .nat 0
  | _ :: G, f => .pair (f .here) (packVars G (fun v => f (.there v)))

def readVars : (G : List (Ty a)) -> (F : {t : Ty a} -> Var G t -> Type) ->
    ({t : Ty a} -> (v : Var G t) -> Code -> Option (F v)) -> Code -> Option (VarTable G F)
  | [], _, _, _ => some (fun v => nomatch v)
  | _ :: _, _, _, .nat _ => none
  | _ :: G, F, r, .pair x xs => do
    let a <- r .here x
    let rest <- readVars G (fun v => F (.there v)) (fun v => r (.there v)) xs
    return fun v => match v with | .here => a | .there i => rest i

theorem readPackVars (G : List (Ty a)) (F : {t : Ty a} -> Var G t -> Type)
    (r : {t : Ty a} -> (v : Var G t) -> Code -> Option (F v))
    (f : VarTable G F) (codes : {t : Ty a} -> Var G t -> Code)
    (ok : forall {t} (v : Var G t), r v (codes v) = some (f v)) :
    readVars G F r (packVars G codes) = some (@f) := by
  induction G with
  | nil =>
    apply congrArg some
    funext t i
    cases i
  | cons s G ih =>
    have tail := ih (fun v => F (.there v)) (fun v => r (.there v)) (fun v => f (.there v))
      (fun v => codes (.there v)) (fun v => ok (.there v))
    simp only [packVars, readVars, ok, tail, Option.pure_def]
    apply congrArg some
    funext t i
    cases i <;> rfl

instance {F : {t : Ty a} -> Var G t -> Type} [forall {t} (v : Var G t), Codec (F v)] :
    Codec (VarTable G F) where
  put f := packVars G (fun v => put (f v))
  get := readVars G F (fun _ => get)
  roundTrip f := readPackVars G F (fun _ => get) f _ (fun v => roundTrip (f v))

end


section
variable {A : Type} {G : List A} {s : A}

def putSlot {G : List A} : Slot G s -> Code
  | .here => .nat 0
  | .there v => .pair (.nat 1) (putSlot v)

def getSlot [DecidableEq A] (s : A) : (G : List A) -> Code -> Option (Slot G s)
  | [], _ => none
  | t :: G, .nat _ => align (F := Slot (t :: G)) t s .here
  | _ :: G, .pair _ x => do return .there (<- getSlot s G x)

instance [DecidableEq A] : Codec (Slot G s) where
  put := putSlot
  get := getSlot s G
  roundTrip v := by
    induction v <;> simp [putSlot, getSlot, aligned, *]

abbrev SlotTable (G : List A) (F : {t : A} -> Slot G t -> Type) :=
  {t : A} -> (v : Slot G t) -> F v

def packSlots : (G : List A) -> ({t : A} -> Slot G t -> Code) -> Code
  | [], _ => .nat 0
  | _ :: G, f => .pair (f .here) (packSlots G (fun v => f (.there v)))

def readSlots : (G : List A) -> (F : {t : A} -> Slot G t -> Type) ->
    ({t : A} -> (v : Slot G t) -> Code -> Option (F v)) -> Code -> Option (SlotTable G F)
  | [], _, _, _ => some (fun v => nomatch v)
  | _ :: _, _, _, .nat _ => none
  | _ :: G, F, r, .pair x xs => do
    let a <- r .here x
    let rest <- readSlots G (fun v => F (.there v)) (fun v => r (.there v)) xs
    return fun v => match v with | .here => a | .there i => rest i

theorem readPackSlots (G : List A) (F : {t : A} -> Slot G t -> Type)
    (r : {t : A} -> (v : Slot G t) -> Code -> Option (F v))
    (f : SlotTable G F) (codes : {t : A} -> Slot G t -> Code)
    (ok : forall {t} (v : Slot G t), r v (codes v) = some (f v)) :
    readSlots G F r (packSlots G codes) = some (@f) := by
  induction G with
  | nil =>
    apply congrArg some
    funext t i
    cases i
  | cons s G ih =>
    have tail := ih (fun v => F (.there v)) (fun v => r (.there v)) (fun v => f (.there v))
      (fun v => codes (.there v)) (fun v => ok (.there v))
    simp only [packSlots, readSlots, ok, tail, Option.pure_def]
    apply congrArg some
    funext t i
    cases i <;> rfl

instance {F : {t : A} -> Slot G t -> Type} [forall {t} (v : Slot G t), Codec (F v)] :
    Codec (SlotTable G F) where
  put f := packSlots G (fun v => put (f v))
  get := readSlots G F (fun _ => get)
  roundTrip f := readPackSlots G F (fun _ => get) f _ (fun v => roundTrip (f v))

end


def putTerm {G s} : Term S G s -> Code
  | .var v => .pair (.nat 0) (put v)
  | .const c types => .pair (.nat 1) (.pair (.nat c) (put types))
  | .app (A := A) f x => .pair (.nat 2) (.pair (put A) (.pair (putTerm f) (putTerm x)))
  | .lam (A := A) (B := B) b => .pair (.nat 3) (.pair (put A) (.pair (put B) (putTerm b)))

def getTerm (S : Signature) (G : List (Ty S.arity)) (s : Ty S.arity) : Code -> Option (Term S G s)
  | .pair (.nat 0) v => do return .var (<- get v)
  | .pair (.nat 1) (.pair (.nat c) types) => do
    let ts : Fin (S.parameters c) -> Ty S.arity <- get types
    align (F := Term S G) _ s (.const c ts)
  | .pair (.nat 2) (.pair a (.pair f x)) => do
    let A <- get a
    return .app (<- getTerm S G (.arrow A s) f) (<- getTerm S G A x)
  | .pair (.nat 3) (.pair a (.pair b body)) => do
    let A <- get a
    let B <- get b
    align (F := Term S G) (.arrow A B) s (.lam (<- getTerm S (A :: G) B body))
  | _ => none

instance {G s} : Codec (Term S G s) where
  put := putTerm
  get := getTerm S G s
  roundTrip t := by
    induction t <;> simp [putTerm, getTerm, roundTrip, aligned, *]

instance : Codec (Scoped.PredicateSymbol S) where
  put p := .pair (.nat p.name) (.pair (.nat p.arity) (put p.domain))
  get
    | .pair (.nat n) (.pair (.nat k) ts) => do return .mk n k (<- get ts)
    | _ => none
  roundTrip p := by cases p; simp [roundTrip]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
