import Logic.Reasoning.Higher.Checker

/-! Untyped trees. A decoder always receives the expected scope and
result type from its caller. A successful result cannot contain an
out-of-scope index or a call into a different block. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

namespace Wire

inductive Raw where
  | num (n : Nat)
  | pair (l r : Raw)
  deriving DecidableEq

open Raw

def ty : Ty -> Raw
  | .name => num 0
  | .obj => num 1
  | .code => num 2
  | .arr a b => pair (ty a) (ty b)

def getTy : Raw -> Option Ty
  | num 0 => some .name
  | num 1 => some .obj
  | num 2 => some .code
  | pair l r => do return .arr (<- getTy l) (<- getTy r)
  | _ => none

theorem get_ty (a : Ty) : getTy (ty a) = some a := by
  induction a <;> simp_all [ty, getTy]

def seq {X : Type} (put : X -> Raw) : List X -> Raw
  | [] => num 0
  | h :: t => pair (put h) (seq put t)

def getSeq {X : Type} (read : Raw -> Option X) : Raw -> Option (List X)
  | num 0 => some []
  | pair h t => do return (<- read h) :: (<- getSeq read t)
  | _ => none

theorem get_seq {X : Type} {read : Raw -> Option X} {put : X -> Raw}
    (round : forall x, read (put x) = some x) (xs : List X) :
    getSeq read (seq put xs) = some xs := by
  induction xs <;> simp_all [seq, getSeq]

def index : {V : List Ty} -> {a : Ty} -> Var V a -> Nat
  | _, _, .head _ => 0
  | _, _, .tail _ i => index i + 1

def getVar : (V : List Ty) -> (a : Ty) -> Nat -> Option (Var V a)
  | [], _, _ => none
  | b :: _, a, 0 => if h : b = a then some (cast (congrArg (Var (b :: _)) h) (Var.head b)) else none
  | b :: W, a, n+1 => do return .tail b (<- getVar W a n)

theorem get_index (i : Var V a) : getVar V a (index i) = some i := by
  induction i <;> simp_all [getVar, index]

def term : {V : List Ty} -> {a : Ty} -> Tm V a -> Raw
  | _, _, .var i => num (index i)
  | _, _, .atom n => pair (num 0) (num n)
  | _, _, .app (a := s) f x => pair (num 1) (pair (ty s) (pair (term f) (term x)))
  | _, _, .lam t => pair (num 2) (term t)

def getTerm (V : List Ty) (a : Ty) : Raw -> Option (Tm V a)
  | num n => do return .var (<- getVar V a n)
  | pair (num 0) (num n) => match a with
    | .name => some (.atom n)
    | _ => none
  | pair (num 1) (pair t (pair f x)) => do
    let s <- getTy t
    return .app (<- getTerm V (.arr s a) f) (<- getTerm V s x)
  | pair (num 2) t => match a with
    | .arr b c => do return .lam (<- getTerm (b :: V) c t)
    | _ => none
  | _ => none

theorem get_term (t : Tm V a) : getTerm V a (term t) = some t := by
  induction t <;> simp_all [term, getTerm, get_ty, get_index]

def rows {T : Ty -> Type} (put : (a : Ty) -> T a -> Raw) :
    {S : List Ty} -> Rows T S -> Raw
  | _, .nil => num 0
  | _, .cons x xs => pair (put _ x) (rows put xs)

def getRows {T : Ty -> Type} (read : (a : Ty) -> Raw -> Option (T a)) :
    (S : List Ty) -> Raw -> Option (Rows T S)
  | [], num 0 => some .nil
  | a :: S, pair x xs => do return .cons (<- read a x) (<- getRows read S xs)
  | _, _ => none

theorem get_rows {T : Ty -> Type} {put : (a : Ty) -> T a -> Raw}
    {read : (a : Ty) -> Raw -> Option (T a)}
    (round : forall a x, read a (put a x) = some x) (xs : Rows T V) :
    getRows read V (rows put xs) = some xs := by
  induction xs <;> simp_all [rows, getRows]

variable {S : List Ty}

def body {V : List Ty} : Body S V -> Raw
  | .call (a := a) i x => pair (num 0) (pair (ty a) (pair (num (index i)) (term x)))
  | .test (a := a) p x => pair (num 1) (pair (ty a) (pair (num p) (term x)))
  | .eq (a := a) x y => pair (num 2) (pair (ty a) (pair (term x) (term y)))
  | .guard (a := a) p x d => pair (num 3) (pair (ty a) (pair (num p) (pair (term x) (body d))))
  | .both x y => pair (num 4) (pair (body x) (body y))
  | .either x y => pair (num 5) (pair (body x) (body y))
  | .all a d => pair (num 6) (pair (ty a) (body d))
  | .ex a d => pair (num 7) (pair (ty a) (body d))
  | .nabla d => pair (num 8) (body d)

def getBody (S V : List Ty) : Raw -> Option (Body S V)
  | pair (num 0) (pair t (pair (num n) x)) => do
    let a <- getTy t
    return .call (<- getVar S a n) (<- getTerm V a x)
  | pair (num 1) (pair t (pair (num p) x)) => do
    let a <- getTy t
    return .test p (<- getTerm V a x)
  | pair (num 2) (pair t (pair x y)) => do
    let a <- getTy t
    return .eq (<- getTerm V a x) (<- getTerm V a y)
  | pair (num 3) (pair t (pair (num p) (pair x d))) => do
    let a <- getTy t
    return .guard p (<- getTerm V a x) (<- getBody S V d)
  | pair (num 4) (pair x y) => do return .both (<- getBody S V x) (<- getBody S V y)
  | pair (num 5) (pair x y) => do return .either (<- getBody S V x) (<- getBody S V y)
  | pair (num 6) (pair t d) => do
    let a <- getTy t
    return .all a (<- getBody S (a :: V) d)
  | pair (num 7) (pair t d) => do
    let a <- getTy t
    return .ex a (<- getBody S (a :: V) d)
  | pair (num 8) d => do return .nabla (<- getBody S (.name :: V) d)
  | _ => none

theorem get_body (d : Body S V) : getBody S V (body d) = some d := by
  induction d <;> simp_all [body, getBody, get_ty, get_index, get_term]

def block (d : Block S) := rows (fun _ x => body x) d
def getBlock (S : List Ty) := getRows (T := fun a => Body S [a]) (fun a => getBody S [a]) S

theorem get_block (d : Block S) : getBlock S (block d) = some d :=
  get_rows (T := fun a => Body S [a]) (put := fun _ x => body x)
    (read := fun a => getBody S [a]) (fun _ => get_body) d

end Wire
end Logic.Reasoning.Higher
