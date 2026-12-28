import Logic.Reasoning.Higher.Decode

/-! Encoding of R claims and fixed point rule payloads. The decoder
reads every parameter type, block, slot, and argument before use. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

namespace Wire
open Raw

def kind : Kind -> Raw
  | .least => num 0
  | .greatest => num 1

def getKind : Raw -> Option Kind
  | num 0 => some .least
  | num 1 => some .greatest
  | _ => none

theorem get_kind (k : Kind) : getKind (kind k) = some k := by cases k <;> rfl

def formula {V : List Ty} : Formula V -> Raw
  | .bot => num 0
  | .rel (a := a) p x => pair (num 1) (pair (ty a) (pair (num p) (term x)))
  | .eq (a := a) x y => pair (num 2) (pair (ty a) (pair (term x) (term y)))
  | .fresh (a := a) x y => pair (num 3) (pair (ty a) (pair (term x) (term y)))
  | .conj l r => pair (num 4) (pair (formula l) (formula r))
  | .disj l r => pair (num 5) (pair (formula l) (formula r))
  | .imp l r => pair (num 6) (pair (formula l) (formula r))
  | .all a d => pair (num 7) (pair (ty a) (formula d))
  | .ex a d => pair (num 8) (pair (ty a) (formula d))
  | .nabla d => pair (num 9) (formula d)
  | .fix (S := S) (a := a) k d i t =>
    pair (num 10) (pair (seq ty S) (pair (kind k) (pair (block d)
      (pair (ty a) (pair (num (index i)) (term t))))))

def getFormula (V : List Ty) : Raw -> Option (Formula V)
  | num 0 => some .bot
  | pair (num 1) (pair t (pair (num p) x)) => do
    let a <- getTy t
    return .rel p (<- getTerm V a x)
  | pair (num 2) (pair t (pair x y)) => do
    let a <- getTy t
    return .eq (<- getTerm V a x) (<- getTerm V a y)
  | pair (num 3) (pair t (pair x y)) => do
    let a <- getTy t
    return .fresh (<- getTerm V .name x) (<- getTerm V a y)
  | pair (num 4) (pair l r) => do return .conj (<- getFormula V l) (<- getFormula V r)
  | pair (num 5) (pair l r) => do return .disj (<- getFormula V l) (<- getFormula V r)
  | pair (num 6) (pair l r) => do return .imp (<- getFormula V l) (<- getFormula V r)
  | pair (num 7) (pair t d) => do
    let a <- getTy t
    return .all a (<- getFormula (a :: V) d)
  | pair (num 8) (pair t d) => do
    let a <- getTy t
    return .ex a (<- getFormula (a :: V) d)
  | pair (num 9) d => do return .nabla (<- getFormula (.name :: V) d)
  | pair (num 10) (pair idx (pair k (pair d (pair t (pair (num n) x))))) => do
    let S <- getSeq getTy idx
    let a <- getTy t
    return .fix (<- getKind k) (<- getBlock S d) (<- getVar S a n) (<- getTerm V a x)
  | _ => none

theorem get_formula (A : Formula V) : getFormula V (formula A) = some A := by
  induction A <;> simp_all [formula, getFormula, get_ty, get_index, get_term,
    get_seq get_ty, get_block, get_kind]

variable {S : List Ty}

def invariants (i : Invariants S) := rows (fun _ x => formula x) i

def getInvariants (S : List Ty) :=
  getRows (T := fun a => Formula [a]) (fun a => getFormula [a]) S

theorem get_invariants (I : Invariants S) : getInvariants S (invariants I) = some I :=
  get_rows (T := fun a => Formula [a]) (put := fun _ x => formula x)
    (read := fun a => getFormula [a]) (fun _ => get_formula) I

def principle : Principle -> Raw
  | .fold (S := S) k d => pair (num 0) (pair (seq ty S) (pair (kind k) (block d)))
  | .unfoldAt (S := S) k d => pair (num 1) (pair (seq ty S) (pair (kind k) (block d)))
  | .genericExt a => pair (num 2) (ty a)
  | .induction (S := S) d i => pair (num 3) (pair (seq ty S) (pair (block d) (invariants i)))
  | .coinduction (S := S) d i => pair (num 4) (pair (seq ty S) (pair (block d) (invariants i)))

def getPrinciple : Raw -> Option Principle
  | pair (num 0) (pair idx (pair k d)) => do
    let S <- getSeq getTy idx
    return .fold (<- getKind k) (<- getBlock S d)
  | pair (num 1) (pair idx (pair k d)) => do
    let S <- getSeq getTy idx
    return .unfoldAt (<- getKind k) (<- getBlock S d)
  | pair (num 2) t => do return .genericExt (<- getTy t)
  | pair (num 3) (pair idx (pair d i)) => do
    let S <- getSeq getTy idx
    return .induction (<- getBlock S d) (<- getInvariants S i)
  | pair (num 4) (pair idx (pair d i)) => do
    let S <- getSeq getTy idx
    return .coinduction (<- getBlock S d) (<- getInvariants S i)
  | _ => none

theorem get_principle (r : Principle) : getPrinciple (principle r) = some r := by
  cases r <;> simp [principle, getPrinciple, get_seq get_ty, get_ty, get_block,
    get_kind, get_invariants]

def watch : Watch V -> Raw
  | .term (a := a) t => pair (ty a) (term t)

def getWatch (V : List Ty) : Raw -> Option (Watch V)
  | pair a t => do return .term (<- getTerm V (<- getTy a) t)
  | _ => none

theorem get_watch (o : Watch V) : getWatch V (watch o) = some o := by
  cases o <;> simp [watch, getWatch, get_ty, get_term]

structure Claim where
  mode : RMode
  scope : List Ty
  assumptions : Context scope
  goal : Formula scope
  deriving DecidableEq

def Claim.encode (c : Claim) : Raw :=
  pair (num (if c.mode = .free then 0 else 1))
    (pair (seq ty c.scope) (pair (seq formula c.assumptions) (formula c.goal)))

def getClaim : Raw -> Option Claim
  | pair (num m) (pair scope (pair ctx g)) => do
    let mode <- match m with
      | 0 => some RMode.free
      | 1 => some RMode.full
      | _ => none
    let V <- getSeq getTy scope
    return .mk mode V (<- getSeq (getFormula V) ctx) (<- getFormula V g)
  | _ => none

theorem get_claim (c : Claim) : getClaim c.encode = some c := by
  cases c with
  | mk mode V H A =>
    cases mode <;> simp [Claim.encode, getClaim, get_seq get_ty, get_seq get_formula, get_formula]

end Wire
end Logic.Reasoning.Higher
