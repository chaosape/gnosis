import Logic.Reasoning.Higher.Syntax

/-! A first-order positive definition language compiled to the existing
higher-order R grammar. Codes are Church trees. No fresh nominal constant
is reserved for a constructor. Clause variables have checked scope. -/

namespace Logic.Reasoning.Higher.Horn

open BinderTrial Subst
variable {V W : List Ty} {n : Nat}

abbrev op := Ty.arr .code (.arr .code .code)
abbrev dataTy := Ty.arr op (.arr .code .code)
abbrev Code (V : List Ty) := Tm V dataTy

class Algebra (X : Type) where
  tip : X
  pair : X -> X -> X

open Algebra

instance : Algebra Bits := { tip := Bits.tip, pair := Bits.pair }

def emptyTree : Code V := .lam (.lam (.var (.head Ty.code)))

-- fun l r f z => f (l f z) (r f z)
def join : Tm V (.arr dataTy (.arr dataTy dataTy)) :=
  let f : Tm (.code :: op :: dataTy :: dataTy :: V) op :=
    .var (.tail Ty.code (.head op))
  let z : Tm (.code :: op :: dataTy :: dataTy :: V) .code := .var (.head Ty.code)
  let l : Code (.code :: op :: dataTy :: dataTy :: V) :=
    .var (.tail Ty.code (.tail op (.tail dataTy (.head dataTy))))
  let r : Code (.code :: op :: dataTy :: dataTy :: V) :=
    .var (.tail Ty.code (.tail op (.head dataTy)))
  .lam (.lam (.lam (.lam (.app (.app f (.app (.app l f) z)) (.app (.app r f) z)))))

instance : Algebra (Code V) where
  tip := emptyTree
  pair x y := .app (.app join x) y

def encode : Bits -> Code V
  | .tip => tip
  | .pair l r => pair (encode l) (encode r)

theorem image_encode (f : Subst V W) (x : Bits) :
    image f (encode x) = encode x := by
  induction x with
  | tip => rfl
  | pair l r ih jh =>
    change pair (image f (encode l)) (image f (encode r)) = _
    rw [ih, jh]; rfl

inductive Pattern (n : Nat) where
  | var (i : Fin n)
  | tip
  | pair (l r : Pattern n)
  deriving DecidableEq

instance : Algebra (Pattern n) where
  tip := .tip
  pair := .pair

variable {X Y : Type} [Algebra X] [Algebra Y]

def Pattern.eval (e : Fin n -> X) : Pattern n -> X
  | .var i => e i
  | .tip => Algebra.tip
  | .pair l r => Algebra.pair (l.eval e) (r.eval e)

theorem Pattern.map (e : Fin n -> X) (t : Pattern n) (f : X -> Y)
    (h : f Algebra.tip = Algebra.tip) (k : forall a b, f (Algebra.pair a b) = Algebra.pair (f a) (f b)) :
    f (t.eval e) = t.eval (fun i => f (e i)) := by
  induction t with
  | var => rfl
  | tip => exact h
  | pair _ _ ih jh => rw [eval, k, ih, jh]; rfl

def extend {T : Type} (x : T) (e : Fin n -> T) : Fin (n+1) -> T := Fin.cases x e

/-- A branch is an existentially instantiated Horn clause. The final
head is matched by equality. Premises are calls to the same block. -/
inductive Clause : Nat -> Type where
  | head {n : Nat} (t : Pattern n) : Clause n
  | need {n : Nat} (t : Pattern n) (next : Clause n) : Clause n
  | alt {n : Nat} (l r : Clause n) : Clause n
  | bind {n : Nat} (next : Clause (n+1)) : Clause n
  deriving DecidableEq

abbrev Program := Clause 0

def Clause.closed (P : X -> Prop) : {n : Nat} -> Clause n -> (Fin n -> X) -> Prop
  | _, .head t, e => P (t.eval e)
  | _, .need t c, e => P (t.eval e) -> c.closed P e
  | _, .alt l r, e => l.closed P e /\ r.closed P e
  | _, .bind c, e => forall x, c.closed P (extend x e)

def Closed (d : Program) (P : X -> Prop) := d.closed P Fin.elim0

abbrev selfSlot : Var [dataTy] dataTy := .head dataTy

def raiseArgs (e : Fin n -> Code V) : Fin (n+1) -> Code (dataTy :: V) :=
  extend (.var (.head dataTy)) (fun i => image (wk dataTy) (e i))

def Clause.compile : {n : Nat} -> {V : List Ty} ->
    Clause n -> (Fin n -> Code V) -> Code V -> Body [dataTy] V
  | _, _, .head t, e, x => .eq x (t.eval e)
  | _, _, .need t c, e, x => .both (.call selfSlot (t.eval e)) (c.compile e x)
  | _, _, .alt l r, e, x => .either (l.compile e x) (r.compile e x)
  | _, _, .bind c, e, x => .ex dataTy (c.compile (raiseArgs e) (image (wk dataTy) x))

def block (d : Program) : Block [dataTy] :=
  .cons (d.compile Fin.elim0 (.var (.head dataTy))) .nil

def query (d : Program) (x : Code V) : Formula V := .fix .least (block d) selfSlot x

def ask (d : Program) (x : Bits) : Formula [] := query d (encode x)

theorem map_raise (e : Fin n -> Code V) (f : Subst V W) (x : Code W) :
    (fun i => image (push x f) (raiseArgs e i)) = extend x (fun i => image f (e i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  next => rfl
  intro j
  change image (push x f) (image (wk dataTy) (e j)) = image f (e j)
  rw [image_comp, push_wk]

theorem map_pattern (e : Fin n -> Code V) (f : Subst V W) (t : Pattern n) :
    image f (t.eval e) = t.eval (fun i => image f (e i)) :=
  t.map e (fun x => image f x) rfl (fun _ _ => rfl)

end Logic.Reasoning.Higher.Horn
