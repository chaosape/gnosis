import Logic.Reasoning.BinderTrial.Operations

/-! Higher-order R. Equality is a formula, conversion has evidence and
the reasoning propositions are never a term sort. A recursive block contains
one strictly positive unary equation per slot. Calls are local to that
block and the type of the index fixes the argument type. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

deriving instance DecidableEq for Ty
deriving instance DecidableEq for Var
deriving instance DecidableEq for Tm

abbrev Subst := Assignment

namespace Subst

def push (x : Tm W s) (f : Subst V W) : Subst (s :: V) W :=
  fun a i => match i with
    | .head _ => x
    | .tail _ j => f a j

def lift (s : Ty) (f : Subst V W) : Subst (s :: V) (s :: W) :=
  (Action.lift s (Action.ordinary f)).vars

def inst (x : Tm V s) : Subst (s :: V) V := (Action.plug x).vars

def wk (s : Ty) : Subst V (s :: V) := fun _ i => .var (.tail s i)

def empty : Subst [] V := fun s i => False.elim (Var.empty s i)

def image (f : Subst V W) (t : Tm V s) := (Action.ordinary f).act t

theorem ordinary_lift (f : Subst V W) (s : Ty) :
    Action.ordinary (lift s f) = (Action.ordinary f).lift s := rfl

theorem image_id (t : Tm V s) : image (Assignment.identity V) t = t :=
  Action.fixed _ _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem image_comp (g : Subst W U) (f : Subst V W) (t : Tm V s) :
    image g (image f t) = image (Assignment.comp g f) t :=
  Action.act_comp _ _ _

theorem lift_id (s : Ty) : lift s (Assignment.identity V) =
    Assignment.identity (s :: V) := by
  funext _ i
  cases i <;> rfl

theorem lift_comp (s : Ty) (g : Subst W U) (f : Subst V W) :
    Assignment.comp (lift s g) (lift s f) = lift s (Assignment.comp g f) :=
  congrArg Action.vars (Action.lift_comp s (Action.ordinary g) (Action.ordinary f))

theorem image_rename (r : Ren V W) (t : Tm V s) :
    image (fun a i => .var (r a i)) t = t.rename r := by
  induction t generalizing W with
  | var | atom => rfl
  | app _ _ ih jh => simp only [image, Action.act, Tm.rename] at *; rw [ih, jh]
  | @lam _ a _ t ih =>
    have h : lift a (fun b i => .var (r b i)) =
        (fun b i => Tm.var (Ren.lift a r b i)) := by
      funext _ i
      cases i <;> rfl
    apply congrArg Tm.lam
    exact (congrArg (fun f => image f t) h).trans (ih _)

theorem image_wk (s : Ty) (t : Tm V a) :
    image (wk s) t = t.rename (Ren.weaken s) := image_rename _ _

theorem image_lift (s : Ty) (f : Subst V W) (t : Tm V a) :
    image (lift s f) (t.rename (Ren.weaken s)) =
      (image f t).rename (Ren.weaken s) := Action.act_weaken _ _ _

theorem push_wk (f : Subst V W) (x : Tm W s) :
    Assignment.comp (push x f) (wk s) = f := rfl

theorem push_lift (f : Subst V W) (g : Subst W U) (x : Tm U s) :
    Assignment.comp (push x g) (lift s f) = push x (Assignment.comp g f) := by
  funext a i
  cases i with
  | head => rfl
  | tail _ j =>
    change image (push x g) ((f a j).rename (Ren.weaken s)) = image g (f a j)
    rw [<- image_wk, image_comp, push_wk]

theorem comp_inst (f : Subst V W) (x : Tm V s) :
    Assignment.comp f (inst x) = push (image f x) f := by
  funext a i
  cases i <;> rfl

theorem lift_inst (f : Subst V W) (x : Tm V s) :
    Assignment.comp (inst (image f x)) (lift s f) = Assignment.comp f (inst x) := by
  rw [comp_inst]
  change Assignment.comp (push (image f x) (Assignment.identity W)) (lift s f) = _
  rw [push_lift]
  have id : Assignment.comp (Assignment.identity W) f = f := by
    funext _ _
    exact image_id _
  rw [id]

end Subst

open Subst

inductive Kind where
  | least | greatest
  deriving DecidableEq

/-- A strictly positive declaration. A test can depend on the current
arguments but the guard of an implication cannot inspect the recursive slot. -/
inductive Body (S : List Ty) : List Ty -> Type where
  | call {V : List Ty} {a : Ty} (i : Var S a) (x : Tm V a) : Body S V
  | test {V : List Ty} {a : Ty} (p : Nat) (x : Tm V a) : Body S V
  | eq {V : List Ty} {a : Ty} (x y : Tm V a) : Body S V
  | guard {V : List Ty} {a : Ty} (p : Nat) (x : Tm V a) (rest : Body S V) : Body S V
  | both {V : List Ty} (l r : Body S V) : Body S V
  | either {V : List Ty} (l r : Body S V) : Body S V
  | all {V : List Ty} (a : Ty) (body : Body S (a :: V)) : Body S V
  | ex {V : List Ty} (a : Ty) (body : Body S (a :: V)) : Body S V
  | nabla {V : List Ty} (body : Body S (.name :: V)) : Body S V
  deriving DecidableEq

/-- A telescope of heterogeneous entries. Distinct positions with
the same type are distinct slots. No entry can be missing. -/
inductive Rows (T : Ty -> Type) : List Ty -> Type where
  | nil : Rows T []
  | cons {V : List Ty} {a : Ty} (entry : T a) (rest : Rows T V) : Rows T (a :: V)

instance rowsEqual {T : Ty -> Type} [dec : forall s, DecidableEq (T s)] :
    {V : List Ty} -> DecidableEq (Rows T V)
  | _, .nil, .nil => isTrue rfl
  | _, .cons x xs, .cons y ys =>
    match dec _ x y with
    | isFalse ne => isFalse (by intro e; cases e; exact ne rfl)
    | isTrue e =>
      match rowsEqual xs ys with
      | isFalse ne => isFalse (by intro h; cases h; exact ne rfl)
      | isTrue h => isTrue (by rw [e, h])

def Rows.get {T : Ty -> Type} {V : List Ty} {a : Ty} :
    Rows T V -> Var V a -> T a
  | .cons x _, .head _ => x
  | .cons _ xs, .tail _ j => xs.get j

variable {S : List Ty}
abbrev Block (S : List Ty) := Rows (fun a => Body S [a]) S

inductive Formula : List Ty -> Type where
  | bot {V : List Ty} : Formula V
  | rel {V : List Ty} {a : Ty} (p : Nat) (x : Tm V a) : Formula V
  | eq {V : List Ty} {a : Ty} (x y : Tm V a) : Formula V
  | fresh {V : List Ty} {a : Ty} (x : Tm V .name) (t : Tm V a) : Formula V
  | conj {V : List Ty} (l r : Formula V) : Formula V
  | disj {V : List Ty} (l r : Formula V) : Formula V
  | imp {V : List Ty} (l r : Formula V) : Formula V
  | all {V : List Ty} (a : Ty) (body : Formula (a :: V)) : Formula V
  | ex {V : List Ty} (a : Ty) (body : Formula (a :: V)) : Formula V
  | nabla {V : List Ty} (body : Formula (.name :: V)) : Formula V
  | fix {V S : List Ty} {a : Ty} (kind : Kind) (d : Block S)
      (i : Var S a) (x : Tm V a) : Formula V
  deriving DecidableEq

namespace Formula

def sub {V W : List Ty} (f : Subst V W) : Formula V -> Formula W
  | .bot => .bot
  | .rel p t => .rel p (image f t)
  | .eq x y => .eq (image f x) (image f y)
  | .fresh x y => .fresh (image f x) (image f y)
  | .conj l r => .conj (sub f l) (sub f r)
  | .disj l r => .disj (sub f l) (sub f r)
  | .imp l r => .imp (sub f l) (sub f r)
  | .all a body => .all a (sub (lift a f) body)
  | .ex a body => .ex a (sub (lift a f) body)
  | .nabla body => .nabla (sub (lift .name f) body)
  | .fix k d i t => .fix k d i (image f t)

theorem sub_id (A : Formula V) : sub (Assignment.identity V) A = A := by
  induction A <;> simp_all only [sub, image_id, lift_id]

theorem sub_comp (g : Subst W U) (f : Subst V W) (A : Formula V) :
    sub g (sub f A) = sub (Assignment.comp g f) A := by
  induction A generalizing W U <;> simp_all only [sub, image_comp, lift_comp]

def up (s : Ty) (A : Formula V) := A.sub (wk s)
def openAt (t : Tm V s) (A : Formula (s :: V)) := A.sub (inst t)
def closed (A : Formula []) : Formula V := A.sub empty

theorem sub_up (s : Ty) (f : Subst V W) (A : Formula V) :
    sub (lift s f) (up s A) = up s (sub f A) := by
  unfold up
  rw [sub_comp, sub_comp]
  apply congrArg (fun h => A.sub h)
  funext _ _
  exact (image_wk _ _).symm

theorem sub_open (f : Subst V W) (t : Tm V s) (A : Formula (s :: V)) :
    sub f (openAt t A) = openAt (image f t) (sub (lift s f) A) := by
  unfold openAt
  rw [sub_comp, sub_comp, lift_inst]

theorem sub_closed (f : Subst V W) (A : Formula []) :
    sub f (closed A) = closed A := by
  unfold closed
  rw [sub_comp]
  apply congrArg (fun h => A.sub h)
  funext s i
  cases i

end Formula

abbrev Family (S : List Ty) := (a : Ty) -> Var S a -> Formula [a]
abbrev Invariants (S : List Ty) := Rows (fun a => Formula [a]) S

def Body.fill {V : List Ty} (I : Family S) : Body S V -> Formula V
  | .call i t => (I _ i).sub (push t empty)
  | .test p t => .rel p t
  | .eq x y => .eq x y
  | .guard p t r => .imp (.rel p t) (fill I r)
  | .both l r => .conj (fill I l) (fill I r)
  | .either l r => .disj (fill I l) (fill I r)
  | .all a body => .all a (fill I body)
  | .ex a body => .ex a (fill I body)
  | .nabla body => .nabla (fill I body)

def point (k : Kind) (d : Block S) : Family S :=
  fun s i => .fix k d i (.var (.head s))

def equations (d : Block S) (I : Family S) : Family S :=
  fun _ i => (d.get i).fill I

def family (I : Invariants S) : Family S := fun _ i => I.get i

/-- Pointwise implication over every slot. Empty blocks have a vacuous
obligation. The same recursion generates hypotheses and conclusions. -/
def entails : {S : List Ty} -> Family S -> Family S -> Formula []
  | [], _, _ => .imp .bot .bot
  | s :: _, p, q =>
    .conj (.all s (.imp (p _ (.head s)) (q _ (.head s))))
      (entails (fun a i => p a (.tail s i)) (fun a i => q a (.tail s i)))

inductive Principle where
  | fold {S : List Ty} (k : Kind) (d : Block S)
  | unfoldAt {S : List Ty} (k : Kind) (d : Block S)
  | genericExt (a : Ty)
  | induction {S : List Ty} (d : Block S) (I : Invariants S)
  | coinduction {S : List Ty} (d : Block S) (I : Invariants S)
  deriving DecidableEq

def Principle.law : Principle -> Formula []
  | .fold k d => entails (equations d (point k d)) (point k d)
  | .unfoldAt k d => entails (point k d) (equations d (point k d))
  | .genericExt a =>
      let t := Ty.arr .name a
      let f : Tm [t,t] t := .var (.tail t (.head t))
      let g : Tm [t,t] t := .var (.head t)
      let x : Tm [.name,t,t] .name := .var (.head Ty.name)
      .all t (.all t (.imp (.nabla (.eq (.app (image (wk .name) f) x)
        (.app (image (wk .name) g) x))) (.eq f g)))
  | .induction d i => .imp (entails (equations d (family i)) (family i))
      (entails (point .least d) (family i))
  | .coinduction d i => .imp (entails (family i) (equations d (family i)))
      (entails (family i) (point .greatest d))

end Logic.Reasoning.Higher
