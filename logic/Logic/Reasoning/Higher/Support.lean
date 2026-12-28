import Logic.Reasoning.Higher.Interpretation
import Logic.Reasoning.BinderTrial.Transport

/-! Finite support for higher-order R, including recursive blocks.
This is an additional model condition. General R soundness only requires
persistent tests and retains the cofinite meaning of generic binding. -/

namespace Logic.Reasoning.Higher.Nominal

open BinderTrial Subst FixedPoints
variable {V K S : List Ty} {a s : Ty}

structure Exchange where
  i : Nat
  j : Nat

namespace Exchange

variable (p : Exchange)

def acts (k : Nat) := swap p.i p.j k
theorem twice (k : Nat) : p.acts (p.acts k) = k := by
  unfold acts swap
  split <;> split <;> simp_all <;> split <;> simp_all

def Away (xs : List Nat) := Not (List.Mem p.i xs) /\ Not (List.Mem p.j xs)

theorem Away.left {p : Exchange} {xs ys : List Nat} (h : p.Away (xs ++ ys)) :
    p.Away xs :=
  And.intro (fun k => h.1 (List.mem_append_left _ k)) (fun k => h.2 (List.mem_append_left _ k))

theorem Away.right {p : Exchange} {xs ys : List Nat} (h : p.Away (xs ++ ys)) :
    p.Away ys :=
  And.intro (fun k => h.1 (List.mem_append_right _ k)) (fun k => h.2 (List.mem_append_right _ k))

theorem stays {xs : List Nat} (h : p.Away xs) (k : Nat) (m : List.Mem k xs) :
    p.acts k = k := by
  have l : Not (k = p.i) := fun e => h.1 (by rw [<- e]; exact m)
  have r : Not (k = p.j) := fun e => h.2 (by rw [<- e]; exact m)
  simp [acts, swap, l, r]

def action (V : List Ty) : Action V V where
  vars := Assignment.identity V
  names := fun n => .atom (p.acts n)

def term (t : Tm V a) := (p.action V).act t

theorem term_twice (t : Tm V a) : p.term (p.term t) = t := by
  unfold term
  rw [Action.act_comp]
  apply Action.fixed _ _ (fun _ _ => rfl)
  intro n _
  exact congrArg Tm.atom (p.twice n)

theorem lifted (a : Ty) : (p.action V).lift a = p.action (a :: V) := by
  apply Action.ext
  next => intro _ i; cases i <;> rfl
  next => intro n; rfl

theorem term_mem (t : Tm V a) (n : Nat) :
    List.Mem (p.acts n) (p.term t).support <-> List.Mem n t.support := by
  induction t with
  | var => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | atom k =>
    change List.Mem (p.acts n) [p.acts k] <-> List.Mem n [k]
    exact List.mem_singleton.trans ((Iff.intro
      (fun e => by simpa only [twice] using congrArg p.acts e)
      (congrArg p.acts)).trans List.mem_singleton.symm)
  | app _ _ ih jh => exact List.mem_append.trans ((or_congr ih jh).trans List.mem_append.symm)
  | lam t ih =>
    unfold term
    rw [Action.act, lifted]
    exact ih

def env (e : Subst V K) : Subst V K := fun _ x => p.term (e _ x)

theorem push_eq (x : Tm K a) (e : Subst V K) :
    p.env (push x e) = push (p.term x) (p.env e) := by
  funext _ i
  cases i <;> rfl

theorem fixedEnv (e : Subst V K) (h : p.Away (Assignment.support e)) :
    p.env e = e := by
  funext s i
  have avoids : p.Away (e s i).support :=
    And.intro ((Assignment.avoids_iff e _).mp h.1 s i) ((Assignment.avoids_iff e _).mp h.2 s i)
  exact Action.fixed _ _ (fun _ _ => rfl) (fun n m => congrArg Tm.atom (p.stays avoids n m))

def val (x : SyntaxValue K a) : SyntaxValue K a :=
  Quotient.lift (fun t => Quotient.mk _ (p.term t))
    (fun _ _ h => Quotient.sound (Conv.act (p.action K) h)) x

theorem val_twice (x : SyntaxValue K a) : p.val (p.val x) = x := by
  induction x using Quotient.inductionOn with
  | _ t => exact congrArg (Quotient.mk _) (p.term_twice t)

theorem eval (t : Tm V a) (h : p.Away t.support) (e : Subst V K) :
    value (p.env e) t = p.val (value e t) := by
  have same : (p.action V).act t = t :=
    Action.fixed _ _ (fun _ _ => rfl) (fun n m => congrArg Tm.atom (p.stays h n m))
  have eq : image (p.env e) t = p.term (image e t) := by
    conv => lhs; arg 2; rw [<- same]
    unfold image term
    rw [Action.act_comp, Action.act_comp]
    rfl
  exact congrArg (Quotient.mk _) eq

theorem apart {x : SyntaxValue K .name} {y : SyntaxValue K a} (h : Apart x y) :
    Apart (p.val x) (p.val y) := by
  cases h; rename_i n h
  cases h; rename_i t h
  rw [h.1, h.2.1]
  exact Exists.intro (p.acts n) (Exists.intro (p.term t)
    (And.intro rfl (And.intro rfl (fun m => h.2.2 ((p.term_mem t n).mp m)))))

theorem generic (P Q : Nat -> Prop) (same : forall n, Q (p.acts n) = P n) :
    Generic Q = Generic P := by
  apply propext
  constructor <;> intro h <;> cases h <;> rename_i xs all
  all_goals
    refine Exists.intro (p.i :: p.j :: xs) ?_
    intro n hn
    have hi : Not (n = p.i) := fun e => hn (by rw [e]; exact .head _)
    have hj : Not (n = p.j) := fun e => hn (by rw [e]; exact .tail _ (.head _))
    have eq := same n
    simp only [acts, swap, ite_eq_right hi, ite_eq_right hj] at eq
    have claim := all n (fun m => hn (.tail _ (.tail _ m)))
    first | exact eq.mp claim | exact eq.mpr claim

end Exchange

def bodyNames {V : List Ty} : Body S V -> List Nat
  | .call _ t | .test _ t => t.support
  | .eq x y => x.support ++ y.support
  | .guard _ t d => t.support ++ bodyNames d
  | .both l r | .either l r => bodyNames l ++ bodyNames r
  | .all _ d | .ex _ d | .nabla d => bodyNames d

def blockNames {T : List Ty} : Rows (fun a => Body S [a]) T -> List Nat
  | .nil => []
  | .cons d ds => bodyNames d ++ blockNames ds

def names {V : List Ty} : Formula V -> List Nat
  | .bot => []
  | .rel _ t => t.support
  | .eq x y | .fresh x y => x.support ++ y.support
  | .conj l r | .disj l r | .imp l r => names l ++ names r
  | .all _ d | .ex _ d | .nabla d => names d
  | .fix _ d _ t => blockNames d ++ t.support

variable {M : Model K} {p : Exchange}

def Respects (M : Model K) (p : Exchange) :=
  forall {s : Ty} (k : Nat) (w : World M) (x : SyntaxValue K s),
    M.test k w (p.val x) = M.test k w x

def SupportedModel (M : Model K) (xs : List Nat) :=
  forall p : Exchange, p.Away xs -> Respects M p

namespace Exchange

theorem row {T : List Ty} (d : Rows (fun a => Body S [a]) T) (h : p.Away (blockNames d))
    (i : Var T a) : p.Away (bodyNames (d.get i)) := by
  induction i with
  | head => cases d; exact Away.left h
  | tail _ _ ih => cases d; exact ih _ (Away.right h)

variable (p)

theorem equality (x y : SyntaxValue K a) : (p.val x = p.val y) = (x = y) :=
  propext (Iff.intro (fun h => by simpa only [val_twice] using congrArg p.val h) (congrArg p.val))

theorem freshness (x : SyntaxValue K .name) (y : SyntaxValue K a) :
    Apart (p.val x) (p.val y) = Apart x y := by
  exact propext (Iff.intro (fun h => by simpa only [val_twice] using p.apart h) (p.apart))

theorem every (P Q : Tm K a -> Prop) (h : forall x, Q (p.term x) = P x) :
    (forall x, Q x) = (forall x, P x) := by
  apply propext
  constructor
  next => exact fun q x => (h x).mp (q _)
  next =>
    intro k x
    have eq := h (p.term x)
    rw [term_twice] at eq
    exact eq.mpr (k _)

theorem someTerm (P Q : Tm K a -> Prop) (h : forall x, Q (p.term x) = P x) :
    (exists x, Q x) = (exists x, P x) := by
  apply propext
  constructor
  next =>
    intro k; cases k; rename_i x hx
    have eq := h (p.term x)
    rw [term_twice] at eq
    exact Exists.intro _ (eq.mp hx)
  next =>
    intro k; cases k; rename_i x hx
    exact Exists.intro _ ((h x).mpr hx)

def slot : Input K S -> Input K S
  | .atSlot i x => .atSlot i (p.val x)

theorem slot_twice (x : Input K S) : p.slot (p.slot x) = x := by
  cases x; simp only [slot, val_twice]

def turn (R : Relation M.frame (Input K S)) : Relation M.frame (Input K S) where
  holds := fun w x => R.holds w (p.slot x)
  future := fun le => R.future le

theorem body (ok : Respects M p) (d : Body S V) (h : p.Away (bodyNames d))
    (R : Relation M.frame (Input K S)) (w : World M) (e : Subst V K) :
    Body.holds M R w (p.env e) d = Body.holds M (p.turn R) w e d := by
  induction d generalizing w with
  | call i t => rw [Body.holds, Body.holds, eval _ t h]; rfl
  | test k t => rw [Body.holds, Body.holds, eval _ t h, ok]
  | eq x y => rw [Body.holds, Body.holds, eval _ x h.left, eval _ y h.right, equality]
  | both _ _ ih jh | either _ _ ih jh =>
    simp only [Body.holds, ih h.left, jh h.right]
  | guard k t d ih => simp only [Body.holds, eval _ t h.left, ok k, ih h.right]
  | all a d ih =>
    rw [Body.holds, Body.holds]
    apply forall_congr; intro v
    apply forall_congr; intro _
    apply p.every; intro x
    rw [<- push_eq]; exact ih h v _
  | ex a d ih =>
    rw [Body.holds, Body.holds]
    apply p.someTerm; intro x
    rw [<- push_eq]; exact ih h w _
  | nabla d ih =>
    rw [Body.holds, Body.holds]
    apply p.generic; intro n
    have same := ih h w (push (.atom n) e)
    rw [push_eq] at same
    exact same

theorem step (ok : Respects M p) (d : Block S) (h : p.Away (blockNames d))
    (R : Relation M.frame (Input K S)) (w : World M) (x : Input K S) :
    ((Body.operator M d).step R).holds w (p.slot x) =
      ((Body.operator M d).step (p.turn R)).holds w x := by
  cases x with
  | atSlot i x =>
    induction x using Quotient.inductionOn with
    | _ t =>
      have moved := p.body ok (d.get i) (row d h i) R w (push t empty)
      rw [push_eq, fixedEnv p empty (And.intro (fun m => nomatch m) (fun m => nomatch m))] at moved
      exact moved

/-- The operator commutes with the swap. Induct into the swapped least
solution and coinduct from the swapped greatest solution. -/
theorem solution (ok : Respects M p) (d : Block S) (h : p.Away (blockNames d))
    (k : Kind) (w : World M) (x : Input K S) :
    (Body.solution M k d).holds w (p.slot x) = (Body.solution M k d).holds w x := by
  let op := Body.operator M d
  cases k with
  | least =>
    have incl : Below op.least (p.turn op.least) := by
      apply op.inductionRule
      intro u y hy
      rw [<- p.step ok d h op.least u y] at hy
      exact op.foldLeast _ _ hy
    exact propext (Iff.intro (fun a => by
      have b : op.least.holds w (p.slot (p.slot x)) := incl _ _ a
      rw [slot_twice] at b
      exact b) (incl w x))
  | greatest =>
    have incl : Below (p.turn op.greatest) op.greatest := by
      apply op.coinductionRule
      intro u y hy
      rw [<- p.step ok d h op.greatest u y]
      exact op.unfoldGreatest _ _ hy
    exact propext (Iff.intro (incl w x) (fun a => incl w (p.slot x) (by
      change op.greatest.holds w (p.slot (p.slot x))
      rw [slot_twice]
      exact a)))

theorem forces (ok : Respects M p) (A : Formula V) (h : p.Away (names A))
    (w : World M) (e : Subst V K) :
    Forces M w (p.env e) A = Forces M w e A := by
  induction A generalizing w with
  | bot => rfl
  | rel k t => rw [Forces, Forces, eval _ t h, ok]
  | eq x y => rw [Forces, Forces, eval _ x h.left, eval _ y h.right, equality]
  | fresh x y => rw [Forces, Forces, eval _ x h.left, eval _ y h.right, freshness]
  | fix k d i t =>
    rw [Forces, Forces, eval _ t h.right]
    exact p.solution ok d h.left k w (.atSlot i (value e t))
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh =>
    simp only [Forces, ih h.left, jh h.right]
  | all a d ih =>
    rw [Forces, Forces]
    apply forall_congr; intro v
    apply forall_congr; intro _
    apply p.every; intro x
    rw [<- push_eq]; exact ih h v _
  | ex a d ih =>
    rw [Forces, Forces]
    apply p.someTerm; intro x
    rw [<- push_eq]; exact ih h w _
  | nabla d ih =>
    rw [Forces, Forces]
    apply p.generic; intro n
    have same := ih h w (push (.atom n) e)
    rw [push_eq] at same
    exact same

end Exchange

/-- One representative is enough when it avoids the shared finite support
of the model tests, all equations and the parameter assignment. -/
theorem oneFresh {xs : List Nat} (ok : SupportedModel M xs) (w : World M) (e : Subst V K)
    (A : Formula (.name :: V)) (n : Nat)
    (fresh : Not (List.Mem n (xs ++ names A ++ Assignment.support e))) :
    Forces M w e (.nabla A) <-> Forces M w (push (.atom n) e) A := by
  rw [Forces]
  refine Generic.oneFresh ?_ fresh
  intro i j hi hj
  let p : Exchange := Exchange.mk i j
  have away : p.Away (xs ++ names A ++ Assignment.support e) := And.intro hi hj
  have same := p.forces (ok p away.left.left) A away.left.right w (push (.atom i) e)
  have atom : p.term (Tm.atom (V := K) i) = .atom j := by
    change Tm.atom (V := K) (swap i j i) = .atom j
    simp [swap]
  rw [Exchange.push_eq, atom, p.fixedEnv e away.right] at same
  exact Iff.of_eq same.symm

/-- The same representative works for every formula in a finite block.
This includes names that occur only in a different branch. -/
theorem sharedFresh {xs : List Nat} (ok : SupportedModel M xs) (w : World M) (e : Subst V K)
    (L : List (Formula (.name :: V))) (n : Nat)
    (fresh : Not (List.Mem n (xs ++ L.flatMap names ++ Assignment.support e))) :
    (forall A, List.Mem A L -> Forces M w e (.nabla A)) <->
    (forall A, List.Mem A L -> Forces M w (push (.atom n) e) A) := by
  have law : forall A, List.Mem A L ->
      (Forces M w e (.nabla A) <-> Forces M w (push (.atom n) e) A) := by
    intro A ha
    apply oneFresh ok
    intro h
    apply fresh
    rcases List.mem_append.mp h with h|h
    next =>
      apply List.mem_append_left
      rcases List.mem_append.mp h with h|h
      next => exact List.mem_append_left _ h
      next =>
        exact List.mem_append_right _
          (List.mem_flatMap.mpr (Exists.intro A (And.intro ha h)))
    next => exact List.mem_append_right _ h
  exact Iff.intro (fun all a m => (law a m).mp (all a m))
    (fun all a m => (law a m).mpr (all a m))

/-- A model that singles out one name. Its test has a nonempty support
even when the formula and its environment mention no literal names. -/
def markedTest (n : Nat) : {s : Ty} -> SyntaxValue [] s -> Prop
  | .name, x => x = Quotient.mk _ (.atom n)
  | .obj, _ | .code, _ | .arr _ _, _ => False

def marked (n : Nat) : Model [] where
  frame :=
    { World := Unit
      le := fun _ _ => True
      refl := fun _ => True.intro
      trans := fun _ h => h }
  test := fun _ _ x => markedTest n x
  future := fun _ h => h

theorem markedSupported (n : Nat) : SupportedModel (marked n) [n] := by
  intro p h s k w x
  cases s with
  | name =>
    have fixed : p.val (Quotient.mk (conversion [] .name) (.atom n)) =
        Quotient.mk _ (.atom n) :=
      congrArg (fun m => Quotient.mk (conversion [] .name) (.atom m)) (p.stays h n (.head _))
    have eq := p.equality x (Quotient.mk _ (.atom n))
    rw [fixed] at eq
    exact eq
  | _ => rfl

def probe : Formula [.name] := .rel 0 (.var (.head Ty.name))

theorem modelSupportNeeded :
    Forces (marked 0) () (push (.atom 0) empty) probe /\
    Not (Forces (marked 0) () empty (.nabla probe)) := by
  refine And.intro rfl ?_
  have outside : Not (List.Mem 1 [0]) := fun h => Nat.succ_ne_zero _ (List.mem_singleton.mp h)
  rw [oneFresh (markedSupported 0) () empty probe 1 outside]
  intro eq
  have same : Quotient.mk (conversion [] .name) (.atom 1) = Quotient.mk _ (.atom 0) := eq
  have fresh : Apart (Quotient.mk (conversion [] .name) (.atom 1))
      (Quotient.mk (conversion [] .name) (.atom 0)) :=
    Exists.intro 1 (Exists.intro (.atom 0) (And.intro rfl (And.intro rfl outside)))
  rw [same] at fresh
  exact apart_irrefl _ fresh

end Logic.Reasoning.Higher.Nominal
