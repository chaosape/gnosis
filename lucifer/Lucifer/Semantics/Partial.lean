import Lucifer.Syntax

namespace Lucifer
open Formula

/-- A partial commutative monoid and an arbitrary predicate for each atom.
    Join x y r means that x and y compose and their result is r.
    Reassociation must produce the intermediate join on the other side. -/
structure PartialModel where
  Resource : Type
  unit : Resource
  Join : Resource -> Resource -> Resource -> Prop
  unique : forall {x y r s}, Join x y r -> Join x y s -> r = s
  leftId : forall x r, Join unit x r <-> r = x
  comm : forall {x y r}, Join x y r -> Join y x r
  reassoc : forall {x y z xy r}, Join x y xy -> Join xy z r ->
    Exists fun yz => Join y z yz /\ Join x yz r
  val : Nat -> Resource -> Prop

namespace PartialModel
variable (M : PartialModel)

def Compatible (x y : M.Resource) : Prop := Exists fun r => M.Join x y r

/-- Commutativity supplies the reverse direction, including definedness. -/
theorem reassocLeft {x y z yz r : M.Resource} (h : M.Join y z yz) (k : M.Join x yz r) :
    Exists fun xy => M.Join x y xy /\ M.Join xy z r := by
  let .intro xy (.intro hyx hz) := M.reassoc (M.comm h) (M.comm k)
  exact .intro xy (.intro (M.comm hyx) (M.comm hz))

abbrev Pred := M.Resource -> Prop

def emp : M.Pred := fun r => r = M.unit

def star (P Q : M.Pred) : M.Pred :=
  fun r => Exists fun x => Exists fun y => M.Join x y r /\ P x /\ Q y

theorem starIntro {P Q : M.Pred} {x y r : M.Resource}
    (j : M.Join x y r) (hx : P x) (hy : Q y) : M.star P Q r :=
  .intro x (.intro y (.intro j (.intro hx hy)))

theorem starCases {P Q : M.Pred} {r : M.Resource} {goal : Prop}
    (h : M.star P Q r)
    (k : forall x y, M.Join x y r -> P x -> Q y -> goal) : goal := by
  let .intro x (.intro y (.intro j pair)) := h
  exact k x y j pair.left pair.right

/-- Only defined extensions impose an obligation on the consequent. -/
def wand (P Q : M.Pred) : M.Pred :=
  fun r => forall x s, M.Join x r s -> P x -> Q s

theorem residual (P Q R : M.Pred) :
    (forall r, M.star P Q r -> R r) <-> (forall y, Q y -> M.wand P R y) := by
  constructor
  . exact fun h y hy x s j hx => h s (M.starIntro j hx hy)
  . intro h r hr
    exact M.starCases hr (fun x y j hx hy => h y hy x r j hx)

theorem star_comm (P Q : M.Pred) : M.star P Q = M.star Q P := by
  funext r
  apply propext
  constructor <;> intro h <;> apply M.starCases h <;>
    exact fun _ _ j hx hy => M.starIntro (M.comm j) hy hx

theorem star_assoc (P Q R : M.Pred) :
    M.star (M.star P Q) R = M.star P (M.star Q R) := by
  funext r
  apply propext
  constructor
  . intro h
    apply M.starCases h
    intro xy z k hxy hz
    apply M.starCases hxy
    intro x y j hx hy
    let .intro yz (.intro a b) := M.reassoc j k
    exact M.starIntro b hx (M.starIntro a hy hz)
  . intro h
    apply M.starCases h
    intro x yz k hx hyz
    apply M.starCases hyz
    intro y z j hy hz
    let .intro xy (.intro a b) := M.reassocLeft j k
    exact M.starIntro b (M.starIntro a hx hy) hz

theorem emp_star (P : M.Pred) : M.star M.emp P = P := by
  funext r
  apply propext
  constructor
  . intro h
    apply M.starCases h
    intro x y j hx hy
    rw [show x = M.unit from hx] at j
    rw [(M.leftId y r).mp j]
    exact hy
  . exact fun h => M.starIntro ((M.leftId r r).mpr rfl) rfl h

def interp : Formula -> M.Pred
  | atom n => M.val n
  | one => M.emp
  | A ** B => M.star (interp A) (interp B)
  | A -o B => M.wand (interp A) (interp B)
  | A & B => fun r => interp A r /\ interp B r
  | plus A B => fun r => interp A r \/ interp B r
  | top => fun _ => True
  | zero => fun _ => False
  | bang A => fun r => r = M.unit /\ interp A r

def context : Context -> M.Pred
  | [] => M.emp
  | A :: G => M.star (M.interp A) (context G)

/-- Sequent validity in a single model is inclusion of resource predicates. -/
def Valid (G : Context) (C : Formula) : Prop :=
  forall r, M.context G r -> M.interp C r

/-- In exact resource semantics a reusable context can hold only at the unit. -/
theorem reusableUnit {G : Context} (g : Reusable G) {r : M.Resource}
    (h : M.context G r) : r = M.unit := by
  induction G generalizing r with
  | nil => exact h
  | cons B G ih =>
    let .intro A eq := g (.head _)
    subst B
    apply M.starCases h
    intro x y j hx hy
    rw [show x = M.unit from And.left hx] at j
    exact ((M.leftId y r).mp j).trans (ih g.tail hy)

theorem singleton (A : Formula) : M.context [A] = M.interp A := by
  rw [context, context, star_comm, emp_star]

theorem append (G D : Context) : M.context (G ++ D) = M.star (M.context G) (M.context D) := by
  induction G with
  | nil => simp only [List.nil_append, context, emp_star]
  | cons A G ih => simp only [List.cons_append, context, ih, star_assoc]

theorem perm {G D : Context} (p : G.Perm D) : M.context G = M.context D := by
  induction p with
  | nil => rfl
  | cons A _ ih => rw [context, context, ih]
  | swap A B G =>
    simp only [context]
    rw [<- star_assoc, M.star_comm (M.interp B), star_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end PartialModel
end Lucifer
