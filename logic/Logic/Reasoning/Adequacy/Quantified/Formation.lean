import Logic.Reasoning.Adequacy.Quantified.Representation
import Logic.Reasoning.Specification.Indexed.Formation

/-! An arbitrary signature need not have a finite presentation. Select
a finite list of constructor identifiers and ask R to check an arbitrary
tree against just those arity facts. Every well-formed type has such
a list. No limit on arities or on the signature is needed. -/

namespace Logic.Reasoning.Adequacy.Quantified.Formation
open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Specification.Indexed Specification.Indexed.Formation
open Specification.Propositional.Internal (num)
open BinderTrial (Bits)
variable {a : Nat -> Nat} {cs : List Nat} {n : Nat}

def symbols : Ty a -> List Nat
  | .param i => Fin.elim0 i
  | .base _ => []
  | .arrow x y => symbols x ++ symbols y
  | .con c f => c :: (List.ofFn (fun i => symbols (f i))).flatten

def Covered (cs : List Nat) (t : Ty a) := HasSubset.Subset (symbols t) cs

theorem arrow_iff (x y : Ty a) :
    Covered cs (.arrow x y) <-> Covered cs x /\ Covered cs y := by
  unfold Covered
  rw [symbols, List.append_subset]

theorem con_iff (c : Nat) (f : Fin (a c) -> Ty a) :
    Covered cs (.con c f) <-> Membership.mem cs c /\ forall i, Covered cs (f i) := by
  unfold Covered
  rw [symbols, List.cons_subset]
  apply and_congr_right
  intro _
  constructor
  next =>
    intro h i k hk
    exact h (List.mem_flatten.mpr (Exists.intro _ (And.intro
      (List.mem_ofFn.mpr (Exists.intro i rfl)) hk)))
  next =>
    intro h k hk
    cases List.mem_flatten.mp hk; rename_i l p
    cases List.mem_ofFn.mp p.1; rename_i i eq
    subst l
    exact h i p.2

def args (f : Fin n -> Ty a) : Bits := tree (packFin n (fun i => putTy (f i)))

def Image (a : Nat -> Nat) (cs : List Nat) (x : Bits) : Option Nat -> Prop
  | none => exists t : Ty a, Covered cs t /\ x = data t
  | some n => exists f : Fin n -> Ty a, (forall i, Covered cs (f i)) /\ x = args f

theorem reconstruct {i : Option Nat} {x : Bits} (h : Well a cs i x) :
    Image a cs x i := by
  induction h with
  | atom n => exact Exists.intro (.base n) (And.intro (fun _ hm => nomatch hm) rfl)
  | arrow _ _ ih jh =>
    cases ih; rename_i t ht
    cases jh; rename_i u hu
    refine Exists.intro (.arrow t u)
      (And.intro ((arrow_iff t u).mpr (And.intro ht.1 hu.1)) ?_)
    rw [ht.2, hu.2]
    rfl
  | app c hc _ ih =>
    cases ih; rename_i f hf
    refine Exists.intro (.con c f)
      (And.intro ((con_iff c f).mpr (And.intro hc hf.1)) ?_)
    rw [hf.2]
    rfl
  | nil => exact Exists.intro Fin.elim0 (And.intro (fun i => Fin.elim0 i) rfl)
  | @cons x n xs _ _ ih jh =>
    cases ih; rename_i t ht
    cases jh; rename_i f hf
    refine Exists.intro (Fin.cases t f) (And.intro ?_ ?_)
    next =>
      intro i
      cases i using Fin.cases with
      | zero => exact ht.1
      | succ j => exact hf.1 j
    rw [ht.2, hf.2]
    rfl

theorem vectorIntro (f : Fin n -> Ty a) (h : forall i, Well a cs none (data (f i))) :
    Well a cs (some n) (args f) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    exact .cons (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem introduce (t : Ty a) (h : Covered cs t) : Well a cs none (data t) := by
  induction t with
  | param i => exact Fin.elim0 i
  | base s => exact .atom s
  | arrow x y ih jh =>
    have k := (arrow_iff x y).mp h
    exact .arrow (ih k.1) (jh k.2)
  | con c f ih =>
    have k := (con_iff c f).mp h
    exact .app c k.1 (vectorIntro f (fun i => ih i (k.2 i)))

def formed (a : Nat -> Nat) (cs : List Nat) (x : Bits) :=
  Higher.Horn.ask (program a cs) (typeOf x)

theorem formed_iff {m : RMode} {x : Bits} :
    Higher.Derives m [] (formed a cs x) <->
      exists t : Ty a, Covered cs t /\ x = data t := by
  rw [formed, show typeOf x = goal x none from rfl, well_iff]
  constructor
  next => exact fun h => reconstruct h
  next =>
    intro h
    cases h; rename_i t ht
    rw [ht.2]
    exact introduce t ht.1

theorem finite_iff {m : RMode} (a : Nat -> Nat) (x : Bits) :
    (exists cs, Higher.Derives m [] (formed a cs x)) <-> exists t : Ty a, x = data t := by
  constructor
  next =>
    intro h
    cases h; rename_i cs h
    cases formed_iff.mp h; rename_i t ht
    exact Exists.intro t ht.2
  next =>
    intro h
    cases h; rename_i t ht
    exact Exists.intro (symbols t) (formed_iff.mpr
      (Exists.intro t (And.intro (fun _ p => p) ht)))

/-- For an already quoted type the only extra obligation is the
presence of every constructor in the selected part of the signature. -/
theorem covered_iff {m : RMode} (t : Ty a) :
    Higher.Derives m [] (formed a cs (data t)) <-> Covered cs t := by
  rw [formed_iff]
  constructor
  next =>
    intro h
    cases h; rename_i u hu
    have eq := congrArg recover hu.2
    rw [data, data, recover_tree, recover_tree] at eq
    have same : t = u := Option.some.inj
      (by rw [<- roundTrip t, <- roundTrip u, eq])
    rw [same]
    exact hu.1
  next => exact fun h => Exists.intro t (And.intro h rfl)

/- A type with an empty argument vector detects exactly the nullary
constructors. Thus even distinguishing well-formed types would require
the ability to recover arbitrary subsets of Nat. -/
def emptyCon (c : Nat) := tree (.pair (.nat (c+1)) (.nat 0))

theorem nullary_iff (a : Nat -> Nat) (c : Nat) :
    (exists t : Ty a, emptyCon c = data t) <-> a c = 0 := by
  constructor
  next =>
    intro h
    cases h; rename_i t ht
    have k := congrArg recover ht
    rw [emptyCon, data, recover_tree, recover_tree] at k
    have u : getTy a (.pair (.nat (c+1)) (.nat 0)) = some t := by
      rw [k]
      exact roundTrip t
    cases eq : a c with
    | zero => rfl
    | succ n => simp [getTy, eq, getTypes] at u
  next =>
    intro h
    let f : Fin (a c) -> Ty a := fun i => .base i.val
    refine Exists.intro (.con c f) ?_
    have e : forall (n : Nat) (v : Fin n -> Code), n = 0 -> packFin n v = .nat 0 := by
      intro n v eq
      subst n
      rfl
    change tree _ = tree (.pair (.nat (c+1)) (packFin _ (fun i => putTy (f i))))
    rw [e _ _ h]

private def index (x y : Nat) := (x+y) * (x+y) + x

private theorem index_lt {x y u v : Nat} (h : x+y < u+v) : index x y < index u v := by
  have k := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at k
  unfold index
  omega

private theorem index_inj {x y u v : Nat} (h : index x y = index u v) :
    x = u /\ y = v := by
  have s : x + y = u + v := Nat.le_antisymm
    (Nat.le_of_not_lt (fun k => (Nat.ne_of_lt (index_lt k)) h.symm))
    (Nat.le_of_not_lt (fun k => (Nat.ne_of_lt (index_lt k)) h))
  unfold index at h
  rw [s] at h
  omega

private def rank : List Nat -> Nat
  | [] => 0
  | x :: xs => index x (rank xs) + 1

private theorem rank_inj : Function.Injective rank := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> intro h <;> first | rfl | cases h
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => intro h; cases h
    | cons y ys =>
      intro h
      have k := index_inj (Nat.succ.inj h)
      exact congr (congrArg List.cons k.1) (ih k.2)

/-- Impossibility is for one finite presentation per arbitrary arity
function with no further access to that function. The predicate need
not be computable. This does not constrain supported signatures, or
queries supplied with fresh finite slices. -/
theorem noUniformTable (table : (Nat -> Nat) -> List Nat) (accept : List Nat -> Bits -> Prop) :
    Not (forall a x, accept (table a) x <-> exists t : Ty a, x = data t) := by
  classical
  intro h
  let test (n : Nat) := exists w, rank w = n /\ accept w (emptyCon n)
  let d (n : Nat) := if test n then 1 else 0
  let k := rank (table d)
  have same : test k <-> d k = 0 := by
    rw [<- nullary_iff, <- h]
    constructor
    next =>
      intro p
      cases p; rename_i w hw
      have e : w = table d := rank_inj hw.1
      rw [<- e]
      exact hw.2
    next => exact fun p => Exists.intro (table d) (And.intro rfl p)
  by_cases p : test k
  next => have bad := same.mp p; simp [d, p] at bad
  next => exact p (same.mpr (by simp [d, p]))

end Logic.Reasoning.Adequacy.Quantified.Formation
