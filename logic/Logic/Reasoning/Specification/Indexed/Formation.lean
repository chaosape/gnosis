import Logic.Reasoning.Specification.Indexed.Reuse

/-! Type formation on raw indexed trees. The theory contains exactly
the requested arity facts. These are computed from the supplied
signature, never from an untrusted type or proof. -/

namespace Logic.Reasoning.Specification.Indexed.Formation
open Higher.Horn Higher.Horn.Algebra BinderTrial
open Propositional.Internal (num next)
variable {X : Type} [Algebra X]

def natural (x : X) := pair (leaf 0) x
def arity (c n : X) := pair (leaf 1) (pair c n)
def typeOf (x : X) := pair (leaf 2) x
def vector (n xs : X) := pair (leaf 3) (pair n xs)
def base (x : X) := pair tip x
def fn (x y : X) := fork (leaf 0) (fork x y)
def con (c xs : X) := fork (base (next c)) xs

def core : Program :=
  let step : Program := .bind (.need (natural (.var 0)) (.head (natural (next (.var 0)))))
  let ground : Program := .bind (.need (natural (.var 0)) (.head (typeOf (base (.var 0)))))
  let arrow : Program := .bind (.bind (.need (typeOf (.var 1)) (.need (typeOf (.var 0))
    (.head (typeOf (fn (.var 1) (.var 0)))))))
  let applyCon : Program := .bind (.bind (.bind (.need (arity (.var 2) (.var 1))
    (.need (vector (.var 1) (.var 0)) (.head (typeOf (con (.var 2) (.var 0))))))))
  let cons : Program := .bind (.bind (.bind (.need (typeOf (.var 2))
    (.need (vector (.var 1) (.var 0))
      (.head (vector (next (.var 1)) (fork (.var 2) (.var 0))))))))
  .alt (.head (natural tip)) (.alt step (.alt ground (.alt arrow (.alt applyCon
    (.alt (.head (vector tip (leaf 0))) cons)))))

def program (a : Nat -> Nat) : List Nat -> Program
  | [] => core
  | c :: cs => .alt (.head (arity (num c) (num (a c)))) (program a cs)

variable {a : Nat -> Nat} {cs : List Nat}

theorem evalNum (n : Nat) :
    (num n : Pattern 0).eval (Fin.elim0 : Fin 0 -> X) = num n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg next ih

theorem program_iff (a : Nat -> Nat) (cs : List Nat) (P : X -> Prop) :
    Closed (program a cs) P <->
    (forall c, List.Mem c cs -> P (arity (num c) (num (a c)))) /\ Closed core P := by
  induction cs with
  | nil => exact Iff.intro (fun h => And.intro (fun _ p => nomatch p) h) And.right
  | cons c cs ih =>
    change P (arity ((num c : Pattern 0).eval Fin.elim0)
      ((num (a c) : Pattern 0).eval Fin.elim0)) /\ Closed (program a cs) P <-> _
    rw [evalNum, evalNum, ih]
    constructor
    next =>
      intro h
      refine And.intro ?_ h.2.2
      intro x hx
      cases hx with
      | head => exact h.1
      | tail _ hx => exact h.2.1 x hx
    next =>
      intro h
      exact And.intro (h.1 c (.head _)) (And.intro (fun x hx => h.1 x (.tail _ hx)) h.2)

/-- None marks one type. Some n marks a list of exactly n arguments. -/
inductive Well (a : Nat -> Nat) (cs : List Nat) : Option Nat -> Bits -> Prop where
  | atom (n : Nat) : Well a cs none (leaf n)
  | arrow {x y} : Well a cs none x -> Well a cs none y -> Well a cs none (fn x y)
  | app (c : Nat) {xs} : List.Mem c cs -> Well a cs (some (a c)) xs ->
      Well a cs none (con (num c) xs)
  | nil : Well a cs (some 0) (leaf 0)
  | cons {x n xs} : Well a cs none x -> Well a cs (some n) xs ->
      Well a cs (some (n+1)) (fork x xs)

theorem num_inj : Function.Injective (num (X := Bits)) := by
  intro x y h
  have k := congrArg Propositional.Internal.count h
  simpa only [Propositional.Internal.count_num] using k

inductive Recognized (a : Nat -> Nat) (cs : List Nat) : Bits -> Prop where
  | nat (n : Nat) : Recognized a cs (natural (num n))
  | entry (c : Nat) : List.Mem c cs -> Recognized a cs (arity (num c) (num (a c)))
  | ty {x} : Well a cs none x -> Recognized a cs (typeOf x)
  | args {n x t} : t = num n -> Well a cs (some n) x -> Recognized a cs (vector t x)

theorem closed (a : Nat -> Nat) (cs : List Nat) :
    Closed (program a cs) (Recognized a cs) := by
  apply (program_iff a cs _).mpr
  refine And.intro (fun c h => .entry c h) ?_
  refine And.intro (.nat 0) (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro (.args rfl .nil) ?_)))))
  next => intro x h; cases h with | nat n => exact .nat (n+1)
  next => intro x h; cases h with | nat n => exact .ty (.atom n)
  next =>
    intro x y h k
    cases h; cases k
    exact .ty (.arrow (by assumption) (by assumption))
  next =>
    intro c n xs h k
    cases h with
    | entry c hc =>
      cases k with
      | args e hx =>
        cases num_inj e
        exact .ty (.app c hc hx)
  next =>
    intro x n xs h k
    cases h with
    | ty hx =>
      cases k with
      | args e hxs => cases e; exact .args rfl (.cons hx hxs)

def goal (x : Bits) : Option Nat -> Bits
  | none => typeOf x
  | some n => vector (num n) x

theorem well_iff {m : RMode} {i : Option Nat} {x : Bits} :
    Higher.Derives m [] (ask (program a cs) (goal x i)) <-> Well a cs i x := by
  constructor
  next =>
    intro h
    have k := sound (closed a cs) h
    cases i with
    | none => cases k; assumption
    | some n =>
      cases k with
      | args e hx => cases num_inj e; exact hx
  next =>
    intro h
    have r := (program_iff a cs _).mp (groundRules (program a cs) m (V := []) [])
    induction h with
    | atom n =>
      apply r.2.2.2.1 (num n)
      induction n with
      | zero => exact r.2.1
      | succ n ih => exact r.2.2.1 (num n) ih
    | arrow _ _ ih jh => exact r.2.2.2.2.1 _ _ ih jh
    | app c hc _ ih => exact r.2.2.2.2.2.1 _ _ _ (r.1 c hc) ih
    | nil => exact r.2.2.2.2.2.2.1
    | cons _ _ ih jh => exact r.2.2.2.2.2.2.2 _ _ _ ih jh

end Logic.Reasoning.Specification.Indexed.Formation
