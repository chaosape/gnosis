import Logic.Reasoning.Specification.Indexed.Types

/-! Reconstruct the scopes of a raw mixed history inside R. Evidence for
fresh declarations must be obtained from the same permission list at
every depth. Serialized predecessor scopes are checked, never trusted. -/
namespace Logic.Reasoning.Specification.Indexed.Mixed
open Higher.Horn Higher.Horn.Algebra BinderTrial Theory

variable {X : Type} [Algebra X]

def decl (k : Nat) (prior sort h : X) := fork (leaf k) (fork prior (fork sort h))
def allowed (n s : X) := mark 1 (mark 0 (pair n s))
def telescope (g : X) := mark 1 (mark 1 g)
def history (n h p g : X) := mark 1 (mark 2 (pair n (pair h (pair p g))))
def formed (s : X) := mark 0 (Formation.typeOf s)

def permissions : Program :=
  let here : Program := .bind (.bind
    (.head (allowed (fork (.var 1) (.var 0)) (.var 1))))
  let there : Program := .bind (.bind (.bind
    (.need (allowed (.var 1) (.var 0))
      (.head (allowed (fork (.var 2) (.var 1)) (.var 0))))))
  .alt here there

def scopes : Program :=
  .alt (.head (telescope (leaf 0)))
    (.bind (.bind (.need (formed (.var 1)) (.need (telescope (.var 0))
      (.head (telescope (fork (.var 1) (.var 0))))))))

def extensions : Program :=
  let n : Pattern 5 := .var 4
  let h : Pattern 5 := .var 3
  let p : Pattern 5 := .var 2
  let g : Pattern 5 := .var 1
  let s : Pattern 5 := .var 0
  let term : Clause 5 := .head (history n (decl 1 g s h) p (fork s g))
  let fresh : Clause 5 := .need (allowed n s) (.head (history n (decl 2 g s h) p (fork s g)))
  let pred : Clause 5 := .need (telescope s) (.head (history n (decl 3 p s h) (fork s p) g))
  .bind (.bind (.bind (.bind (.bind (.need (history n h p g)
    (.alt (.need (formed s) (.alt term fresh)) pred))))))

def body : Program :=
  .alt permissions (.alt scopes (.alt
    (.bind (.head (history (.var 0) (leaf 0) (leaf 0) (leaf 0)))) extensions))

def program := together Formation.core body

def facts (a : Nat -> Nat) (t : Bits) :=
  exists x, Types.Arity a x /\ t = mark 0 x

def TypeOK (a : Nat -> Nat) (s : Bits) :=
  Holds Formation.core (Types.Arity a) (Formation.typeOf s)

inductive Member : Bits -> Bits -> Prop where
  | head (s n) : Member (fork s n) s
  | tail (t) {s n} : Member n s -> Member (fork t n) s

inductive Scope (a : Nat -> Nat) : Bits -> Prop where
  | nil : Scope a (leaf 0)
  | cons {s g} : TypeOK a s -> Scope a g -> Scope a (fork s g)

inductive Well (a : Nat -> Nat) (n : Bits) : Bits -> Bits -> Bits -> Prop where
  | empty : Well a n (leaf 0) (leaf 0) (leaf 0)
  | ordinary {h p g s} : Well a n h p g -> TypeOK a s ->
      Well a n (decl 1 g s h) p (fork s g)
  | fresh {h p g s} : Well a n h p g -> TypeOK a s -> Member n s ->
      Well a n (decl 2 g s h) p (fork s g)
  | predicate {h p g k} : Well a n h p g -> Scope a k ->
      Well a n (decl 3 p k h) (fork k p) g

inductive Meaning (a : Nat -> Nat) : Bits -> Prop where
  | permit {n s} : Member n s -> Meaning a (mark 0 (pair n s))
  | scope {g} : Scope a g -> Meaning a (mark 1 g)
  | mixed {n h p g} : Well a n h p g -> Meaning a (mark 2 (pair n (pair h (pair p g))))

variable {a : Nat -> Nat} {n h p g s : Bits}

def Lower (a : Nat -> Nat) := Holds Formation.core (Types.Arity a)

theorem closed (a : Nat -> Nat) : Closed body (both (Lower a) (Meaning a)) := by
  refine .intro (.intro ?_ ?_) (.intro (.intro (.scope .nil) ?_) (.intro ?_ ?_))
  . intro s tail
    exact .permit (.head s tail)
  . intro t tail s m
    change Meaning a (mark 0 (pair tail s)) at m
    cases m with | permit m => exact .permit (.tail t m)
  . intro s tail ty m
    change Meaning a (mark 1 tail) at m
    cases m with | scope m => exact .scope (.cons ty m)
  . intro n
    exact .mixed .empty
  . intro n h p g s prior
    change Meaning a (mark 2 (pair n (pair h (pair p g)))) at prior
    cases prior with
    | mixed ok =>
      constructor
      . intro ty
        refine .intro (.mixed (.ordinary ok ty)) ?_
        intro mem
        change Meaning a (mark 0 (pair n s)) at mem
        cases mem with | permit m => exact .mixed (.fresh ok ty m)
      . intro sc
        change Meaning a (mark 1 s) at sc
        cases sc with | scope m => exact .mixed (.predicate ok m)

abbrev Proved (a : Nat -> Nat) := Holds program (facts a)

theorem rules (a : Nat -> Nat) : Closed body (Proved a) :=
  (Theory.rules program (facts a)).2

theorem ty (t : TypeOK a s) : Proved a (formed s) :=
  Theory.lift 0 ((scoped_iff _ _ _).mp (Theory.rules program (facts a)).1)
    (fun x m => .intro x (.intro m rfl)) t

theorem Member.prove (m : Member n s) : Proved a (allowed n s) := by
  induction m with
  | head s n => exact (rules a).1.1 s n
  | tail t _ ih => exact (rules a).1.2 t _ _ ih

theorem Scope.prove (m : Scope a g) : Proved a (telescope g) := by
  induction m with
  | nil => exact (rules a).2.1.1
  | cons t _ ih => exact (rules a).2.1.2 _ _ (ty t) ih

theorem reflect {x : Bits} (d : Proved a (mark 1 x)) : Meaning a x :=
  holds_iff.mp d _ (includeBoth (Theory.rules _ _) (closed a)) (by
    intro _ eq
    let .intro x (.intro m e) := eq
    subst_vars
    exact useEquation m)

theorem allowed_iff : Proved a (allowed n s) <-> Member n s := by
  refine Iff.intro ?_ Member.prove
  intro d
  have k := reflect d
  cases k with | permit ok => exact ok

theorem well_iff : Proved a (history n h p g) <-> Well a n h p g := by
  constructor
  . intro d
    have k := reflect d
    cases k with | mixed ok => exact ok
  . intro ok
    induction ok with
    | empty => exact (rules a).2.2.1 n
    | ordinary _ t ih => exact ((rules a).2.2.2 n _ _ _ _ ih).1 (ty t) |>.1
    | fresh _ t m ih => exact (((rules a).2.2.2 n _ _ _ _ ih).1 (ty t)).2 m.prove
    | predicate _ sc ih => exact ((rules a).2.2.2 n _ _ _ _ ih).2 sc.prove

end Logic.Reasoning.Specification.Indexed.Mixed
