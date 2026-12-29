import Logic.Reasoning.Adequacy.Quantified.Formation
import Logic.Reasoning.Adequacy.Quantified.Basics
import Logic.Reasoning.Specification.Indexed.History

/-! Exact reconstruction of the typed mixed history from its raw tree.
This bridge does not run the typed decoder or require an SL proof. -/
namespace Logic.Reasoning.Adequacy.Quantified.Mixed

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Specification.Indexed Specification.Indexed.Mixed
open BinderTrial (Bits)

variable {S : Logic.HigherOrder.Signature} {a : Nat -> Nat}
  {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}
  {s h p g : Bits}

theorem type_iff : TypeOK a s <-> exists t : Ty a, s = data t :=
  (Types.supported a _).trans (Formation.finite_iff (m := .free) a s)

theorem member_iff {n : List (Ty a)} :
    Member (data n) s <-> exists t, List.Mem t n /\ s = data t := by
  induction n generalizing s with
  | nil =>
    constructor
    . intro h; change Member (leaf 0) _ at h; cases h
    . intro x; let .intro _ (.intro m _) := x; cases m
  | cons t n ih =>
    change Member (fork (data t) (data n)) _ <-> _
    constructor
    . intro h
      cases h with
      | head => exact .intro t (.intro (.head _) rfl)
      | tail _ m =>
        let .intro u (.intro hit eq) := ih.mp m
        exact .intro u (.intro (.tail _ hit) eq)
    . intro h
      let .intro u (.intro m e) := h
      cases m with
      | head => subst s; exact .head _ _
      | tail _ hit => exact .tail _ (ih.mpr (.intro u (.intro hit e)))

theorem scope_iff : Scope a g <-> exists ts : List (Ty a), g = data ts := by
  constructor
  . intro h
    induction h with
    | nil => exact .intro [] rfl
    | cons t _ ih =>
      let .intro x eq := type_iff.mp t
      let .intro xs es := ih
      subst_vars
      exact .intro (x :: xs) rfl
  . intro e
    let .intro ts eq := e
    subst g
    clear e
    induction ts with
    | nil => exact .nil
    | cons t _ ih => exact .cons (type_iff.mpr (.intro t rfl)) ih

theorem encode (w : History S N P G) :
    Well S.arity (data N) (data w) (data P) (data G) := by
  induction w with
  | empty => exact .empty
  | ordinary s _ ih => exact .ordinary ih (type_iff.mpr (.intro s rfl))
  | fresh s allowed _ ih =>
    exact .fresh ih (type_iff.mpr (.intro s rfl)) (member_iff.mpr (.intro s (.intro allowed rfl)))
  | predicate k _ ih => exact .predicate ih (scope_iff.mpr (.intro k rfl))

def Reconstruct (S : Logic.HigherOrder.Signature) (N : List (Ty S.arity))
    (h p g : Bits) :=
  exists P G, exists w : History S N P G, h = data w /\ p = data P /\ g = data G

theorem reconstruct (ok : Well S.arity (data N) h p g) : Reconstruct S N h p g := by
  induction ok with
  | empty => exact .intro [] (.intro [] (.intro .empty (.intro rfl (.intro rfl rfl))))
  | ordinary _ ty ih =>
    let .intro P (.intro G (.intro w (.intro he (.intro pe ge)))) := ih
    let .intro t eq := type_iff.mp ty
    subst_vars
    exact .intro _ (.intro _ (.intro (.ordinary t w) (.intro rfl (.intro rfl rfl))))
  | fresh _ _ allowed ih =>
    let .intro P (.intro G (.intro w (.intro he (.intro pe ge)))) := ih
    let .intro t (.intro m eq) := member_iff.mp allowed
    subst_vars
    exact .intro _ (.intro _ (.intro (.fresh t m w) (.intro rfl (.intro rfl rfl))))
  | predicate _ ks ih =>
    let .intro P (.intro G (.intro w (.intro he (.intro pe ge)))) := ih
    let .intro ts eq := scope_iff.mp ks
    subst_vars
    exact .intro _ (.intro _ (.intro (.predicate ts w) (.intro rfl (.intro rfl rfl))))

theorem raw_iff (S : Logic.HigherOrder.Signature) (N : List (Ty S.arity)) (h p g : Bits) :
    Proved S.arity (history (data N) h p g) <-> Reconstruct S N h p g := by
  rw [well_iff]
  constructor
  . exact reconstruct
  . intro witness
    let .intro P (.intro G (.intro w (.intro he (.intro pe ge)))) := witness
    subst_vars
    exact encode w

theorem typed_iff :
    Proved S.arity (history (data N) h (data P) (data G)) <->
      exists w : History S N P G, h = data w := by
  rw [raw_iff]
  constructor
  . intro ok
    let .intro _ (.intro _ (.intro w (.intro he (.intro pe ge)))) := ok
    cases Basics.data_inj pe
    cases Basics.data_inj ge
    exact .intro w he
  . intro ok
    let .intro w he := ok
    exact .intro _ (.intro _ (.intro w (.intro he (.intro rfl rfl))))

end Logic.Reasoning.Adequacy.Quantified.Mixed
