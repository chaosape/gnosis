import Prover.Contracts

/-! A reusable bridge from checked facts to R. A domain supplies the
meaning of an atom and a procedure that returns evidence for that
meaning. A failed check never establishes the negation of an atom.
All user conclusions are derived in R under just the selected facts. -/
namespace Gnosis.Prover.Reasoning.Ground

variable {A : Type}

structure Theory (A : Type) where
  atoms : List (Prod String A)
  claims : Context

def conclusion (names : List String) : Form -> String
  | .atom n => names[n]?.getD s!"slot{n}"
  | .bottom => "bottom"
  | .both a b => "(" ++ conclusion names a ++ " and " ++ conclusion names b ++ ")"
  | .either a b => "(" ++ conclusion names a ++ " or " ++ conclusion names b ++ ")"
  | .arrow a b => "(" ++ conclusion names a ++ " -> " ++ conclusion names b ++ ")"

structure Outline where
  selected : List String
  proof : Submission

def Theory.meaning (t : Theory A) (holds : A -> Prop) (n : Nat) : Prop :=
  match t.atoms[n]? with
  | some (_,a) => holds a
  | none => False

abbrev Oracle (holds : A -> Prop) := (a : A) -> Except String (PLift (holds a))

def Supported (facts : Nat -> Prop) (ctx : Context) :=
  forall e, List.Mem e ctx -> e.2.holds facts

theorem discharge {facts : Nat -> Prop} {ctx : Context} {goal : Form}
    (known : Supported facts ctx) (proved : (close ctx goal).holds facts) : goal.holds facts := by
  induction ctx with
  | nil => exact proved
  | cons x xs ih =>
    exact ih (fun e h => known e (.tail _ h)) (proved (known x (.head _)))

variable {holds : A -> Prop}

private def establish (t : Theory A) (oracle : Oracle holds) :
    (names : List String) -> Except String {ctx : Context // Supported (t.meaning holds) ctx}
  | [] => .ok (.mk [] (fun _ h => nomatch h))
  | x :: xs => do
    let some i := (t.atoms.map Prod.fst).idxOf? x | throw s!"unknown fact '{x}'"
    match hit : t.atoms[i]? with
    | none => throw s!"unknown fact '{x}'"
    | some (_,a) =>
      let .up h <- (oracle a).mapError (fun m => s!"fact '{x}': {m}")
      let .mk ctx rest <- establish t oracle xs
      return .mk ((x,.atom i) :: ctx) (by
        intro e m
        cases m with
        | head =>
          change t.meaning holds i
          unfold Theory.meaning
          rw [hit]
          exact h
        | tail _ r => exact rest _ r)

structure Certified (t : Theory A) (holds : A -> Prop) (o : Outline) where
  lib : Library
  ctx : Context
  known : Supported (t.meaning holds) ctx
  proofs : forall e, List.Mem e t.claims -> Nonempty (Evidence (.mk e.1 e.2 ctx) lib o.proof)

theorem Certified.sound {t : Theory A} {o : Outline} (c : Certified t holds o) :
    Supported (t.meaning holds) t.claims := by
  intro e hit
  let .intro proof := c.proofs e hit
  exact discharge c.known (proof.replay.sound _)

private def verifyAll (lib : Library) (ctx : Context) (o : Outline) :
    (gs : Context) -> Except String (PLift (forall e, List.Mem e gs ->
      Nonempty (Evidence (.mk e.1 e.2 ctx) lib o.proof)))
  | [] => .ok (.up (fun _ h => nomatch h))
  | g :: gs => do
    let d <- replay "claim" (.mk g.1 g.2 ctx) lib o.proof
    let .up tail <- verifyAll lib ctx o gs
    return .up (by
      intro e hit
      cases hit with
      | head => exact .intro d
      | tail _ h => exact tail _ h)

def check (t : Theory A) (oracle : Oracle holds) (o : Outline) (lib : Library := []) :
    Except String (Certified t holds o) := do
  let keys := t.claims.map Prod.fst
  if !(t.atoms.map Prod.fst).Nodup || !keys.Nodup || !o.selected.Nodup then
    throw "duplicate fact or claim"
  if !decide ((o.proof.items.map Prod.fst).Perm keys) then throw s!"expected proofs {keys}"
  if o.selected.any (fun x => (o.proof.helpers.lookup x).isSome) then
    throw "local lemma shadows a selected fact"
  let .mk ctx known <- establish t oracle o.selected
  let .up proofs <- verifyAll lib ctx o t.claims
  return .mk lib ctx known proofs

end Gnosis.Prover.Reasoning.Ground

namespace Gnosis.Prover.Reasoning.Ground

-- A positive conclusion forces at least one actual fact even when
-- the remaining goals are implications with impossible antecedents.
def positive : Form -> Bool
  | .atom _ => true
  | .both a b | .either a b => positive a && positive b
  | _ => false

theorem positive_witness {f : Form} {facts : Nat -> Prop}
    (pos : positive f = true) (valid : f.holds facts) : exists n, facts n := by
  induction f with
  | atom n => exact .intro n valid
  | bottom | arrow => contradiction
  | both _ _ l _ => exact l (Bool.and_eq_true _ _ |>.mp pos).1 valid.1
  | either _ _ l r =>
    have h := (Bool.and_eq_true _ _).mp pos
    exact Or.elim valid (l h.1) (r h.2)

def Theory.positiveClaim {A : Type} (t : Theory A) :=
  t.claims.any fun e => positive e.2

theorem Certified.witness {A : Type} {t : Theory A} {holds : A -> Prop} {o : Outline}
    (c : Certified t holds o) (required : t.positiveClaim = true) :
    exists e, List.Mem e t.atoms /\ holds e.2 := by
  let .intro e (.intro hit pos) := List.any_eq_true.mp required
  let .intro n h := positive_witness pos (c.sound e hit)
  unfold Theory.meaning at h
  split at h
  . rename_i _ _ _ he
    exact .intro _ (.intro (List.mem_of_getElem? he) h)
  . contradiction

end Gnosis.Prover.Reasoning.Ground
