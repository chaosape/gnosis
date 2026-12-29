import Verifier.StreamInduction

/-! Bridge between the library session theorem and client definitions.
A policy combines tests on the argument count and facts about API calls.
Before using the session lemmas, establish both directions in R. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Verifier.Reason

structure Policy where
  capacity : Option Nat
  formula : Formula

def Policy.merge (a b : Policy) (op : Formula -> Formula -> Formula) :
    Except String Policy := do
  if let (some x, some y) := (a.capacity,b.capacity) then
    if x != y then throw "policy uses different capacities"
  return .mk (a.capacity <|> b.capacity) (op a.formula b.formula)

def Policy.noArgs : Formula := .atom 0
def Policy.hasArgs : Formula := .atom 1
def Policy.noMemory : Formula := .atom 2
def Policy.stdin : Formula := .atom 3
def Policy.files : Formula := .atom 4

def Policy.sessions : Formula :=
  .disj noMemory (.disj (.conj noArgs stdin) (.conj hasArgs files))

def BufferedInputs (cap first count : Nat) (cs : Calls) (r : Result) : Prop :=
  exists rest, cs = allocate cap 1 :: rest /\ Inputs cap first count rest [release] r

def Policy.environment (cap count : Nat) (cs : Calls) (r : Result) : Assignment where
  bytes := fun _ => []
  flag := fun
    | 0 => count = 0
    | 1 => 0 < count
    | 2 => cs = [allocate cap (-1), report 0] /\ r = {failed := true}
    | 3 => BufferedInputs cap 0 1 cs r
    | 4 => BufferedInputs cap 1 count cs r
    | _ => False

theorem Policy.session_iff (cap count : Nat) (cs : Calls) (r : Result) :
    sessions.holds (environment cap count cs r) <-> Session cap count cs r := by
  constructor
  . intro h
    rcases h with fail | (standard | files)
    . let .intro calls result := fail
      change cs = [allocate cap (-1), report 0] at calls
      change r = {failed := true} at result
      subst cs r
      exact .noMemory
    . let .intro zero (.intro rest (.intro eq inputs)) := standard
      subst cs
      exact .stdin zero inputs
    . let .intro pos (.intro rest (.intro eq inputs)) := files
      subst cs
      exact .files pos inputs
  . intro h
    cases h with
    | noMemory => exact .inl (.intro rfl rfl)
    | stdin zero inputs => exact .inr (.inl (.intro zero (.intro _ (.intro rfl inputs))))
    | files pos inputs => exact .inr (.inr (.intro pos (.intro _ (.intro rfl inputs))))

namespace Policy

private def fromOne (a b : Formula) :=
  Proves [("given",a)] b

private theorem compose {a b c : Formula} (ab : fromOne a b) (bc : fromOne b c) :
    fromOne a c := by
  let .intro ls d := bc
  have implication : Proves [("given",a)] (.imp b c) :=
    .intro ls (Logic.Reasoning.Derives.weaken (Logic.Reasoning.Derives.impIntro d))
  exact implication.combine ab fun _ i arg => .impElim i arg

/-- Proof search for reordering and regrouping positive propositions.
Return a cut-free derivation, never an assumed policy equivalence. -/
def prove : (n : Nat) -> (a b : Formula) -> Option (PLift (fromOne a b))
  | 0, _, _ => none
  | n+1, a, b => Id.run do
    if eq : a = b then return some (.up (by subst b; exact Proves.hyp (.head _)))
    match (dependent := true) a with
    | .disj l r =>
      let some (.up dl) := prove n l b | return none
      let some (.up dr) := prove n r b | return none
      return some (.up (by
        let .intro xs x := dl
        let .intro ys y := dr
        refine .intro (xs ++ ys) (.disjElim (.hyp (.head _)) ?_ ?_)
        . apply x.transport
          intro f mem
          cases mem with
          | head => exact .head _
          | tail _ hit =>
            apply List.Mem.tail
            apply List.Mem.tail
            change List.Mem f (premises (xs ++ ys))
            rw [premises, List.map_append]
            exact List.mem_append_left _ (show List.Mem f (premises xs) from hit)
        . apply y.transport
          intro f mem
          cases mem with
          | head => exact .head _
          | tail _ hit =>
            apply List.Mem.tail
            apply List.Mem.tail
            change List.Mem f (premises (xs ++ ys))
            rw [premises, List.map_append]
            exact List.mem_append_right _ (show List.Mem f (premises ys) from hit)))
    | other =>
      let project : (x : Formula) -> Option (PLift (fromOne x b)) := fun x =>
        match x with
        | .conj l r => Id.run do
          if let some (.up d) := prove n l b then
            return some (.up (compose (.intro [] (.conjElimLeft (.hyp (.head _)))) d))
          if let some (.up d) := prove n r b then
            return some (.up (compose (.intro [] (.conjElimRight (.hyp (.head _)))) d))
          return none
        | _ => none
      if let some d := project other then return some d
      match (dependent := true) b with
      | .conj l r =>
        let some (.up dl) := prove n other l | return none
        let some (.up dr) := prove n other r | return none
        return some (.up (dl.combine (t := .conj l r) dr (fun _ x y => .conjIntro x y)))
      | .disj l r =>
        if let some (.up d) := prove n other l then
          return some (.up (d.map (g := .disj l r) (fun _ x => .disjIntroLeft x)))
        if let some (.up d) := prove n other r then
          return some (.up (d.map (g := .disj l r) (fun _ x => .disjIntroRight x)))
        return none
      | _ => return none

structure Equivalent (p : Formula) : Prop where
  forward : fromOne p sessions
  backward : fromOne sessions p

def check (p : Formula) : Except String (PLift (Equivalent p)) := do
  let some (.up forward) := prove 40 p sessions
    | throw "input policy allows an unsupported session"
  let some (.up backward) := prove 40 sessions p
    | throw "input policy omits a required session"
  return .up (.mk forward backward)

private theorem useOne {a b : Formula} (d : fromOne a b) (v : Assignment) :
    a.holds v -> b.holds v := by
  intro given
  apply Proves.sound d v
  intro x hit
  cases List.mem_singleton.mp hit
  exact given

theorem Equivalent.iff_session {f : Formula} (ok : Equivalent f)
    (cap count : Nat) (cs : Calls) (r : Result) :
    f.holds (environment cap count cs r) <-> Session cap count cs r :=
  (Iff.intro (useOne ok.forward _) (useOne ok.backward _)).trans (session_iff ..)

end Policy
end Gnosis.Verifier.Stream.Copy
