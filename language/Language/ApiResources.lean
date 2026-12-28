import Language.ApiTrace
import Libraries.Api.Frame

/-! A concrete footprint for the single allocator, RNG interface and
stdout history. A passive frame may own other keys. It must leave all
future identities of the monotone allocator available. -/

namespace Gnosis.Language.ApiResources

open Gnosis.Libraries
open Gnosis.Libraries.Object
open ApiCorrespondence ApiCode
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction

inductive Key where
  | allocator
  | rng
  | stdout
  | cell (id : Nat)
  | external (id : Nat)
  deriving DecidableEq

abbrev Store := Api.Store Key Data

def owned (s : ApiState) : Store
  | .allocator => some (.fork (natCode s.nextId) (list natCode s.used))
  | .rng => some (option int32 s.openRng)
  | .stdout => some (list byte s.stdout)
  | .cell k => (s.heap.find? (fun p => p.1 == k)).map (fun p => node p.2)
  | .external _ => none

def Fits (s : ApiState) (f : Store) :=
  f .allocator = none /\ f .rng = none /\ f .stdout = none /\
    forall k, Membership.mem (Keys s.heap) k \/ s.nextId <= k -> f (.cell k) = none

def extend (s : ApiState) (f : Store) : Store := fun k => (owned s k).or (f k)

theorem join {s : ApiState} {f : Store} (fits : Fits s f) :
    Api.Store.Join (owned s) f (extend s f) := by
  intro k
  refine .intro ?_ rfl
  cases k with
  | allocator => exact .inr fits.1
  | rng => exact .inr fits.2.1
  | stdout => exact .inr fits.2.2.1
  | external => exact .inl rfl
  | cell id =>
    simp only [owned]
    cases eq : s.heap.find? (fun p => p.1 == id) with
    | none => exact .inl rfl
    | some p =>
      have pred := List.find?_some eq
      have key : p.1 = id := beq_iff_eq.mp pred
      exact .inr (fits.2.2.2 id (.inl (List.mem_map.mpr
        (.intro p (.intro (List.mem_of_find?_eq_some eq) key)))))

private theorem reduced {s : ApiState} {xs : Heap} {f : Store}
    (fits : Fits s f) (keys : (Keys xs).Sublist (Keys s.heap)) :
    Fits { s with heap := xs } f :=
  .intro fits.1 (.intro fits.2.1 (.intro fits.2.2.1
    (fun k h => fits.2.2.2 k (h.imp_left (fun mem => keys.subset mem)))))

theorem preserved {s t : ApiState} {f : Store} {e : Event}
    (h : ApiStep s e t) (fits : Fits s f) : Fits t f := by
  cases h with
  | allocSuccess p eq _ _ =>
    refine .intro fits.1 (.intro fits.2.1 (.intro fits.2.2.1 ?_))
    intro k mem
    apply fits.2.2.2
    cases mem with
    | inl key =>
      cases key with
      | head => exact .inr (Nat.le_of_eq eq.symm)
      | tail _ old => exact .inl old
    | inr future => exact .inr (Nat.le_of_succ_le future)
  | storeValue p v _ h =>
    exact reduced fits (Change.keys (c := .putValue v) (k := p.id) h)
  | storeNext p n _ h =>
    exact reduced fits (Change.keys (c := .putNext n) (k := p.id) h)
  | release p _ h => exact reduced fits (Change.keys (c := .remove) (k := p.id) h)
  | _ => exact fits

def world (s : ApiState) (f : Store) : Api.World :=
  .mk (Api.Store.pcm Key Data) (fun n => if n = 0 then owned s else f)

/-- The two endpoints require the same passive frame. Each endpoint
checks the actual SL formula for the event paired with both claims. -/
def Permitted (f : Store) (s : ApiState) (e : Event) (t : ApiState) :=
  let call := Source.call Services.program.equations Services.stepSlot
    (unarySubstitution (Object.quote (ApiCode.step s e t)))
  let check := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.tensor
    call (.tensor (Api.token 0) (Api.token 1))
  (world s f).denotes check (extend s f) /\ (world t f).denotes check (extend t f)

theorem permitted_iff (s : ApiState) (e : Event) (t : ApiState) (f : Store)
    (inv : Good s) :
    Permitted f s e t <->
      ApiStep s e t /\ Api.Store.Join (owned s) f (extend s f) /\
        Api.Store.Join (owned t) f (extend t f) := by
  dsimp only [Permitted]
  have before := (world s f).withClaims Services.program Services.stepSlot
    (ApiCode.step s e t) 0 1 (extend s f)
  have after := (world t f).withClaims Services.program Services.stepSlot
    (ApiCode.step s e t) 0 1 (extend t f)
  refine (and_congr before after).trans ?_
  rw [<- step_iff s e t inv]
  exact Iff.intro (fun h => .intro (Api.forward h.1.1) (.intro h.1.2 h.2.2))
    (fun h => .intro (.intro (Api.inverse h.1) h.2.1) (.intro (Api.inverse h.1) h.2.2))

theorem frameTrace (s : ApiState) (es : List Event) (t : ApiState) (f : Store)
    (inv : Good s) (fits : Fits s f) :
    Api.Path (Permitted f) s es t <-> TraceQuery s es t := by
  rw [trace_iff s es t inv]
  constructor
  . intro path
    induction path with
    | nil => exact .nil _
    | cons h _ ih =>
      have step := ((permitted_iff _ _ _ _ inv).mp h).1
      exact .cons step (ih (preserves step inv) (preserved step fits))
  . intro trace
    induction trace with
    | nil => exact .nil _
    | cons h _ ih =>
      have keep := preserved h fits
      exact .cons ((permitted_iff _ _ _ _ inv).mpr (.intro h (.intro (join fits) (join keep))))
        (ih (preserves h inv) keep)

theorem runWithFuel_framed (program : Program) (args : List Value) (script : Script)
    (fuel : Nat) (f : Store) (fits : Fits .initial f) :
    Api.Path (Permitted f) ApiState.initial (runWithFuel program args script fuel).trace
      (runWithFuelHistory program args script fuel).history.final :=
  (frameTrace _ _ _ f initial fits).mpr (runWithFuel_SL program args script fuel)

end Gnosis.Language.ApiResources
