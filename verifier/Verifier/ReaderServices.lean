import Verifier.ReaderExit

/-! The projection of a complete trace to memory and I/O requests
starts with an empty heap. Each compatible caller context is preserved
through allocation, transfer, release and allocation refusal. -/
namespace Gnosis.Verifier.Stream.Symbolic.Resource
open Gnosis.Libraries Statement.IO
open Gnosis.Language.ProgramMachine.Linear (Context Unique)

def WithFrame (limit : Nat) (cs : Calls) (input : List UInt8) :=
  forall extra : Context, Unique (resources {} ++ extra) -> Fresh extra cs ->
    let run := Api.Path (Framed limit extra) {} (cs.filter memory)
    (exists t, run t) /\
    forall t, run t -> Unique (resources t ++ extra) /\ Clear t /\ received t.history = input

theorem Accounted.framed {limit : Nat} {cs : Calls} {xs : List UInt8}
    (ok : Accounted limit cs xs) : WithFrame limit cs xs := by
  intro extra fits fresh
  have safe : Fresh extra (cs.filter memory) :=
    fun n i a b p h => fresh n i a b p (List.mem_filter.mp h).1
  let .intro u (.intro run _) := ok.1
  refine .intro (.intro u (Statement.IO.framePath ((transfer_iff ..).mp run) fits safe).1) ?_
  intro t path
  have erase {s v : Device} {events : Calls} (p : Api.Path (Framed limit extra) s events v) :
      Api.Path (Statement.IO.Step limit) s events v := by
    induction p with
    | nil => exact .nil _
    | cons step _ ih => exact .cons step.1 ih
  have actual := erase path
  exact .intro (Statement.IO.framePath actual fits safe).2 (ok.2 t ((transfer_iff ..).mpr actual))

end Gnosis.Verifier.Stream.Symbolic.Resource

namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream Gnosis.Verifier.Cli.OptionCode.Paths
open Scan (Input Spec Reads)
open Symbolic.Resource (Accounted WithFrame)

def Effects (i : Input) (cs : Calls) (err : Bool) (actual : Calls) (data : List UInt8)
    (view : Gnosis.Libraries.Arguments.View := argv) :=
  Valid view actual /\ OutputTrace.Guarantee actual /\
  forall limit, i.capacity <= limit -> (err = true -> Scan.Canonical i cs) ->
    Accounted limit actual data /\ WithFrame limit actual data /\
    ServiceTrace.Complete view limit actual data

def noProbes : Symbolic.Event -> Bool
  | .block => true
  | .call op _ _ => op != .argByte
  | _ => false

theorem valid {i : Input} {cs : Calls} {xs : List UInt8} {err : Bool}
    (path : Reads i cs xs err) (s : Spec) {t : Symbolic.Trace} (no : t.all noProbes) :
    Valid argv (Symbolic.calls (world s xs cs) t) := by
  induction t with
  | nil => exact fun _ h => nomatch h
  | cons e t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at no
    intro a mem kind
    cases e with
    | part | reuse | suffix => exact False.elim (Bool.false_ne_true no.1)
    | block =>
      rcases List.mem_append.mp mem with hit | later
      . rw [<- (path.preserve []).1] at hit
        have h := (List.mem_filter.mp hit).2
        simp [Symbolic.Resource.memory,kind] at h
      . exact ih no.2 _ later kind
    | call op args v =>
      cases mem with
      | head =>
        change op = .argByte at kind
        have h := no.1
        simp [noProbes,kind] at h
      | tail _ h => exact ih no.2 _ h kind

theorem servicePath {i : Input} {cs : Calls} {xs : List UInt8} {err : Bool}
    {view : Gnosis.Libraries.Arguments.View} {params : Params}
    (path : Reads i cs xs err) (s : Spec) {t : Symbolic.Trace}
    (args : Valid view (Symbolic.calls (world s xs cs params) t))
    (first : i.handle = 1) (safe : Symbolic.Resource.Safe i.capacity .empty t) :
    Effects i cs err (Symbolic.calls (world s xs cs params) t) (Symbolic.Resource.data xs t) view := by
  have output := safe.output (world s xs cs params) (path.preserve []).1
  refine .intro args (.intro output ?_)
  intro limit room codes
  have used := safe.accounted (w := world s xs cs params) i.positive i.small room
    (path.segment first codes limit)
  exact .intro used (.intro used.framed (ServiceTrace.complete
    (safe.routed (world s xs cs params) (path.preserve []).1) args output used))

theorem services {i : Input} {cs : Calls} {xs : List UInt8} {err : Bool}
    (path : Reads i cs xs err) (s : Spec) {t : Symbolic.Trace} (no : t.all noProbes)
    (first : i.handle = 1) (safe : Symbolic.Resource.Safe i.capacity .empty t) :
    Effects i cs err (Symbolic.calls (world s xs cs) t) (Symbolic.Resource.data xs t) := by
  exact servicePath path s (valid path s no) first safe

end Gnosis.Verifier.FileProof.Reader
