import Verifier.TransferOwnership
import Verifier.ScanReplay

/-! During a transfer the values of bytes and the history can change.
The key set stays fixed. It suffices to check disjointness of a client
frame once, even across an unbounded number of reads and writes. -/
namespace Gnosis.Verifier.Stream.Statement.IO
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Gnosis.Language.ProgramMachine.Linear (Context Unique key Replace)
open Gnosis.Language.Memory (region)

def Moving (c : StreamCall) :=
  c.op = .read \/ c.op = .bufferByte \/ c.op = .write

def Stable (cs : Calls) := forall c, List.Mem c cs -> Moving c

private theorem regionKeys {i : Nat} {a b : Memory.Bytes} (eq : a.length = b.length) (off : Nat) :
    (region i off a).map key = (region i off b).map key := by
  induction a generalizing b off with
  | nil => cases b <;> simp_all [region]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      exact congrArg (List.cons (7 + 6 * Language.Memory.pairIndex i off))
        (ih (by simpa using eq) (off+1))

variable {s t : Device} {limit : Nat} {c : StreamCall} {cs : Calls} {extra : Context}

theorem Step.keys (step : Step limit s c t) (move : Moving c) :
    (resources s).map key |>.Perm ((resources t).map key) := by
  let .intro u (.intro v (.intro shape (.intro rest (.intro pre post)))) := step.replace
  have same : u.map key = v.map key := by
    cases shape with
    | alloc | release | refused => simp [Moving,Buffers.request,Buffers.release] at move
    | observe => rfl
    | send => rw [List.map_append,List.map_append]; rfl
    | receive size =>
      rw [List.map_append,List.map_append,regionKeys (b := initialized _) (size.trans (List.length_map ..).symm)]
      rfl
  have left := pre.map key
  rw [List.map_append,same,<- List.map_append] at left
  exact left.trans (post.map key).symm

def Framed (limit : Nat) (extra : Context) (s : Device) (c : StreamCall) (t : Device) :=
  Step limit s c t /\ Unique (resources s ++ extra) /\ Unique (resources t ++ extra) /\
    forall g d, (resources s ++ extra).Perm g -> (resources t ++ extra).Perm d ->
      exists u v, Footprint s c t u v /\ Replace u v g d

/-- Only successful allocation can introduce keys. The check mentions
just the request, its reply and the caller frame, never a later heap. -/
def Fresh (extra : Context) (cs : Calls) :=
  forall n i : Nat, n < 2^63 -> i < 2^63 -> 0 < n ->
    List.Mem (Buffers.request (Int64.ofNat n) (Int64.ofNat i)) cs ->
    forall k, List.Mem k ((Language.Memory.block i (some (List.replicate n none))).map key) -> Not (List.Mem k (extra.map key))

theorem Step.compatible (step : Step limit s c t) (fits : Unique (resources s ++ extra))
    (fresh : Fresh extra [c]) : Unique (resources t ++ extra) := by
  by_cases move : Moving c
  . have next := ((step.keys move).append_right (extra.map key)).nodup_iff
    rw [<- List.map_append,<- List.map_append] at next
    exact next.mp fits
  rw [Unique,List.map_append,List.nodup_append] at fits
  rw [Unique,List.map_append,List.nodup_append]
  refine .intro (unique t) (.intro fits.2.1 ?_)
  intro k hit j caller eq
  cases step with
  | receive | observe | send => simp [Moving,input,IO.byte,output] at move
  | buffer life =>
    cases life with
    | refused => exact fits.2.2 _ hit _ caller eq
    | free _ transition =>
      let .intro u (.intro v (.intro shape action)) := transition.2.2.2
      let .intro _ (.intro _ (.intro _ zero)) := shape
      subst v
      let .intro frame (.intro l r) := action.right [history s]
      have mem := (r.map key).mem_iff.mp hit
      exact fits.2.2 _ ((l.map key).mem_iff.mpr (by
        rw [List.map_append]
        exact List.mem_append_right _ mem)) _ caller eq
    | alloc size handle pos transition =>
      let .intro u (.intro v (.intro shape action)) := transition.2.2.2
      let .intro a b := shape
      subst u v
      let .intro frame (.intro l r) := action.right [history s]
      have mem := (r.map key).mem_iff.mp hit
      rw [List.map_append,List.map_cons] at mem
      rcases List.mem_append.mp mem with here | old
      . cases here with
        | head => exact fits.2.2 _ ((l.map key).mem_iff.mpr (.head _)) _ caller eq
        | tail _ new => exact fresh _ _ size handle pos (.head _) _ new (by rw [eq]; exact caller)
      . exact fits.2.2 _ ((l.map key).mem_iff.mpr (.tail _ old)) _ caller eq

theorem framePath (path : Api.Path (Step limit) s cs t) (fits : Unique (resources s ++ extra))
    (fresh : Fresh extra cs) :
    Api.Path (Framed limit extra) s cs t /\ Unique (resources t ++ extra) := by
  induction path with
  | nil => exact .intro (.nil _) fits
  | cons step _ ih =>
    have ok := step.compatible fits (by
      intro n i size handle pos mem
      exact fresh _ _ size handle pos (List.mem_cons.mpr (.inl (List.mem_singleton.mp mem))))
    let .intro steps done := ih ok (fun n i a b p h => fresh n i a b p (.tail _ h))
    exact .intro (.cons (.intro step (.intro fits (.intro ok (fun _ _ a b => step.frame a b)))) steps) done

theorem frameTransfers (path : Api.Path (Step limit) s cs t) (moves : Stable cs)
    (fits : Unique (resources s ++ extra)) :
    Api.Path (Framed limit extra) s cs t /\ Unique (resources t ++ extra) := by
  apply framePath path fits
  intro n i _ _ _ mem
  have h := moves _ mem
  simp [Moving,Buffers.request] at h

end Gnosis.Verifier.Stream.Statement.IO

namespace Gnosis.Verifier.Stream.Scan
open Statement.IO

theorem Reads.stable {i : Input} {cs : Calls} {xs err} (path : Reads i cs xs err) : Stable cs := by
  intro c hit
  induction path with
  | eof | error =>
    cases hit with
    | head => exact .inl rfl
    | tail _ m => cases m
  | @more bs cs xs err _ _ _ ih =>
    cases hit with
    | head => exact .inl rfl
    | tail _ m =>
      rcases List.mem_append.mp m with seen | later
      . suffices h : forall (ys : List UInt8) n, List.Mem c (loads i.handle n ys) -> Moving c from h _ _ seen
        intro ys n
        induction ys generalizing n with
        | nil => intro bad; cases bad
        | cons b ys inductionStep =>
          intro mem
          cases mem with
          | head => exact .inr (.inl rfl)
          | tail _ rest => exact inductionStep _ rest
      . exact ih later

end Gnosis.Verifier.Stream.Scan
