import Language.MemorySteps
import Language.ApiCorrespondence
import Libraries.Memory.Output

namespace Gnosis.Language.Memory

open Gnosis.Libraries.Memory

open ProgramMachine.Linear (Context Replace Unique stdout key)

/-- Project just the stream into the service API. There is no second
copy of the byte heap in the service's legacy node table. -/
def sink (history : List UInt8) : ApiState := { stdout := history }

def streams (h : Heap) (history : List UInt8) : Context := context h ++ [stdout history]

theorem unique_streams (h : Heap) (history : List UInt8) : Unique (streams h history) := by
  rw [Unique, streams, List.map_append, List.nodup_append]
  refine .intro (unique_context _) (.intro (by simp) ?_)
  intro k hit j inService eq
  subst j
  have val : k = 2 := List.mem_singleton.mp inService
  exact service_separate h (.inr val) hit

private theorem wire (bs : List UInt8) :
    Allocator.payload bs = ApiCode.list ApiCode.byte bs := by
  unfold Allocator.payload
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [Gnosis.Libraries.Services.vector, ApiCode.list, ih]
    rfl

variable {limit : Nat} {h : Heap} {p : Address} {n : Nat} {before after : List UInt8}
  {ret : Int64}

def Send (limit : Nat) (h : Heap) (p : Address) (n : Nat)
    (before : List UInt8) (ret : Int64) (after : List UInt8) :=
  Output.Send limit h p n (ApiCode.state (sink before)) (ApiCode.int64 ret)
    (ApiCode.state (sink after))

theorem send_iff :
    Send limit h p n before ret after <->
      exists bs k, read h p n = some bs /\ (!bs.isEmpty) = true /\
        acceptedPrefix bs ret = some k /\ after = before ++ bs.take k := by
  rw [Send, Output.send_iff]
  constructor
  . intro ok
    let .intro bs (.intro load write) := ok
    rw [wire] at write
    have step := (ApiCorrespondence.write_iff (sink before) (sink after) bs ret).mp write
    generalize eq : sink after = t at step
    cases step with
    | stdoutWrite _ _ k ne prefixOk =>
      exact .intro bs (.intro k (.intro load (.intro ne
        (.intro prefixOk (congrArg ApiState.stdout eq)))))
  . intro ok
    let .intro bs (.intro k (.intro load (.intro ne (.intro accepted same)))) := ok
    subst after
    refine .intro bs (.intro load ?_)
    rw [wire]
    exact (ApiCorrespondence.write_iff ..).mpr
      (.stdoutWrite (sink before) bs ret k ne accepted)

/-- The finite context carries both the buffer and the service. An
unrelated compatible frame stays intact, including on a short write
or a negative return. Both endpoints allow arbitrary exchange. -/
theorem Send.frame {extra g d : Context}
    (send : Send limit h p n before ret after)
    (pre : (streams h before ++ extra).Perm g)
    (post : (streams h after ++ extra).Perm d) (compatible : Unique g) :
    Unique d /\ exists bs k, read h p n = some bs /\ bs.length = n /\
      acceptedPrefix bs ret = some k /\ after = before ++ bs.take k /\
      Replace (region p.id p.offset (initialized bs) ++ [stdout before])
        (region p.id p.offset (initialized bs) ++ [stdout after]) g d := by
  let .intro bs (.intro k (.intro load (.intro _ (.intro accepted same)))) := send_iff.mp send
  have keys : (streams h after ++ extra).map key = (streams h before ++ extra).map key := by
    simp only [streams, List.map_append, List.map_cons, List.map_nil]
    rfl
  have valid := ProgramMachine.Linear.uniquePerm compatible pre.symm
  refine .intro (ProgramMachine.Linear.uniquePerm ?_ post) (.intro bs (.intro k (.intro load
    (.intro (read_safe load).1 (.intro accepted (.intro same ?_))))))
  . rw [Unique, keys]; exact valid
  . have buffer := read_context load (g := context h) .rfl
    have both := buffer.combine (Replace.exactChange [stdout before] [stdout after])
    exact (both.right extra).exchange pre post

theorem Send.context (send : Send limit h p n before ret after) :
    exists bs, read h p n = some bs /\
      Replace (region p.id p.offset (initialized bs) ++ [stdout before])
        (region p.id p.offset (initialized bs) ++ [stdout after])
        (streams h before) (streams h after) := by
  let .intro _ (.intro bs (.intro _ (.intro load (.intro _ (.intro _ (.intro _ change)))))) :=
    send.frame (extra := []) (g := streams h before) (d := streams h after)
      (by simp) (by simp) (unique_streams h before)
  exact .intro bs (.intro load change)

theorem unreadable (no : read h p n = none) :
    Not (Send limit h p n before ret after) := by
  intro send
  let .intro _ (.intro ok _) := send.context
  rw [no] at ok
  cases ok

theorem Send.error (send : Send limit h p n before ret after) (failed : ret < 0) :
    after = before := by
  let .intro bs (.intro k (.intro _ (.intro _ (.intro accepted same)))) := send_iff.mp send
  simp [acceptedPrefix, failed] at accepted
  subst k
  simpa using same

/-- A typed store followed by output uses the exact encoding from the
layout. The API's result is still supplied by the environment. -/
theorem send_store {I : Type} {D : I -> Type} {i : I} (layout : Layout D) (x : D i)
    {t : Heap} (stored : layout.store h p x = some t) :
    Send limit t p (layout.emit x).length before ret after <->
      (!((layout.emit x).isEmpty)) = true /\ exists k,
        acceptedPrefix (layout.emit x) ret = some k /\ after = before ++ (layout.emit x).take k := by
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro loaded _)))))) :=
    write_safe stored
  rw [send_iff]
  simp [loaded, exists_and_left]

/-- The output loop can advance by the accepted count. A retry starts
at the first unaccepted byte. A failed call leaves the whole request
pending. This invariant alone gives no guarantee of eventual progress. -/
theorem Send.remaining (send : Send limit h p n before ret after) :
    exists bs k, read h p n = some bs /\ acceptedPrefix bs ret = some k /\
      k <= n /\ read h {p with offset := p.offset + k} (n - k) = some (bs.drop k) /\
      after ++ bs.drop k = before ++ bs := by
  let .intro bs (.intro k (.intro load (.intro _ (.intro accepted same)))) := send_iff.mp send
  have size := (read_safe load).1
  have le : k <= n := by
    unfold acceptedPrefix at accepted
    split at accepted
    . cases accepted; omega
    . split at accepted
      . cases accepted; omega
      . cases accepted
  refine .intro bs (.intro k (.intro load (.intro accepted (.intro le (.intro ?_ ?_)))))
  . let .intro xs (.intro live (.intro bound values)) := read_exact.mp load
    apply read_exact.mpr
    refine .intro xs (.intro live (.intro ?_ ?_))
    . change p.offset + k + (n - k) <= xs.length
      omega
    . change (xs.drop (p.offset + k)).take (n - k) = initialized (bs.drop k)
      rw [<- List.drop_drop, <- List.drop_take, values, initialized, initialized, List.map_drop]
  . rw [same, List.append_assoc, List.take_append_drop]

end Gnosis.Language.Memory
