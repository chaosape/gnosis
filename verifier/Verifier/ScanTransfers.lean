import Verifier.TransferReplay
import Verifier.ScanWorkflow

/-! Replay every admissible scan on a live buffer, including short reads
and failure. The source script and the SL transfer path use the same
calls. The scan protocol also permits other negative error codes. -/
namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory.Channel (view)
open Statement.IO

variable {s t : Device} {id limit : Nat} {i : Input} {cs : Calls}
  {xs : List UInt8} {err : Bool}

def Canonical (i : Input) (cs : Calls) :=
  forall r, Membership.mem cs (i.reply r) -> r < 0 -> r = -1

/-- A one-byte chunking witnesses both possible terminal outcomes for
any finite input, including an empty one. -/
theorem Reads.coverCanonical (i : Input) (xs : List UInt8) (err : Bool) :
    exists cs, Reads i cs xs err /\ Canonical i cs := by
  induction xs with
  | nil =>
    cases err
    . exact .intro _ (.intro .eof (by simp [Canonical, Input.reply]))
    . exact .intro _ (.intro (.error (v := -1) (by decide)) (by simp [Canonical, Input.reply]))
  | cons b bs ih =>
    let .intro cs (.intro trace codes) := ih
    refine .intro _ (.intro (.more (bs := [b]) (by simp) i.positive trace) ?_)
    intro r hit neg
    simp only [loads, List.cons_append, List.nil_append, List.mem_cons] at hit
    rcases hit with same | same | later
    . have eq : r = 1 := by simpa [Input.reply] using same
      subst r
      contradiction
    . cases same
    . exact codes r later neg

private theorem loadPath {fd : Int32} {n : Nat} {r : Int64}
    (step : Statement.IO.Step limit s (input fd id n r) t)
    (handle : id < 2^63) (small : n < 2^63)
    (bytes : List UInt8) (off : Nat) (eq : (view id t.history).drop off = bytes) :
    Api.Path (Statement.IO.Step limit) t (loads (Int64.ofNat id) off bytes) t := by
  induction bytes generalizing off with
  | nil => exact .nil _
  | cons b bs ih =>
    have val : (view id t.history)[off]? = some b := by
      rw [<- Nat.add_zero off, <- List.getElem?_drop, eq]
      rfl
    let .intro index _ := List.getElem?_eq_some_iff.mp val
    let .intro bs' (.intro hist (.intro _ (.intro _ (.intro fit _)))) := step.read handle small
    have size : (view id t.history).length <= n := by simpa [hist, view] using fit
    exact .cons ((afterRead (v := b) (off := off) step handle small (by omega)).mpr
      (.intro rfl val)) (ih (off+1) (by rw [<- List.drop_drop, eq]; rfl))

theorem Reads.replay (trace : Reads i cs xs err) (codes : err = true -> Canonical i cs)
    (same : i.handle = Int64.ofNat id) (handle : id < 2^63) (ready : Ready s id i.capacity) :
    exists t, Api.Path (Statement.IO.Step limit) s cs t /\ Ready t id i.capacity /\
      view id t.history = [] /\ received t.history = received s.history ++ xs /\
      accepted t.history = accepted s.history := by
  induction trace generalizing s with
  | eof =>
    let .intro t (.intro step (.intro live (.intro _ log))) := ready.fill (limit := limit) handle i.small i.positive
      i.fd [] (Nat.zero_le _) (r := 0) (.inl rfl)
    simp only [Input.reply, same]
    exact .intro t (.intro (.cons step (.nil _)) (.intro live (by simp [log, view, received, accepted])))
  | @error v neg =>
    have eq := codes rfl v (.head _) neg
    subst v
    let .intro t (.intro step (.intro live (.intro _ log))) := ready.fill (limit := limit) handle i.small i.positive
      i.fd [] (Nat.zero_le _) (r := -1) (.inr (.intro rfl rfl))
    simp only [Input.reply, same]
    exact .intro t (.intro (.cons step (.nil _)) (.intro live (by simp [log, view, received, accepted])))
  | @more bs cs xs err _ fits _ ih =>
    let .intro t (.intro step (.intro live (.intro _ log))) := ready.fill (limit := limit) handle i.small i.positive
      i.fd bs fits (.inl rfl)
    have loads' := loadPath step handle i.small bs 0 (by simp [log, view])
    have tail : err = true -> Canonical i cs := fun h r hit =>
      codes h r (.tail _ (List.mem_append_right _ hit))
    let .intro u (.intro next (.intro ready' (.intro empty (.intro bytes out)))) := ih tail live
    simp only [Input.reply, same]
    refine .intro u (.intro (.cons step (joinPath loads' next)) (.intro ready' (.intro empty ?_)))
    simp [bytes, out, log, received, accepted]

/-- Execute precisely the loop selected by the checked binding. No
assumption about code before the loop is implicit in the initial state. -/
theorem Verified.transfers {impl spec binding proof : String} {provider : Option Cli.Library}
    (v : Verified impl spec binding proof provider) (trace : Reads i cs xs err)
    (codes : err = true -> Canonical i cs) (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    (ready : Ready s id i.capacity) (small : xs.length < 2^63) (rest : Calls) (limit : Nat) :
    let a := v.contract.spec
    exists t, Statement.IO.Runs limit s t .i32 (reader a.names v.action)
      (i.env a.names (.start a.initial) true false) (cs ++ rest)
      (.continued (i.env a.names (a.result xs) false err)) rest /\
      Ready t id i.capacity /\ view id t.history = [] /\
      received t.history = received s.history ++ xs /\ accepted t.history = accepted s.history := by
  let .intro t (.intro steps result) := trace.replay (limit := limit) codes same handle ready
  have source := (target v.safe v.steps trace small v.typed rest).1
  exact .intro t (.intro ((Statement.IO.path ..).mpr
    (.intro source (.intro cs (.intro rfl steps)))) result)

end Gnosis.Verifier.Stream.Scan
