import Verifier.ScanReplay
import Verifier.ScanWorkflow

namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory.Channel (view)
open Statement.IO

variable {s t : Device} {id limit : Nat} {i : Input} {cs : Calls}
  {xs : List UInt8} {err : Bool}

/-- Execute precisely the loop selected by the checked binding. No
assumption about code before the loop is implicit in the initial state. -/
theorem Verified.transfers {impl spec binding proof : String} {provider : Option Cli.Library}
    (v : Verified impl spec binding proof provider) (trace : Reads i cs xs err)
    (codes : err = true -> Canonical i cs) (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    (ready : Ready s id i.capacity) (small : xs.length < 2^63) (rest : Calls) (limit : Nat) :
    let a := v.contract.spec
    exists t, Statement.IO.Runs limit s t .i32 (reader a.names v.action)
      (Exchange.arrange v.layout (i.env a.names (.start a.initial) true false)) (cs ++ rest)
      (.continued (Exchange.arrange v.layout (i.env a.names (a.result xs) false err))) rest /\
      Ready t id i.capacity /\ view id t.history = [] /\
      received t.history = received s.history ++ xs /\ accepted t.history = accepted s.history := by
  let .intro t (.intro steps result) := trace.replay (limit := limit) codes same handle ready
  have source := (target v.safe v.steps trace small v.typed rest v.layout (v.legal i)).1
  exact .intro t (.intro ((Statement.IO.path ..).mpr
    (.intro source (.intro cs (.intro rfl steps)))) result)

end Gnosis.Verifier.Stream.Scan
