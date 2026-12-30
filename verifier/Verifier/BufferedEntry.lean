import Verifier.SessionEntryModel
import Verifier.CopyExecution
import Verifier.LoopPeeling
import Verifier.ResourceModel
import Verifier.DescriptorModel

/-! Interpret the entry theorem with the buffered source and two
disjoint kinds of cursor. The caller checks the entry and uses the marked
path to discharge obligations at the original source addresses. -/
namespace Gnosis.Verifier.Stream.Copy.SessionEntry
open Gnosis.Language
open ResourcePlan (Machine)

variable {cap count : Nat} {cs : Calls} {r : Result} {q : Check} {p : Program}
  {observe : Result -> Prop} {body : Stmt}

theorem buffered {d : Strategy} (ok : d.Laws p)
    {peel : Bool} (control : SameControl (mainWith d.block cap) (Peeling.target peel body))
    (lift : Lifts q) (account : Closed observe)
    (bound : cap < 2^63) (small : count < 2147483647) (session : Protocol.Admitted cap count cs r) :
    Flow.Run (marked p d.watch) (script body) (.continued (initial count), cs)
      (.returned (.i32 (status r.failed)), []) /\
    Resource.Travel cap q (.live .empty cs [] [] []) (.done r.received r.accepted) /\
    Descriptors cs /\ observe r := by
  let memory := ResourcePlan.machine cap q
  have mem := ResourcePlan.left memory Descriptor.machine
  have desc := ResourcePlan.right memory Descriptor.machine
  have allPaths := run (Control.laws cap p ok)
    (ResourcePlan.combine (ResourcePlan.laws lift bound) Descriptor.laws)
    (Protocol.resultStable account) (Flow.PathWitness.separates (Control.main d cap))
    (a := .session cap count cs r) (key := .mk (.mk cap count 0 count false) 0 0)
    (now := (.continued (initial count), cs))
    (.intro rfl (.intro rfl (.intro bound (.intro small rfl))))
    (mem.boundary ResourcePlan.endpoints) (desc.boundary Descriptor.endpoints) session
  let .intro (.intro y (.intro path eq)) (.intro heap (.intro files summary)) := allPaths
  change y = (.returned (.i32 (status r.failed)), []) at eq
  subst y
  have main : Flow.Run (marked p d.watch) (script (mainWith d.block cap))
      (.continued (initial count), cs) (.returned (.i32 (status r.failed)), []) := by
    rw [<- Flow.associated, <- Control.grouping, Flow.associated]
    exact path
  exact .intro (Peeling.transferMarked main control)
    (.intro (mem.reflect heap) (.intro ((Descriptor.exact cs).mp (desc.reflect files)) summary))

end Gnosis.Verifier.Stream.Copy.SessionEntry
