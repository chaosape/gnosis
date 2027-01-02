import Verifier.FileExecution
import Verifier.FileHeap

/-! The same packet can be used to check another file. Joint claims
use the same input, argument probes, service tape and replies. -/
namespace Gnosis.Verifier.FileProof
open Gnosis.Language Gnosis.Prover.Reasoning Gnosis.Compiler Gnosis.Compiler.Machine
open Gnosis.Verifier.Stream
variable {spec cert ir other : String}

namespace Streams

def Shared (ir other : String) (f : EntryCase.Family) :=
  Fact ir f /\ Fact other f /\
  forall a, List.Mem a f.inputs -> forall v, a.Matches v ->
    exists reads, Statement.Argv.Checks v reads /\
      let tape := events (reads ++ f.calls)
      let w := Word.w32 f.status.toBitVec
      File.Included ir entry v.words.length tape w /\
      File.Included other entry v.words.length tape w

private theorem sharedRows {f : EntryCase.Family} {as ts} (l : Rows ir f as ts)
    (r : Rows other f as ts) :
    forall a, List.Mem a as -> exists xs, Row ir f a xs /\ Row other f a xs := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons left _ ih =>
    cases r with
    | cons right tail =>
      intro a hit
      cases hit with
      | head => exact .intro _ (.intro left right)
      | tail _ h => exact ih tail _ h

theorem shared {f ts} (l : Valid ir f ts) (r : Valid other f ts) : Shared ir other f := by
  refine .intro (fact l) (.intro (fact r) ?_)
  intro a hit v matchView
  let .intro xs (.intro left right) := sharedRows l r a hit
  let .intro reads (.intro valid (.intro eq ok)) := left.2.2
  let .intro _ (.intro _ (.intro _ ok')) := right.2.2
  refine .intro reads (.intro (valid v matchView) ?_)
  dsimp only
  rw [matchView.1,<- eq]
  exact .intro ok ok'

def Checked.paired (l : Checked spec ir cert) (r : Checked spec other cert) :
    Ground.Receipt l.theory (fun a d => Valid ir a d /\ Valid other a d) l.packet := by
  have same : l.theory = r.theory := Except.ok.inj (l.expected.symm.trans r.expected)
  have pkt : l.packet = r.packet := Except.ok.inj (l.supplied.symm.trans r.supplied)
  have second : Ground.Receipt l.theory (Valid other) l.packet := by
    rw [same,pkt]; exact r.evidence
  exact l.evidence.combine second

theorem Checked.replacement (l : Checked spec ir cert) (r : Checked spec other cert) :
    Ground.Supported (l.theory.meaning (Shared ir other)) l.theory.claims /\
    exists e, List.Mem e l.theory.atoms /\ Shared ir other e.2 := by
  exact (l.paired r).sound (fun _ _ h => shared h.1 h.2)

end Streams

namespace Heap
open MemoryWorkflow

/-- Different code can ask for the same calls. Heap state and effect
history are determined by the initial state and the ABI transcript. -/
theorem sameHeap {s t u tr tr' xs es fs w w'}
    (l : HeapIR.Drives s tr xs es t w) (r : HeapIR.Drives s tr' xs fs u w') :
    es = fs /\ t = u := by
  generalize eq : xs = ys at r
  induction l generalizing tr' fs u w' ys with
  | done => cases r <;> first | exact .intro rfl rfl | contradiction
  | ask h _ ih =>
    cases r with
    | done => contradiction
    | ask next tail =>
      let .intro head rest := List.cons.inj eq
      let .intro symbol (.intro args _) := Event.mk.inj head
      cases symbol
      cases args
      cases Option.some.inj (h.symm.trans next)
      let .intro log state := ih _ rest tail
      exact .intro (by rw [log]) state

def Shared (m n : IR.Module) (limit : Nat) (c : Case) :=
  Fact m limit c /\ Fact n limit c /\
  exists xs log last i j,
    HeapIR.Runs m limit c.input (c.calls.getD []) i xs log last (.w64 c.expected.toBitVec) /\
    HeapIR.Runs n limit c.input (c.calls.getD []) j xs log last (.w64 c.expected.toBitVec)

theorem shared {m n limit c ts} (l : Valid m limit c ts) (r : Valid n limit c ts) :
    Shared m n limit c := by
  refine .intro (fact l) (.intro (fact r) ?_)
  let .intro i (.intro xs (.intro log (.intro t (.intro a (.intro run _))))) := l.2.2
  let .intro j (.intro ys (.intro alt (.intro u (.intro b (.intro run' _))))) := r.2.2
  have same : xs = ys := (List.cons.inj (a.symm.trans b)).1
  rw [<- same] at run'
  let .intro history final := sameHeap run run'
  rw [<- history,<- final] at run'
  exact .intro xs (.intro log (.intro t (.intro i (.intro j (.intro run run')))))

def Checked.paired (l : Checked spec ir cert) (r : Checked spec other cert) :
    Ground.Receipt l.contract.theory (fun a d => Valid l.module l.contract.limit a d /\
        Valid r.module l.contract.limit a d) l.packet := by
  have same : l.contract = r.contract := Except.ok.inj (l.expected.symm.trans r.expected)
  have pkt : l.packet = r.packet := Except.ok.inj (l.supplied.symm.trans r.supplied)
  have second : Ground.Receipt l.contract.theory (Valid r.module l.contract.limit) l.packet := by
    rw [same,pkt]; exact r.evidence
  exact l.evidence.combine second

theorem Checked.replacement (l : Checked spec ir cert) (r : Checked spec other cert) :
    let p := Shared l.module r.module l.contract.limit
    Ground.Supported (l.contract.theory.meaning p) l.contract.theory.claims /\
    exists e, List.Mem e l.contract.theory.atoms /\ p e.2 := by
  exact (l.paired r).sound (fun _ _ h => shared h.1 h.2)

end Heap
end Gnosis.Verifier.FileProof
