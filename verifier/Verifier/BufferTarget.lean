import Verifier.BufferWorkflow
import Verifier.MachineAgreement

/-! Transfer each legal return to both model targets. LLVM agreement
identifies emitted text. Native behavior requires further refinement. -/
namespace Gnosis.Verifier.Stream.BufferSource.Verified
open Gnosis.Language Gnosis.Libraries Gnosis.Compiler.Machine
open Statement

variable {impl spec mapping proof : String} (v : Verified impl spec mapping proof)

private theorem signatureEntry :
    exists arg, lookupFunction v.source v.source.entry =
      some (.mk v.source.entry [(arg,.i32)] .i32 v.fn.body) := by
  have found := v.lookup
  have name : v.fn.name = v.source.entry := eq_of_beq (List.find?_some
    (p := fun fn : Function => fn.name == v.source.entry) found)
  have sig := v.signature
  rw [found]
  cases f : v.fn with
  | mk x params kind body =>
    rw [f] at name sig
    change x = v.source.entry at name
    cases ps : params with
    | nil => simp [ps] at sig
    | cons head tail =>
      rw [show params = head :: tail from ps] at sig
      cases head
      simp at sig
      rename_i arg argTy
      exact .intro arg (by simp [name, sig.1.1, sig.1.2, sig.2])

theorem target {limit : Nat} (enough : v.policy.limit <= limit)
    {text : String} {count : Int32} {cs : Calls} {t : Memory.Heap}
    {value : Value} {n : Nat} (built : v.emit = .ok text)
    (legal : Api.Path (Buffers.Step limit) [] cs t)
    (run : executeWithFuel v.source [.i32 count] {} n cs = (.returned value, {})) :
    let m := lower v.source
    let args := [Word.w32 count.toBitVec]
    List.Mem (value,t) v.policy.contract.results /\ render m = .ok text /\
      (execute m args n).follow (events cs) = some (.done (Word.encode value)) /\
      forall g, Blocks.cost n <= g ->
        (Blocks.Frames.execute (Blocks.lower m) args g).follow (events cs) =
          some (.done (Word.encode value)) := by
  let .intro arg found := v.signatureEntry
  have scope := (v.entry enough count).scope
  have eq := Option.some.inj ((v.entry enough count).entry.symm.trans v.lookup)
  rw [eq] at scope
  have full := Lowering.supportedWordExecution v.typed found scope run
  refine .intro (v.returns enough (count := count) (depth := n) (rest := []) legal
    (by simpa using run)) (.intro (v.emitted built).2.2 (.intro full ?_))
  intro g big
  rw [Blocks.Frames.execution]
  exact (Blocks.execution _ _ big).complete full

end Gnosis.Verifier.Stream.BufferSource.Verified
