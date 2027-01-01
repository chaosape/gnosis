import Verifier.HeapBuild

/-! Exercise translation validation independently of the workflow's
exact-file comparison. The low half of the first store is never read.
Changing it must still be observable in the allocator trace. -/
open Gnosis.Compiler Gnosis.Compiler.Machine
open Gnosis.Language Gnosis.Verifier.MemoryWorkflow

private def test : Except String Unit := do
  let source <- Build.load (include_str "../../examples/views/views.impl")
    (include_str "../../examples/views/views.spec") (include_str "../../examples/views/views.bind")
    (include_str "../../examples/views/views.proof")
  let code <- HeapIR.compile source.source source.name source.contract.limit
  let some (_,c) := source.contract.theory.atoms.head? | throw "missing case"
  let some original := HeapIR.decode code | throw "invalid original"
  discard <| Build.checkCase source original c
  let changed := code.replace "gnosis_heap_store64(i64 %t5, i64 %t6)"
    "gnosis_heap_store64(i64 %t5, i64 4294967296)"
  let some m := HeapIR.decode changed | throw "invalid mutation"
  let run <- HeapIR.play 10000 (HeapIR.start source.contract.limit [])
    (IR.execute m HeapIR.entry [.w64 c.input.toBitVec] 10000)
  let ml <- Effects.run source.source source.contract.limit 10000
    (Mixed.start source.body source.parameter c)
  unless run.result == .w64 c.expected.toBitVec && run.last.heap == ml.heap &&
      run.last.phase == .closed && run.log != ml.events do
    throw "mutation must preserve result and cleanup while changing an event"
  match Build.checkCase source m c with
  | .error "heap IR effects, result or final state disagree with source" => pure ()
  | _ => throw "expected a log mismatch"
  let wrong := code.replace "declare i64 @gnosis_heap_load64" "declare i32 @gnosis_heap_load64"
  if (HeapIR.decode wrong).isSome then throw "unexpected declaration width accepted"

def main : IO Unit := do
  IO.ofExcept test
  IO.println "PASS heap IR validation rejects changed effects even with identical result and cleanup"
