import Compiler.IRSafety
import Compiler.IRFuel
import Language.Effects

/-! A memory function is exported under one fixed C symbol. The IR
reader uses a closed signature table, separately from the printer. -/
namespace Gnosis.Compiler.HeapIR
open Gnosis.Language Gnosis.Runtime.HeapABI
open Machine

def entry := "gnosis_heap_main"

def signatures : List IR.Signature :=
  (IR.services.filter fun s => !["gnosis_open_input_arg","gnosis_report_error",
    "gnosis_arg_byte","gnosis_select_inputs"].contains s.name) ++ all.map (fun op => .mk op.name op.result op.args)

def decode := IR.decodeWith signatures

def declaration (sig : IR.Signature) :=
  let args := String.intercalate ", " (sig.inputs.map llvmType)
  s!"declare {llvmType sig.result} @{sig.name}({args})\n"

def emitOne (name : String) (limit : Nat) (f : Function) : Except String String := do
  let root := f.name == name
  let target := if root then entry else "gnosis_local_" ++ f.name
  let fn <- emitFunction target f.params f.result (fun locals => do
    modify fun s => {s with heap := true, root}
    if root then discard <| emitHeap .enter [.mk .i64 (toString limit)]
    genStmt locals f.body)
  return fn.text

def compile (p : Program) (name : String) (limit : Nat) : Except String String := do
  checkProgram p
  let some (.mk _ [(_,.i64)] .i64 _) := lookupFunction p name
    | throw "expected bound memory entry of type i64 -> i64"
  if limit > 1048576 then throw "native heap limit exceeded"
  let functions <- p.functions.mapM (emitOne name limit)
  return prelude ++ String.join (signatures.map declaration) ++ formatDecimalHelper ++
    String.join functions

def header := include_str "../../runtime/heap.h"

theorem interface : header = Runtime.HeapABI.header /\
    (signatures.map IR.Signature.name).Nodup := by decide +kernel

theorem linkage {text : String} {m : IR.Module} (ok : decode text = some m) :
    header = Runtime.HeapABI.header /\
    forall f, List.Mem f m -> forall dst name t args,
      List.Mem (.assign dst (.service name t args)) f.layout.code ->
      List.Mem (IR.Signature.mk name t (args.map Prod.fst)) signatures /\
      (dst = none <-> t = .unit) := by
  refine .intro interface.1 ?_
  intro f inside dst name t args hit
  let .intro pre (.intro tail eq) := List.append_of_mem hit
  have legal := (IR.validityWith ok inside eq).1
  simp only [IR.compatibleWith,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
  refine .intro legal.2 ?_
  rw [<- Option.isNone_iff_eq_none,legal.1,beq_iff_eq]

end Gnosis.Compiler.HeapIR
