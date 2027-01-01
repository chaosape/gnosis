import Verifier.CommandWorkflow
import Verifier.ExecutionWorkflow
import Verifier.BufferWorkflow
import Verifier.ScanWorkflow
import Verifier.InterfaceReview

namespace Gnosis.Verifier.Review

def scanSnapshot (spec binding : String) (c : Stream.Scan.Contract) : String :=
  let inputs := Stream.Copy.Interface.Inputs.mk spec binding []
  (Lean.Json.mkObj [("format", Lean.toJson "gnosis-scan-interface-1"),
    ("contract", Lean.toJson (c.ns ++ "." ++ c.key)),
    ("scope", Lean.toJson ([c.spec.names.active ++ " loop of gnosis_main", "declared execution and CLI claims"] ++
      (if c.paths.isSome then ["declared entry paths"] else []) ++
      (if c.fold.isSome then ["operand fold claims"] else []) ++
      (if c.exits.isSome then ["CLI exits"] else []))),
    ("inputs", Lean.toJson inputs)]).pretty ++ "\n"

def bufferSnapshot (spec binding : String) (c : Stream.BufferSource.Spec) : String :=
  let inputs := Stream.Copy.Interface.Inputs.mk spec binding []
  (Lean.Json.mkObj [("format", Lean.toJson "gnosis-buffer-interface-1"),
    ("contract", Lean.toJson (c.ns ++ "." ++ c.name)),
    ("scope", Lean.toJson "gnosis_main, all i32 arguments, buffer safety and partial correctness"),
    ("inputs", Lean.toJson inputs)]).pretty ++ "\n"

def commandSnapshot (spec binding : String) (c : Stream.Commands.Contract) : String :=
  let inputs := Stream.Copy.Interface.Inputs.mk spec binding []
  (Lean.Json.mkObj [("format", Lean.toJson "gnosis-command-interface-1"),
    ("namespace", Lean.toJson c.ns),
    ("scope", Lean.toJson "CLI tree, terminal requests and declared executions of gnosis_main"),
    ("inputs", Lean.toJson inputs)]).pretty ++ "\n"


def executionSnapshot (spec binding : String) (c : Stream.Executions.Contract) : String :=
  let inputs := Stream.Copy.Interface.Inputs.mk spec binding []
  (Lean.Json.mkObj [("format", Lean.toJson "gnosis-executions-interface-1"),
    ("namespace", Lean.toJson c.ns),
    ("scope", Lean.toJson (if c.loops.isSome then
        "gnosis_main, argument patterns and all complete paths of the declared transition systems"
      else "gnosis_main, argument patterns and schedules with checked modeled resources")),
    ("inputs", Lean.toJson inputs)]).pretty ++ "\n"

end Gnosis.Verifier.Review
