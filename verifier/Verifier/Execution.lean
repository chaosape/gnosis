import Language.Interpreter
import Language.Operational

/-! Independent expected claims and trace replay for individual executions.

This layer checks a recorded execution by running the deterministic test
interpreter from the exact typed program, input and environment script.  It is
an executable evidence checker.  It does not prove that every permitted
environment choice satisfies a program contract. -/

namespace Gnosis.Verifier

open Gnosis.Language

structure ExecutionClaim where
  program : Program
  entryArgs : List Value
  script : Script
  fuel : Nat := defaultFuel
  expectedExit : Int32
  expectedStdout : List UInt8
  requireEmptyHeap : Bool := true
  requireClosedRng : Bool := true

structure TraceEvidence where
  trace : List Event
  deriving Repr

def matchesExit (expected : Int32) : Outcome -> Bool
  | .returned (.i32 actual) => actual == expected
  | _ => false

structure VerifiedExecution (claim : ExecutionClaim) (evidence : TraceEvidence) where
  run : RunResult
  execution : CheckedRun
  runMatches : run = execution.run
  executionMatches : execution =
    runWithFuelHistory claim.program claim.entryArgs claim.script claim.fuel
  typed : checkProgram claim.program = .ok ()
  arguments : entryMatches claim.program claim.entryArgs = true
  exitMatches : matchesExit claim.expectedExit run.outcome = true
  stdoutMatches : run.stdout = claim.expectedStdout
  traceMatches : run.trace = evidence.trace
  heapClear : claim.requireEmptyHeap = false \/ run.heap = []
  rngClosed : claim.requireClosedRng = false \/ run.openRng = none
  exactRun : run = runWithFuel claim.program claim.entryArgs claim.script claim.fuel

def checkEvidence (claim : ExecutionClaim) (evidence : TraceEvidence) :
    Option (VerifiedExecution claim evidence) :=
  match typed : checkProgram claim.program with
  | .error _ => none
  | .ok _ =>
    if arguments : entryMatches claim.program claim.entryArgs = true then
      let execution :=
        runWithFuelHistory claim.program claim.entryArgs claim.script claim.fuel
      let run := execution.run
      if hExit : matchesExit claim.expectedExit run.outcome = true then
        if hStdout : run.stdout = claim.expectedStdout then
          if hTrace : run.trace = evidence.trace then
            if hHeap : claim.requireEmptyHeap = false \/ run.heap = [] then
              if hRng : claim.requireClosedRng = false \/ run.openRng = none then
                some {
                  run := run
                  execution := execution
                  runMatches := rfl
                  executionMatches := rfl
                  typed := typed
                  arguments := arguments
                  exitMatches := hExit
                  stdoutMatches := hStdout
                  traceMatches := hTrace
                  heapClear := hHeap
                  rngClosed := hRng
                  exactRun := rfl }
              else none
            else none
          else none
        else none
      else none
    else none

theorem VerifiedExecution.apiTrace {claim evidence}
    (verified : VerifiedExecution claim evidence) :
    ApiTrace ApiState.initial verified.run.trace verified.execution.history.final := by
  rw [verified.runMatches]
  exact verified.execution.apiTrace

theorem VerifiedExecution.historyAgrees
    {claim evidence} (verified : VerifiedExecution claim evidence) :
    verified.execution.history.final.matchesRun verified.run = true := by
  rw [verified.runMatches]
  exact verified.execution.stateAgrees

theorem checkEvidence_sound {claim evidence verified}
    (_accepted : checkEvidence claim evidence = some verified) :
    checkProgram claim.program = .ok () /\
    entryMatches claim.program claim.entryArgs = true /\
    matchesExit claim.expectedExit verified.run.outcome = true /\
    verified.run.stdout = claim.expectedStdout /\
    verified.run.trace = evidence.trace /\
    (claim.requireEmptyHeap = false \/ verified.run.heap = []) /\
    (claim.requireClosedRng = false \/ verified.run.openRng = none) /\
    verified.execution.history.final.matchesRun verified.run = true /\
    ApiTrace ApiState.initial verified.run.trace verified.execution.history.final /\
    verified.execution =
      runWithFuelHistory claim.program claim.entryArgs claim.script claim.fuel /\
    verified.run = runWithFuel claim.program claim.entryArgs claim.script claim.fuel := by
  refine And.intro verified.typed ?_
  refine And.intro verified.arguments ?_
  refine And.intro verified.exitMatches ?_
  refine And.intro verified.stdoutMatches ?_
  refine And.intro ?_ ?_
  next => exact verified.traceMatches
  refine And.intro verified.heapClear ?_
  refine And.intro verified.rngClosed ?_
  refine And.intro verified.historyAgrees ?_
  refine And.intro verified.apiTrace ?_
  refine And.intro verified.executionMatches ?_
  exact verified.exactRun

end Gnosis.Verifier
