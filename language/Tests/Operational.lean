import Language.ApiLogic
import Language.Operational
import Language.RandomSum

namespace Gnosis.Language.Tests.Operational

open Gnosis.Language

private def opened : ApiState := { openRng := some 42 }
private def allocated : ApiState :=
  { heap := [(1, .raw)], used := [1], nextId := 2 }
private def valued : ApiState :=
  { heap := [(1, .value 7)], used := [1], nextId := 2 }
private def linked : ApiState :=
  { heap := [(1, .ready 7 Ptr.null)], used := [1], nextId := 2 }

example : applyEvent? ApiState.initial (.rngOpen 42 (some 42)) = some opened := rfl
example : applyEvent? ApiState.initial (.rngOpen (-1) none) = some ApiState.initial := rfl
example : applyEvent? ApiState.initial (.rngOpen 42 none) = none := rfl
example : applyEvent? opened (.rngOpen 9 (some 9)) = none := rfl

example : applyEvent? opened (.alloc (some { id := 1 })) = some
    { heap := [(1, .raw)], used := [1], nextId := 2, openRng := some 42 } := rfl
example : applyEvent? allocated (.alloc none) = some allocated := rfl
example : applyEvent? opened (.alloc (some { id := 2 })) = none := rfl
example : applyEvent? allocated (.alloc (some { id := 1 })) = none := rfl
example : applyEvent? ApiState.initial (.alloc (some Ptr.null)) = none := rfl

example : applyEvent? opened (.draw 42 (.ok 7)) = some opened := rfl
example : applyEvent? opened (.draw 43 (.ok 7)) = none := rfl
example : applyEvent? ApiState.initial (.draw 42 .error) = none := rfl

example : applyEvent? allocated (.storeValue { id := 1 } 7) = some valued := rfl
example : applyEvent? valued (.storeValue { id := 1 } 8) = none := rfl
example : applyEvent? valued (.storeNext { id := 1 } Ptr.null) = some linked := rfl
example : applyEvent? allocated (.storeNext { id := 1 } Ptr.null) = none := rfl
example : applyEvent? valued (.loadValue { id := 1 } 7) = some valued := rfl
example : applyEvent? valued (.loadValue { id := 1 } 8) = none := rfl
example : applyEvent? linked (.loadNext { id := 1 } Ptr.null) = some linked := rfl
example : applyEvent? valued (.loadNext { id := 1 } Ptr.null) = none := rfl

example : applyEvent? allocated (.release { id := 1 }) = some { used := [1], nextId := 2 } := rfl
example : applyEvent? { used := [1] } (.release { id := 1 }) = none := rfl
example : applyEvent? opened (.rngClose 42 (-1)) = some {} := rfl
example : applyEvent? opened (.rngClose 43 0) = none := rfl

example : applyEvent? {} (.stdoutWrite [49, 10] 1) = some { stdout := [49] } := rfl
example : applyEvent? {} (.stdoutWrite [49, 10] 2) = some { stdout := [49, 10] } := rfl
example : applyEvent? {} (.stdoutWrite [49, 10] (-1)) = some {} := rfl
example : applyEvent? {} (.stdoutWrite [49, 10] 3) = none := rfl
example : applyEvent? {} (.stdoutWrite [] 0) = none := rfl

example : (replayTrace ApiState.initial [
    .rngOpen 42 (some 42),
    .alloc (some { id := 1 }),
    .storeValue { id := 1 } 7,
    .storeNext { id := 1 } Ptr.null,
    .loadValue { id := 1 } 7,
    .release { id := 1 },
    .rngClose 42 0,
    .stdoutWrite [55, 10] 2]).isSome := rfl

#guard runHasValidApiTrace
  (runWithFuel RandomSum.program [.u32 3]
    { drawReplies := [.ok 7, .ok 2, .ok 5] } defaultFuel)

#guard !runHasValidApiTrace
  { outcome := .failed "invalid write acceptance"
    heap := []
    openRng := none
    trace := [.stdoutWrite [55, 10] 99]
    stdout := [] }

private def failureAfterAllocation : Program :=
  { entry := "failure_after_allocation"
    functions := [
      { name := "failure_after_allocation"
        params := [("bad", .draw)]
        result := .i32
        body := .bind "cell" (.builtin .allocNode [])
          (.effect (.builtin .drawValue [.var "bad"])
            (.return (.i32Lit 0))) }] }

#guard match checkProgram failureAfterAllocation with
  | .ok () => true
  | .error _ => false

#guard match runWithFuel failureAfterAllocation [.draw .error] {} defaultFuel with
  | { outcome := .failed _, heap := [(1, .raw)], openRng := none, stdout := [], trace := _ } => true
  | _ => false

#guard (runWithFuelHistory failureAfterAllocation [.draw .error] {}
    defaultFuel).history.events == [.alloc (some { id := 1 })]

#guard (runWithFuelHistory failureAfterAllocation [.draw .error] {}
    defaultFuel).history.final == { heap := [(1, .raw)], used := [1], nextId := 2 }

example : ApiTrace ApiState.initial
    (runWithFuel failureAfterAllocation [.draw .error] {} defaultFuel).trace
    (runWithFuelHistory failureAfterAllocation [.draw .error] {} defaultFuel).history.final :=
  runWithFuel_apiTrace failureAfterAllocation [.draw .error] {} defaultFuel

example : ApiTrace ApiState.initial
    (runWithFuel RandomSum.program [.u32 3]
      { drawReplies := [.ok 7, .ok 2, .ok 5] } defaultFuel).trace
    (runWithFuelHistory RandomSum.program [.u32 3]
      { drawReplies := [.ok 7, .ok 2, .ok 5] } defaultFuel).history.final :=
  runWithFuel_apiTrace RandomSum.program [.u32 3]
    { drawReplies := [.ok 7, .ok 2, .ok 5] } defaultFuel

example : ApiState.initial.allocatorSound :=
  ApiState.initial_allocatorSound

example : Not (ApiState.initial.nextId = 0) :=
  (ApiState.next_identity_fresh ApiState.initial
    ApiState.initial_allocatorSound).left

example : Not (List.Mem ApiState.initial.nextId ApiState.initial.used) :=
  (ApiState.next_identity_fresh ApiState.initial
    ApiState.initial_allocatorSound).right

example : (runWithFuelHistory RandomSum.program [.u32 3]
    { drawReplies := [.ok 7, .ok 2, .ok 5] }
    defaultFuel).history.final.allocatorSound :=
  runWithFuel_allocatorSound RandomSum.program [.u32 3]
    { drawReplies := [.ok 7, .ok 2, .ok 5] } defaultFuel

example :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.check
      Gnosis.Language.ApiLogic.equations = true :=
  Gnosis.Language.ApiLogic.equationsAccepted

end Gnosis.Language.Tests.Operational
