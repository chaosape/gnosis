import Language.ProgramLinear
import Language.ProgramCalls
import Language.MemoryNodes

/-! Focused checks for resolved environment operations and local control. -/

namespace Gnosis.Language.Tests.ProgramMachine

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Libraries.Services
open Gnosis.Language
open Gnosis.Language.ApiCode
open Gnosis.Language.ProgramLogic
open Gnosis.Language.ProgramMachine

private def root : Data := .leaf

private def stopStmt : RStmt := .assign 0 (.var 0)

private def nullValue : Data := valueCode (.ptr Ptr.null)

private def headEnv : Data :=
  envBind (stringCode "head") nullValue .leaf

private theorem lookupHead :
    Api.Holds ProgramMachine.program envLookupSlot
      (pack3Data headEnv (natCode 0) nullValue) :=
  envLookup_head_forward (stringCode "head") nullValue .leaf

example : Api.Holds ProgramMachine.program execSlot (transitionCode
    (runningCode
      (statementControl (.seq stopStmt stopStmt) root) headEnv ApiState.initial)
    noEvent
    (runningCode
      (statementControl stopStmt (sequenceCont stopStmt root))
      headEnv ApiState.initial)) :=
  sequence_forward stopStmt stopStmt root headEnv ApiState.initial

example : Api.Holds ProgramMachine.program execSlot (transitionCode
    (runningCode
      (statementControl (.local "head" .ptr .null stopStmt) root)
      .leaf ApiState.initial)
    noEvent
    (runningCode (statementControl stopStmt (scopeCont root))
      headEnv ApiState.initial)) :=
  local_null_forward "head" stopStmt root .leaf ApiState.initial

example : Api.Holds ProgramMachine.program execSlot (transitionCode
    (runningCode
      (statementControl (.bind "alias" (.var 0) stopStmt) root)
      headEnv ApiState.initial)
    noEvent
    (runningCode (statementControl stopStmt (scopeCont root))
      (envBind (stringCode "alias") nullValue headEnv)
      ApiState.initial)) :=
  bind_variable_forward "alias" 0 stopStmt root headEnv nullValue
    ApiState.initial lookupHead

example : Api.Holds ProgramMachine.program execSlot (transitionCode
    (runningCode
      (statementControl (.assign 0 (.var 0)) root)
      headEnv ApiState.initial)
    noEvent
    (runningCode (unitControl root) headEnv ApiState.initial)) :=
  assign_variable_forward 0 0 root headEnv nullValue headEnv
    ApiState.initial lookupHead
    (envUpdate_head_forward (stringCode "head") nullValue .leaf nullValue)

example : Api.Holds ProgramMachine.program execSlot (transitionCode
    (runningCode
      (statementControl (.bind "node" (.builtin .allocNode []) stopStmt) root)
      headEnv ApiState.initial)
    (eventCode (.alloc none))
    (runningCode (statementControl stopStmt (scopeCont root))
      (envBind (stringCode "node") nullValue headEnv)
      ApiState.initial)) :=
  bind_alloc_failure_forward "node" stopStmt root headEnv ApiState.initial
    ApiCorrespondence.initial

private def firstNode : Ptr := { id := 1 }

example : Api.Holds ProgramMachine.program execSlot (transitionCode
    (runningCode
      (statementControl (.bind "node" (.builtin .allocNode []) stopStmt) root)
      headEnv ApiState.initial)
    (eventCode (.alloc (some firstNode)))
    (runningCode (statementControl stopStmt (scopeCont root))
      (envBind (stringCode "node") (valueCode (.ptr firstNode)) headEnv)
      { heap := [(1, .raw)], used := [1], nextId := 2 })) :=
  bind_alloc_success_forward "node" stopStmt root headEnv ApiState.initial
    firstNode ApiCorrespondence.initial
    rfl (by decide) (by decide)

/- An API step can be legal by itself and impossible at this instruction. -/
example : ApiStep .initial (.alloc none) .initial := .allocFailure _

example (out : Data) :
    Not (At (.bind "rng" (.builtin .rngOpen []) stopStmt) root headEnv .initial
      (eventCode (.alloc none)) out) :=
  open_rejects_alloc _ _ _ _ _ _ _ ApiCorrespondence.initial

example (out : Data) :
    Not (At (.effect (.builtin .releaseNode [.var 0]) stopStmt) root headEnv .initial
      noEvent out) :=
  (noSilentService _ _ _ _ .releaseNode [.var 0] rfl "unused" stopStmt).2

private def opened (h : Int32) : ApiState := { openRng := some h }

private theorem goodOpened {h : Int32} (pos : h >= 0) : ApiCorrespondence.Good (opened h) :=
  ApiCorrespondence.preserves (.openSuccess .initial h pos rfl) ApiCorrespondence.initial

example : ApiStep (opened 42) (.draw 42 (.ok 7)) (opened 42) :=
  .draw _ _ _ rfl

example (out : Data) :
    Not (At (.bind "result" (.builtin .rngDraw [.var 0]) stopStmt)
      root (envCode [("handle", .i32 13)]) (opened 42)
      (eventCode (.draw 42 (.ok 7))) out) := by
  intro step
  have wrong := drawHandle root (opened 42) out [("handle", .i32 13)]
    0 "handle" 13 42 rfl (.ok 7) stopStmt (goodOpened (by decide)) "result" step
  exact (by decide : Not ((13 : Int32) = 42)) wrong

/- Resolving the first shadowed name must leave the other binding alone. -/
example : Update (envCode [("x", .i32 0), ("x", .i32 7)]) 0 (valueCode (.i32 9))
    (envCode [("x", .i32 9), ("x", .i32 7)]) :=
  (namedUpdate { locals := [("x", .i32 0), ("x", .i32 7)] } "x" 0 rfl (.i32 9) _).mpr
    (.intro { locals := [("x", .i32 9), ("x", .i32 7)] } (.intro rfl rfl))

/- Both temporary bindings expire. Assignment to an outer local survives. -/
private def temporaryBindings : Stmt :=
  .local "inner" .bool (.boolLit true)
    (.bind "tmp" (.var "inner") (.assign "outer" (.var "tmp")))

example : (evalStmt {} {entry := "test", functions := []} .i32 { locals := [("outer", .bool false)] }
    8 temporaryBindings).run {} = (.ok (.continued { locals := [("outer", .bool true)] }), {}) := by
  simp only [temporaryBindings, evalStmt]
  rfl

private def node2 : Ptr := { id := 2 }
private def node3 : Ptr := { id := 3 }
private def three : ApiState :=
  { heap := [(3, .ready 5 node2), (2, .ready 2 firstNode), (1, .ready 7 Ptr.null)]
    used := [3, 2, 1]
    nextId := 4
    openRng := some 42 }

private theorem ordered : Linear.Walk (Linear.cells three.heap) node3 [5, 2, 7] :=
  Memory.Chain.resultWalk [7, 2, 5] .initial Ptr.null [] ApiState.initial_allocatorSound .empty

/- The first fact below describes node 2, but traversal starts at 3.
No fact represents the list as a whole. -/
private def shuffled : Linear.Context :=
  [Linear.cell 2 (.ready 2 firstNode), Linear.cell 3 (.ready 5 node2),
   Linear.cell 1 (.ready 7 Ptr.null)]

private theorem changeOrder : (Linear.cells three.heap).Perm shuffled :=
  .swap _ _ _

example : Linear.Walk shuffled node3 [5, 2, 7] := ordered.exchange changeOrder

example : Not (Linear.Walk shuffled node3 [2, 5, 7]) := by
  intro wrong
  have unique := Linear.uniqueCells (xs := three.heap) (by decide)
  have eq := ordered.determined unique (wrong.exchange changeOrder.symm)
  exact (by decide : Not (([5, 2, 7] : List Int32) = [2, 5, 7])) eq

example (v w : Node) (rest : Linear.Context) :
    Not (Linear.Unique (Linear.cell 1 v :: Linear.cell 1 w :: rest)) :=
  Linear.noAliasClaim 1 v w rest

example (other : Linear.Context) :
    Linear.Replace [Linear.cell 1 .raw] [Linear.cell 1 (.value 7)]
      (other ++ [Linear.cell 1 .raw]) (Linear.cell 1 (.value 7) :: other) :=
  .intro other (.intro List.perm_append_comm .rfl)

end Gnosis.Language.Tests.ProgramMachine
