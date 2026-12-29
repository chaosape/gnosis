import Language.ProgramRules

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

open ApiCorrespondence

variable (k env : Data) (s : ApiState) (out : Data)

private theorem labelPair (ev : Event) : exists tag p, eventCode ev = .fork tag p := by
  cases ev <;> exact .intro _ (.intro _ rfl)

theorem external_iff (ev : Event) (inv : Good s) (d : Data) :
    External s (eventCode ev) d <-> exists t, ApiStep s ev t /\ d = ApiCode.state t :=
  recoverStep _ _ ev inv

theorem bindEvent (name : String) (e : RExpr) (body : RStmt) (ev : Event) (inv : Good s) :
    At (.bind name e body) k env s (eventCode ev) out <->
      Matches e env ev /\ exists t, ApiStep s ev t /\
        out = bound name body k env (valueCode (reply ev)) (ApiCode.state t) := by
  rw [bind_iff]
  constructor
  . intro h
    have call := h.resolve_left (fun quiet => by
      let .intro _ ok := quiet
      exact eventCode_ne_noEvent ev ok.1)
    let .intro next (.intro tag (.intro payload (.intro v
      (.intro eq (.intro post (.intro requested ext)))))) := call
    rw [<- eq] at requested ext
    have facts := (request_iff _ _ _ _).mp requested
    let .intro t (.intro step state) := (external_iff s ev inv next).mp ext
    rw [facts.2, state] at post
    exact .intro facts.1 (.intro t (.intro step post))
  . intro h
    let .intro matched (.intro t (.intro step post)) := h
    let .intro tag (.intro payload eq) := labelPair ev
    refine .inr (.intro (ApiCode.state t) (.intro tag (.intro payload
      (.intro (valueCode (reply ev)) (.intro eq (.intro post ?_))))))
    rw [<- eq]
    exact .intro ((request_iff ..).mpr (.intro matched rfl))
      ((external_iff s ev inv _).mpr (.intro t (.intro step rfl)))

theorem effectEvent (e : RExpr) (body : RStmt) (ev : Event) (inv : Good s) :
    At (.effect e body) k env s (eventCode ev) out <->
      Matches e env ev /\ exists t, ApiStep s ev t /\
        out = resume body k env (ApiCode.state t) := by
  rw [effect_iff]
  constructor
  . intro h
    have call := h.resolve_left (fun quiet => by
      let .intro _ ok := quiet
      exact eventCode_ne_noEvent ev ok.1)
    let .intro next (.intro tag (.intro payload (.intro v
      (.intro eq (.intro post (.intro requested ext)))))) := call
    rw [<- eq] at requested ext
    have facts := (request_iff _ _ _ _).mp requested
    let .intro t (.intro step state) := (external_iff s ev inv next).mp ext
    rw [state] at post
    exact .intro facts.1 (.intro t (.intro step post))
  . intro h
    let .intro matched (.intro t (.intro step post)) := h
    let .intro tag (.intro payload eq) := labelPair ev
    refine .inr (.intro (ApiCode.state t) (.intro tag (.intro payload
      (.intro (valueCode (reply ev)) (.intro eq (.intro post ?_))))))
    rw [<- eq]
    exact .intro ((request_iff ..).mpr (.intro matched rfl))
      ((external_iff s ev inv _).mpr (.intro t (.intro step rfl)))

theorem open_rejects_alloc (name : String) (body : RStmt) (p : Option Ptr)
    (inv : Good s) :
    Not (At (.bind name (.builtin .rngOpen []) body) k env s (eventCode (.alloc p)) out) := by
  rw [bindEvent _ _ _ _ _ _ _ _ inv]
  intro h
  have bad := h.1
  simp [Matches, allocNodeExpression, rExprCode, taggedCode, builtinTag, numEq] at bad

theorem bindSilent (name : String) (e : RExpr) (body : RStmt) :
    At (.bind name e body) k env s noEvent out <->
      exists v, out = bound name body k env v (ApiCode.state s) /\ EvalAt e env v := by
  rw [bind_iff]
  simp [noEvent]

theorem effectSilent (e : RExpr) (body : RStmt) :
    At (.effect e body) k env s noEvent out <->
      exists v, out = resume body k env (ApiCode.state s) /\ EvalAt e env v := by
  rw [effect_iff]
  simp [noEvent]

theorem bind_alloc_failure_forward (name : String) (body : RStmt)
    (continuation env : Data) (state : ApiState)
    (good : ApiCorrespondence.Good state) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl
          (.bind name (.builtin .allocNode []) body) continuation)
        env state)
      (eventCode (.alloc none))
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) (valueCode (.ptr Ptr.null)) env) state)) := by
  exact (bindEvent continuation env state _ name (.builtin .allocNode []) body
    (.alloc none) good).mpr (.intro rfl (.intro _ (.intro (.allocFailure state) rfl)))

theorem bind_alloc_success_forward (name : String) (body : RStmt)
    (continuation env : Data) (state : ApiState) (pointer : Ptr)
    (good : ApiCorrespondence.Good state)
    (monotonic : pointer.id = state.nextId)
    (fresh : state.used.contains pointer.id = false)
    (nonnull : pointer.isNull = false) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl
          (.bind name (.builtin .allocNode []) body) continuation)
        env state)
      (eventCode (.alloc (some pointer)))
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) (valueCode (.ptr pointer)) env)
        { state with
          heap := (pointer.id, .raw) :: state.heap
          used := pointer.id :: state.used
          nextId := state.nextId + 1 })) := by
  exact (bindEvent continuation env state _ name (.builtin .allocNode []) body
    (.alloc (some pointer)) good).mpr (.intro rfl (.intro _ (.intro (.allocSuccess state pointer monotonic fresh nonnull) rfl)))

theorem bind_rng_open_success_forward (name : String) (body : RStmt)
    (continuation env : Data) (state : ApiState) (handle : Int32)
    (good : ApiCorrespondence.Good state)
    (positive : handle >= 0)
    (closed : state.openRng = none) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl
          (.bind name (.builtin .rngOpen []) body) continuation)
        env state)
      (eventCode (.rngOpen handle (some handle)))
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) (valueCode (.i32 handle)) env)
        { state with openRng := some handle })) := by
  exact (bindEvent continuation env state _ name (.builtin .rngOpen []) body
    (.rngOpen handle (some handle)) good).mpr (.intro rfl (.intro _ (.intro (.openSuccess state handle positive closed) rfl)))

theorem bind_rng_open_failure_forward (name : String) (body : RStmt)
    (continuation env : Data) (state : ApiState) (status : Int32)
    (good : ApiCorrespondence.Good state)
    (negative : Not (status >= 0))
    (closed : state.openRng = none) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl
          (.bind name (.builtin .rngOpen []) body) continuation)
        env state)
      (eventCode (.rngOpen status none))
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) (valueCode (.i32 status)) env)
        state)) := by
  exact (bindEvent continuation env state _ name (.builtin .rngOpen []) body
    (.rngOpen status none) good).mpr (.intro rfl (.intro _ (.intro (.openFailure state status negative closed) rfl)))

theorem noSilentService (op : Builtin) (args : List RExpr) (service : isService op = true)
    (name : String) (body : RStmt) :
    Not (At (.bind name (.builtin op args) body) k env s noEvent out) /\
    Not (At (.effect (.builtin op args) body) k env s noEvent out) := by
  rw [bindSilent, effectSilent]
  constructor <;> intro h
  all_goals
    let .intro v hv := h
    exact serviceNotPure _ v op args service hv.2

/-- Even when the API accepts a draw, its handle must be read from
the indicated operand. -/
theorem drawHandle (xs : ProgramEnv) (i : Nat) (key : String) (actual supplied : Int32)
    (hit : xs[i]? = some (key, .i32 actual)) (result : DrawResult) (body : RStmt)
    (inv : Good s) (name : String)
    (step : At (.bind name (.builtin .rngDraw [.var i]) body) k (envCode xs) s
      (eventCode (.draw supplied result)) out) :
    actual = supplied := by
  have matchArgs := ((bindEvent _ _ _ _ _ _ _ _ inv).mp step).1
  let .intro arg (.intro expr ev) := matchArgs
  change applyCode .rngDraw (.fork (rExprCode (.var i)) .leaf) =
    applyCode .rngDraw (.fork arg .leaf) at expr
  simp only [applyCode, taggedCode, Data.fork.injEq, true_and, and_true] at expr
  subst arg
  have seen := (evalVar _ _ i).mp ev
  have found := (lookup_iff xs i _).mp seen
  simp [hit, valueCode, taggedCode] at found
  exact (ApiCode.int32_injective found).symm

end Gnosis.Language.ProgramMachine
