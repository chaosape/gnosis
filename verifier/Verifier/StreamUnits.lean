import Verifier.MachineGuarantee

/-! Workflow bridge between separately generated LLVM modules and
the checked whole program. This concerns IR text before clang. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Imported
open Gnosis.Language Gnosis.Compiler

variable {ws wm spec mapping impl proof wi wp : String} {deps : List String}
  {w : Signature ws wm} {i : Interface spec mapping deps}
  {c : Caller i w impl proof} {v : Provider w wi wp}

/-- Code generation needs the typed import, never the other module's
body or evidence. The output is unverified until the link check. -/
def emitCaller (w : Signature ws wm) (impl : String) : Except String String := do
  let t := target w.symbol
  let p <- ML.parseOpen [t] impl
  return callerIR t (<- definitions (Dispatch.lower p).functions)

def emitWriter (w : Signature ws wm) (wi : String) : Except String String := do
  let p <- Source.parseProgram wi
  checkProgram p
  let some f := lookupFunction p p.entry | throw "missing writer"
  if Tokens.qualify p.moduleName p.entry != w.symbol ||
      p.functions != [.mk p.entry Standalone.parameters .i32 f.body] then
    throw "writer does not implement the required signature"
  return writerIR (<- definitions ([exportFunction (target w.symbol) f.body].map Dispatch.lowerFunction))

structure Units (c : Caller i w impl proof) (v : Provider w wi wp) (client writer : String) where
  left : String
  right : String
  callerText : client = callerIR (target w.symbol) left
  writerText : writer = writerIR right
  compiled : Emission c v compileProgram
  definitionsEq : definitions (program c v).functions = .ok (left ++ right)
  together : compiled.ir = moduleHeader ++ (left ++ right)
  rendered : Machine.render (Machine.lower (program c v)) = .ok compiled.ir
  callerBuild : emitCaller w impl = .ok client
  writerBuild : emitWriter w wi = .ok writer

private theorem generatedWriter (v : Provider w wi wp) {text : String}
    (h : definitions [exportFunction (target w.symbol) v.checked.stmt] = .ok text) :
    emitWriter w wi = .ok (writerIR text) := by
  simp only [emitWriter, Dispatch.definitionsLower]
  simp [v.checked.parsed, v.checked.typed, v.checked.entry,
    v.checked.named, v.checked.single, h, bind, Except.bind, pure, Except.pure]

def checkUnits (ok : Linked c v) (client writer : String) :
    Except String (Units c v client writer) := do
  let .mk _ valid <- Interface.parse "compiler" (validate (program c v))
  let .mk left h <- Interface.parse "caller" (definitions c.source.functions)
  let .mk right k <- Interface.parse "writer" (definitions
    [exportFunction (target w.symbol) v.checked.stmt])
  if entry : c.source.entry = "gnosis_main" then
    if eq : client = callerIR (target w.symbol) left then
      if same : writer = writerIR right then
        let compiled : Emission c v compileProgram :=
          .mk _ ok entry (separate valid h k)
        have definitionsEq : definitions (program c v).functions = .ok (left ++ right) :=
          definitions_append ((definitions_install (target w.symbol) v.checked.stmt _).trans h) k
        let .mk _ agree <- Interface.parse "slot lowering"
          (Machine.compareIR (Machine.lower (program c v)) compiled.ir)
        return .mk left right eq same compiled definitionsEq rfl (Machine.compareIR_ok agree)
          (by
            rw [eq]
            simp only [emitCaller, Dispatch.lower, Dispatch.definitionsLower]
            simp [c.parsed, h, bind, Except.bind, pure, Except.pure])
          (by rw [same]; exact generatedWriter v k)
      else throw "writer IR differs from the checked implementation"
    else throw "caller IR differs from the checked implementation"
  else throw "Linux build requires gnosis_main"

theorem Units.guarantee {client writer} (u : Units c v client writer) :
    emitCaller w impl = .ok client /\ emitWriter w wi = .ok writer /\
    client = callerIR (target w.symbol) u.left /\ writer = writerIR u.right /\
    compileProgram (program c v) = .ok (moduleHeader ++ (u.left ++ u.right)) /\
    (forall b s, List.Mem (b,s) i.exports -> Guarantee (program c v) b s) /\
    exists s, List.Mem s i.contracts /\ s.holds (program c v) /\ Witnesses (program c v) s /\
      (forall n cs io, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
        Copied (program c v) s.capacity n cs io) /\
      forall n es t, n < s.limit -> Environment.Run s.capacity (.start n) es t ->
        Environment.Boundary (program c v) s.capacity n es t := by
  have both := u.compiled.compiled
  rw [u.together] at both
  exact .intro u.callerBuild (.intro u.writerBuild (.intro u.callerText (.intro u.writerText
    (.intro both u.compiled.sourceGuarantee.2.2.2.2))))

/-- The erased table emitted by the two units retains every source
observation, including early returns, missing replies and fuel failures.
The interpreter here looks up the call by symbol, before LLVM lowering. -/
theorem Units.dispatch {client writer} (u : Units c v client writer) :
    definitions (Dispatch.lower (program c v)).functions = .ok (u.left ++ u.right) /\
    (forall args script fuel cs,
      Dispatch.executeWithFuel (Dispatch.lower (program c v)) args script fuel cs =
        executeWithFuel (program c v) args script fuel cs) /\
    exists s, List.Mem s i.contracts /\ s.holds (program c v) /\ Witnesses (program c v) s /\
      forall n es t, n < s.limit -> Environment.Run s.capacity (.start n) es t ->
        Environment.Boundary (program c v) s.capacity n es t /\
        (forall e z, Environment.Step s.capacity t e z ->
          exists bound, forall fuel, bound <= fuel ->
            Dispatch.executeWithFuel (Dispatch.lower (program c v)) [.i32 (Int32.ofNat n)]
              {} fuel (Environment.calls es) = (.failed (ReplyPrefix.missing e.call), {})) /\
        (t = .done -> exists bound, forall fuel, bound <= fuel ->
          Dispatch.executeWithFuel (Dispatch.lower (program c v)) [.i32 (Int32.ofNat n)]
            {} fuel (Environment.calls es) = (.returned (.i32 (status (Environment.result es).failed)), {})) := by
  have same := Dispatch.execution u.compiled.linked.typed
  let .intro s (.intro hit (.intro holds (.intro witnesses (.intro _ boundary)))) :=
    u.compiled.sourceGuarantee.2.2.2.2.2
  refine .intro ?_ (.intro same (.intro s (.intro hit (.intro holds (.intro witnesses ?_)))))
  . exact (Dispatch.definitionsLower _).trans u.definitionsEq
  intro n es t small run
  have b := boundary n es t small run
  refine .intro b (.intro ?_ ?_)
  . intro e z step
    let .intro k h := b.waiting e z step
    exact .intro k (fun fuel big => (same _ _ _ _).trans (h fuel big))
  . intro done
    let .intro k h := (b.returns done).execution
    exact .intro k (fun fuel big => (same _ _ _ _).trans (h fuel big))

/-- Both independently supplied modules agree with the definitions of
the machine that makes the checked requests and returns the exit word. -/
theorem Units.targetGuarantee {client writer} (u : Units c v client writer) :
    client = callerIR (target w.symbol) u.left /\ writer = writerIR u.right /\
    Machine.render (Machine.lower (program c v)) = .ok (moduleHeader ++ (u.left ++ u.right)) /\
    exists s, List.Mem s i.contracts /\ s.holds (program c v) /\ Witnesses (program c v) s /\
      TargetContract (program c v) s := by
  have same := u.rendered
  rw [u.together] at same
  exact .intro u.callerText (.intro u.writerText (.intro same u.compiled.target))

end Gnosis.Verifier.Stream.Copy.Writer.Imported
