import Verifier.EntryWitness
import Verifier.OptionProjection
import Verifier.InputDriver
import Verifier.CopyCleanup
import Verifier.StatementCoverage
import Verifier.MachineGuarantee
import Verifier.EnvironmentGuarantee

/-! Stream contracts start after input selection. Check the explicit
driver and replay the proofs in the final function table. For leaf
commands also require a first-operand proof for the actual selector. -/
namespace Gnosis.Verifier.CliCopy
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Inputs splitInputs Installed)

-- Ordinary selector code can read argv and report errors to stderr.
-- Only a terminal help branch can print literal bytes on stdout.
private def literalHelp : Expr -> Bool
  | .i32Lit 0 => true
  | .binary .i32Add a b => literalHelp a && literalHelp b
  | .stream .putByte [.i32Lit 1, .i64Lit byte] => byte == 10 || (byte >= 32 && byte <= 126)
  | _ => false

private def allowedExpr : Expr -> Bool
  | .unary _ e => allowedExpr e
  | .binary _ l r => allowedExpr l && allowedExpr r
  | .stream .argByte [i,k] => allowedExpr i && allowedExpr k
  | .stream .putByte [.i32Lit 2, b] => allowedExpr b
  | .builtin .. | .stream .. => false
  | _ => true

def allowed : Stmt -> Bool
  | .bind _ e k | .local _ _ e k | .effect e k => allowedExpr e && allowed k
  | .assign _ e | .discard e | .return e => allowedExpr e
  | .ite (.unary .i32LtZero out) (.return (.i32Lit 0))
      (.return (.binary .i32Sub (.i32Lit 0) (.i32Lit 1))) => literalHelp out
  | .ite e a b | .whileDo e a b => allowedExpr e && allowed a && allowed b
  | .seq a b => allowed a && allowed b
  | .invoke t a b _ f k =>
    t == Gnosis.Language.Cli.target && allowedExpr a && allowedExpr b && allowed f && allowed k
  | .unresolved => false

variable {li ls lb lp : String} {v : Cli.Verified li ls lb lp}
  {impl spec mapping proof : String} {deps : List String}

structure Checked (v : Cli.Verified li ls lb lp) (impl spec mapping proof : String)
    (deps : List String) where
  inputs : Inputs
  split : splitInputs v.lib impl = .ok inputs
  reviewed : Cli.Grammar.Reviewed spec inputs.command
  declared : inputs.command.isSome = true
  core : Copy.Verified inputs.implementation spec mapping proof deps
  typed : checkProgram (inputs.attach core.source) = .ok ()
  launched : checkProgram (inputs.application core.source) = .ok ()
  examples : EntryCase.Checked spec (inputs.application core.source) proof
  exits : Exits.DriverChecked (inputs.attach core.source) spec proof inputs.command
  proofs : LinkProof.Checked (Cli.Grammar.claims spec) proof
    (LinkProof.required [LinkProof.selection, LinkProof.runs] inputs.command)
  first : Cli.OptionCode.First v.lib (inputs.attach core.source) inputs.command
  route : Cli.Driver.Linked (inputs.attach core.source)
  bound : List.Mem core.source.entry (core.bindings.map Binding.entry)
  coverage : Statement.covers (inputs.attach core.source) = true
  installed : Installed v.lib (inputs.attach core.source)
  restricted : inputs.selector.functions.all (fun f => allowed f.body) = true
  checked : forall b, List.Mem b core.bindings ->
    Copy.Discharged (inputs.attach core.source) core.contracts core.certificates b

def verify (v : Cli.Verified li ls lb lp) (i : Copy.Interface spec mapping deps)
    (impl proof : String) (lib : Gnosis.Prover.Reasoning.Library := [])
    (depth : Nat := Limits.depth) :
    Except String (Checked v impl spec mapping proof deps) := do
  let .mk inputs split <- Copy.Interface.parse "impl" (splitInputs v.lib impl)
  let .up reviewed <- Cli.Grammar.check spec inputs.command
  let .up declared <- Gnosis.Language.Cli.checkMode true inputs.command
  let proofs <- LinkProof.check (Cli.Grammar.claims spec) proof
    (LinkProof.required [LinkProof.selection, LinkProof.runs] inputs.command) lib
  let core <- i.verifyBody inputs.implementation proof
  let p := inputs.attach core.source
  let .mk () typed <- Copy.Interface.parse "impl" (checkProgram p)
  let .mk () launched <- Copy.Interface.parse "impl" (checkProgram (inputs.application core.source))
  let route <- Cli.Driver.check p
  let .up coverage <- Statement.checkCoverage p
  if restricted : inputs.selector.functions.all (fun f => allowed f.body) then
    if installed : Installed v.lib p then
      let .up checked <- Copy.checkBindings p core.contracts core.eligible core.certificates core.bindings
      if bound : (core.bindings.map Binding.entry).contains core.source.entry then
        let examples <- EntryCase.check spec launched depth proof lib
        let .up first <- Cli.OptionCode.checkFirst v.lib p inputs.command
        let exits <- Exits.checkDriver v route launched coverage spec proof inputs.command reviewed lib
        return .mk inputs split reviewed declared core typed launched examples exits proofs first route
          (List.contains_iff_mem.mp bound) coverage installed restricted checked
      else throw "missing binding for selected stream function"
    else throw "impl: missing CLI controller"
  else throw "impl: input selector may only read argv, report to stderr or print terminal help"

def Checked.program (c : Checked v impl spec mapping proof deps) :=
  c.inputs.attach c.core.source

/-- Same checked table, starting at the raw Linux argument count. -/
def Checked.application (c : Checked v impl spec mapping proof deps) :=
  Cli.Driver.main c.program

structure Emitted (c : Checked v impl spec mapping proof deps) where
  ir : String
  compiled : Compiler.Machine.checked c.application = .ok ir

theorem Emitted.exitClaims {c : Checked v impl spec mapping proof deps}
    (e : Emitted c) {cmd : Gnosis.Language.Cli.Command} {plan : Exits.Contract}
    (command : c.inputs.command = some cmd) (declared : c.exits.plan = some plan) :
    Compiler.compileProgram c.application = .ok e.ir /\
    Compiler.Machine.render (Compiler.Machine.lower c.application) = .ok e.ir /\
    Gnosis.Prover.Reasoning.Ground.Supported
      (plan.meaning (Exits.ViaSelector c.program spec cmd)) plan.claims := by
  have both := Compiler.Machine.checked_ok e.compiled
  have checked := c.exits.checked
  rw [declared] at checked
  generalize c.exits.outline = o at checked
  rw [command] at checked
  cases checked with
  | proved cert => exact .intro both.1 (.intro both.2 cert.sound)

def Checked.emit (c : Checked v impl spec mapping proof deps) : Except String (Emitted c) :=
  match h : Compiler.Machine.checked c.application with
  | .ok text => .ok (.mk text h)
  | .error msg => .error msg

/-- The same typed program contains the checked advance function and
the checked copy entry. The count below measures selected operands. -/
theorem Checked.guarantee (c : Checked v impl spec mapping proof deps)
    (out : Emitted c) :
    splitInputs v.lib impl = .ok c.inputs /\
    Source.parseProgram c.inputs.implementation = .ok c.core.source /\
    Compiler.compileProgram c.application = .ok out.ir /\
    Compiler.Machine.render (Compiler.Machine.lower c.application) = .ok out.ir /\
    Installed v.lib c.program /\
    (forall e a cs, Runs c.program v.lib.body (Cli.frame e a) cs
      (.returned (.i32 (Cli.policy e a).code)) cs) /\
    exists s, List.Mem s c.core.contracts /\ s.holds c.program /\ Copy.Witnesses c.program s /\
      Copy.TargetContract c.program s /\
      forall n es t, n < s.limit -> Copy.Environment.Run s.capacity (.start n) es t ->
        Copy.Environment.Boundary c.program s.capacity n es t := by
  let .intro b (.intro member eq) := List.mem_map.mp c.bound
  let .intro s _ found _ _ _ _ ok := c.checked b member
  have same : b.target c.program = c.program := by
    simp [Binding.target, program, Inputs.attach, eq]
  change Copy.VerifiedContract (b.target c.program) s at ok
  rw [same] at ok
  have gen := Compiler.Machine.checked_ok (p := c.application) out.compiled
  exact .intro c.split (.intro c.core.parsedSource (.intro gen.1 (.intro gen.2
    (.intro c.installed (.intro (fun e a cs => (v.guarantee e a c.program cs).2.1)
      (.intro s (.intro found (.intro ok.correct (.intro ok.witnesses
        (.intro (.ofSource c.typed ok.supported (fun _ _ _ => ok.copyFromProof))
          (fun _ _ _ bound path => ok.boundary bound path)))))))))))

/-- After selection, replay the bound copy entry with the descriptor
protocol and concrete buffer on the same calls. The compiled source is
identified here. This does not assert runtime refinement. -/
theorem Checked.transfers (c : Checked v impl spec mapping proof deps)
    (out : Emitted c) :
    Compiler.compileProgram c.application = .ok out.ir /\
    exists s, List.Mem s c.core.contracts /\
      forall n cs r, n < s.limit -> Copy.Session s.capacity n cs r ->
        (r.stopped = true -> Copy.Buffer.Canonical cs) ->
        Copy.Buffer.Guarantee c.program s.capacity n cs r := by
  let .intro b (.intro member eq) := List.mem_map.mp c.bound
  let .intro s _ found _ _ _ _ ok := c.checked b member
  have same : b.target c.program = c.program := by
    simp [Binding.target, program, Inputs.attach, eq]
  change Copy.VerifiedContract (b.target c.program) s at ok
  rw [same] at ok
  exact .intro (Compiler.Machine.checked_ok (p := c.application) out.compiled).1
    (.intro s (.intro found (fun _ _ _ => Copy.Buffer.guarantee ok)))

/-- Comparison for all source functions, including the selector. This
does not establish that the selector implements the option policy. -/
theorem Checked.correspondence (c : Checked v impl spec mapping proof deps) :
    Statement.Corresponds c.program :=
  Statement.coveredEntry c.coverage

theorem Checked.controller (c : Checked v impl spec mapping proof deps) (e a cs) :
    Statement.Finishes .i32 v.lib.body (Cli.frame e a) cs
      (.returned (.i32 (Cli.policy e a).code)) cs :=
  (Runs.statement v.pureBody c.program ..).mp (v.guarantee e a c.program cs).2.1

end Gnosis.Verifier.CliCopy
