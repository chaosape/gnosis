import Verifier.Cli
import Verifier.CopyCleanup
import Verifier.StatementCoverage
import Verifier.MachineGuarantee
import Verifier.EnvironmentGuarantee

/-! Stream contracts start after input selection. Check their proofs
in the final function table as well as checking the selector's controller.
The actual selection of a suffix remains a separate obligation. -/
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
  reviewed : Gnosis.Language.Cli.declared mapping = .ok inputs.command
  declared : inputs.command.isSome = true
  core : Copy.Verified inputs.implementation spec mapping proof deps
  typed : checkProgram (inputs.attach core.source) = .ok ()
  coverage : Statement.covers (inputs.attach core.source) = true
  installed : Installed v.lib (inputs.attach core.source)
  restricted : inputs.selector.functions.all (fun f => allowed f.body) = true
  checked : forall b, List.Mem b core.bindings ->
    Copy.Discharged (inputs.attach core.source) core.contracts core.certificates b

def verify (v : Cli.Verified li ls lb lp) (i : Copy.Interface spec mapping deps)
    (impl proof : String) : Except String (Checked v impl spec mapping proof deps) := do
  let .mk inputs split <- Copy.Interface.parse "impl" (splitInputs v.lib impl)
  let .up reviewed <- Gnosis.Language.Cli.checkCommand mapping inputs.command
  let .up declared <- Gnosis.Language.Cli.checkMode true inputs.command
  let core <- i.verifyBody inputs.implementation proof
  let p := inputs.attach core.source
  let .mk () typed <- Copy.Interface.parse "impl" (checkProgram p)
  let .up coverage <- Statement.checkCoverage p
  if restricted : inputs.selector.functions.all (fun f => allowed f.body) then
    if installed : Installed v.lib p then
      let .up checked <- Copy.checkBindings p core.contracts core.eligible core.certificates core.bindings
      return .mk inputs split reviewed declared core typed coverage installed restricted checked
    else throw "impl: missing CLI controller"
  else throw "impl: input selector may only read argv, report to stderr or print terminal help"

def Checked.program (c : Checked v impl spec mapping proof deps) :=
  c.inputs.attach c.core.source

def Checked.emit (c : Checked v impl spec mapping proof deps) :=
  c.core.emit (fun p => Compiler.Machine.checked (c.inputs.attach p))

/-- The same typed program contains the checked advance function and
the checked copy entry. The count below measures selected operands. -/
theorem Checked.guarantee (c : Checked v impl spec mapping proof deps)
    (out : Copy.Emitted c.core (fun p => Compiler.Machine.checked (c.inputs.attach p))) :
    splitInputs v.lib impl = .ok c.inputs /\
    Source.parseProgram c.inputs.implementation = .ok c.core.source /\
    Compiler.compileProgram c.program = .ok out.ir /\
    Compiler.Machine.render (Compiler.Machine.lower c.program) = .ok out.ir /\
    Installed v.lib c.program /\
    (forall e a cs, Runs c.program v.lib.body (Cli.frame e a) cs
      (.returned (.i32 (Cli.policy e a).code)) cs) /\
    exists s, List.Mem s c.core.contracts /\ s.holds c.program /\ Copy.Witnesses c.program s /\
      Copy.TargetContract c.program s /\
      forall n es t, n < s.limit -> Copy.Environment.Run s.capacity (.start n) es t ->
        Copy.Environment.Boundary c.program s.capacity n es t := by
  let .intro b (.intro member eq) := List.mem_map.mp out.bound
  let .intro s _ found _ _ _ _ ok := c.checked b member
  have same : b.target c.program = c.program := by
    simp [Binding.target, program, Inputs.attach, eq]
  change Copy.VerifiedContract (b.target c.program) s at ok
  rw [same] at ok
  have gen := Compiler.Machine.checked_ok (p := c.program) out.compiled
  exact .intro c.split (.intro c.core.parsedSource (.intro gen.1 (.intro gen.2
    (.intro c.installed (.intro (fun e a cs => (v.guarantee e a c.program cs).2.1)
      (.intro s (.intro found (.intro ok.correct (.intro ok.witnesses
        (.intro (.ofSource c.typed ok.supported (fun _ _ _ => ok.copyFromProof))
          (fun _ _ _ bound path => ok.boundary bound path)))))))))))

/-- After selection, replay the bound copy entry with the descriptor
protocol and concrete buffer on the same calls. The compiled source is
identified here. This does not assert runtime refinement. -/
theorem Checked.transfers (c : Checked v impl spec mapping proof deps)
    (out : Copy.Emitted c.core (fun p => Compiler.Machine.checked (c.inputs.attach p))) :
    Compiler.compileProgram c.program = .ok out.ir /\
    exists s, List.Mem s c.core.contracts /\
      forall n cs r, n < s.limit -> Copy.Session s.capacity n cs r ->
        (r.stopped = true -> Copy.Buffer.Canonical cs) ->
        Copy.Buffer.Guarantee c.program s.capacity n cs r := by
  let .intro b (.intro member eq) := List.mem_map.mp out.bound
  let .intro s _ found _ _ _ _ ok := c.checked b member
  have same : b.target c.program = c.program := by
    simp [Binding.target, program, Inputs.attach, eq]
  change Copy.VerifiedContract (b.target c.program) s at ok
  rw [same] at ok
  exact .intro (Compiler.Machine.checked_ok (p := c.program) out.compiled).1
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
