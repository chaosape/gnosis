import Verifier.CliArguments
import Verifier.ScanWorkflow

/-! The checked scan and the decision function share the same linked
program. The surrounding option loop remains outside both bindings. -/
namespace Gnosis.Verifier.Cli
open Gnosis.Language Gnosis.Verifier.Stream

def Lowered (p : Program) (code : Stmt) (e : Event) (a : Ahead) (cs : Calls) :=
  let env := frame e a
  Statement.Finishes .i32 code env cs (.returned (.i32 (policy e a).code)) cs /\
  Lowering.Preserved p code env
      {remainingCalls := cs} (.returned (.i32 (policy e a).code)) {remainingCalls := cs}

variable {impl spec binding proof li ls lb lp : String}

theorem Verified.emitted (v : Verified li ls lb lp)
    {scan : Scan.Verified impl spec binding proof (some v.lib)} (artifact : Scan.Emitted scan) :
    Compiler.compileProgram scan.source = .ok artifact.ir /\
    Compiler.Machine.render (Compiler.Machine.lower scan.source) = .ok artifact.ir /\
    Scan.Correct scan.source scan.contract.spec /\
    Gnosis.Language.Cli.Installed v.lib scan.source /\
    forall e a cs, Lowered scan.source v.lib.body e a cs := by
  have built := artifact.guarantee
  have found := (v.linked (text := impl) scan.parsed).1
  refine .intro built.1 (.intro built.2.1 (.intro built.2.2.1 (.intro found ?_)))
  intro e a cs
  have checked := v.guarantee e a scan.source cs
  let .intro bound enough := checked.2.2
  refine .intro ((Runs.statement v.pureBody scan.source ..).mp checked.2.1) ?_
  exact Lowering.preserve scan.typed v.pureBody (Linking.resolved scan.typed found)
    (.intro bound enough)

end Gnosis.Verifier.Cli
