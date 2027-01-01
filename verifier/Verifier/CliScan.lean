import Verifier.CliArguments
import Verifier.ScanWorkflow

/-! The checked scan and the decision function share the same linked
program. The separate R parsing proof covers the linked leaf option loop. -/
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

namespace Gnosis.Verifier.Stream.Scan
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli.OptionCode (Linked Sized ParsedExit)

/-- Meaning of the client's R parsing proof. The exit includes the
slot and cursor facts and the argument service derivation at that exit.
This makes no assertion about what the remaining scan driver does. -/
theorem Verified.parsing {i s b p impl spec binding proof : String}
    (lib : Cli.Verified i s b p) (v : Verified impl spec binding proof (some lib.lib))
    {cmd : Gnosis.Language.Cli.Command} (declared : v.command = some cmd)
    (leaf : cmd.children = []) :
    exists e : Linked lib.lib v.source "gnosis_main" cmd,
      forall (argv : View) path r, Sized argv ->
        Cli.Grammar.Admits spec argv.words (path,r) -> ParsedExit e argv path r := by
  let .intro cert := v.linked lib.lib rfl cmd declared leaf
  have rules := v.proofs
  have reviewed := v.reviewed
  rw [declared] at reviewed
  rw [declared, LinkProof.required, leaf] at rules
  refine .intro cert ?_
  intro argv path r size
  exact LinkProof.Checked.parsingRule rules _ (Cli.Invocation cmd argv.words (path,r)) _
    (Cli.Grammar.reviewed_iff reviewed lib ..).mp (cert.parse lib leaf size)

end Gnosis.Verifier.Stream.Scan
