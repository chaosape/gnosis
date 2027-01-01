import Verifier.Limits
import Verifier.SelectorOperands

/-! Propose a concrete read script using the structured machine.
Only Selector.check can turn a proposal into invocation evidence. -/
namespace Gnosis.Verifier.Cli.Selector
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Compiler.Machine (Trace Word)
open Gnosis.Libraries.Arguments (View)

def propose (argv : View) : Nat -> Trace Word -> Except String Calls
  | _, .done _ => .ok []
  | 0, _ => .error "selector request limit exceeded"
  | fuel+1, .ask sym [.w32 i, .w64 k] next => do
      if sym != StreamOp.argByte.signature.symbol then
        throw "only argument reads are supported during selection"
      let e := Statement.Argv.read argv (Int32.ofBitVec i) (Int64.ofBitVec k)
      let tail <- propose argv fuel (next (Word.encode e.result))
      return e :: tail
  | _, .timeout => .error "selector execution limit exceeded"
  | _, _ => .error "unexpected selector request or target fault"

def certify {li ls lb lp : String} (v : Verified li ls lb lp)
    (inputs : Gnosis.Language.Cli.Inputs) (p : Program) (argv : View) (fuel : Nat) :
    Except String (Evidence inputs p argv) := do
  let calls <- propose argv fuel (Lowering.start (entry p) argv.words.length fuel)
  check v inputs p argv calls fuel

def summary {inputs : Gnosis.Language.Cli.Inputs} {p : Program} {argv : View}
    (e : Evidence inputs p argv) :=
  s!"PASS selector first={firstOperand argv e.result} count={e.result.operands.length} probes={e.calls.length}"

def report {li ls lb lp : String} (v : Verified li ls lb lp) (src : String)
    (args : List String) : Except String String := do
  let inputs <- Gnosis.Language.Cli.splitInputs v.lib src
  let core <- Source.parseProgram inputs.implementation
  let p := inputs.attach core
  checkProgram p
  let .mk argv _ <- fromWords (args.map (fun a => a.toUTF8.data.toList))
  let e <- certify v inputs p argv Gnosis.Verifier.Limits.depth
  return summary e

end Gnosis.Verifier.Cli.Selector

namespace Gnosis.Verifier.CliCopy

def Checked.invocation {li ls lb lp impl spec mapping proof : String}
    {v : Cli.Verified li ls lb lp} {deps : List String}
    (c : Checked v impl spec mapping proof deps) (words : List Cli.Arg) (fuel : Nat) :
    Except String (Invocation c words) := do
  let .mk argv input <- Cli.Selector.fromWords words
  let e <- Cli.Selector.certify v c.inputs c.program argv fuel
  if range : c.core.contracts.all (fun s => decide (e.result.operands.length < s.limit)) then
    return .mk argv input e (<- c.emit)
      (fun s hit => of_decide_eq_true (List.all_eq_true.mp range s hit))
  else throw "selected operand count outside the copy contract"

end Gnosis.Verifier.CliCopy
