import Prover.Sections
import Verifier.Review
import Verifier.ServiceInclusion

/-! Read-only release checking. The expected interface and emitted file
are independent inputs. There is no release rule in R or SL. -/
namespace Gnosis.Verifier.Release
open Gnosis.Verifier.Stream Review
open Gnosis.Language (Program lookupFunction)
open Gnosis.Prover.Reasoning (Library)

abbrev Inputs := Copy.Interface.Inputs

inductive Evidence (i : Inputs) (impl proof : String) : Program -> String -> Type where
  | execution (v : Executions.Verified impl i.specification i.binding proof) :
    Evidence i impl proof v.source (executionSnapshot i.specification i.binding v.contract)
  | buffer (v : BufferSource.Verified impl i.specification i.binding proof) :
    Evidence i impl proof v.source (bufferSnapshot i.specification i.binding v.policy)
  | scan {li ls lb lp : String} (cli : Cli.Verified li ls lb lp)
      (v : Scan.Verified impl i.specification i.binding proof (some cli.lib)) :
    Evidence i impl proof v.source (scanSnapshot i.specification i.binding v.contract)
  | command {li ls lb lp : String} (cli : Cli.Verified li ls lb lp)
      (v : Commands.Verified cli impl i.specification i.binding proof) :
    Evidence i impl proof v.source (commandSnapshot i.specification i.binding v.contract)
  | copy {li ls lb lp : String} (cli : Cli.Verified li ls lb lp)
      (v : CliCopy.Checked cli impl i.specification i.binding proof i.dependencies)
      (api : Copy.Interface i.specification i.binding i.dependencies) :
    Evidence i impl proof v.application api.render

structure Receipt (review impl proof ir : String) where
  inputs : Inputs
  source : Program
  canonical : String
  reviewed : Copy.Interface.readInputs review = .ok inputs
  exactReview : review = canonical
  evidence : Evidence inputs impl proof source canonical
  emitted : Gnosis.Compiler.Machine.checked source = .ok ir
  entry : exists x body, lookupFunction source source.entry =
      some (.mk source.entry [(x,.i32)] .i32 body)

variable {review impl proof ir : String}

theorem Receipt.transfers (r : Receipt review impl proof ir) : File.Transfers r.source ir :=
  let .intro _ (.intro _ entry) := r.entry
  File.transfer r.emitted entry

theorem Receipt.artifact (r : Receipt review impl proof ir) :
    Gnosis.Compiler.compileProgram r.source = .ok ir /\
    Gnosis.Compiler.Machine.render (Gnosis.Compiler.Machine.lower r.source) = .ok ir :=
  Gnosis.Compiler.Machine.checked_ok r.emitted

/-- Only releases with an executions section use the finite schedule
theory. The buffer-only mode has its own return relation. -/
def Evidence.executions {i : Inputs} {p : Program} {snapshot : String} :
    Evidence i impl proof p snapshot -> Option EntryCase.Theory
  | .execution v => some v.contract.theory
  | .buffer _ => none
  | .scan _ v => some v.examples.theory
  | .command _ v => some v.contract.examples
  | .copy _ v _ => some v.examples.theory

open Gnosis.Prover.Reasoning.Ground (Output) in
def Evidence.exportExecutions {i : Inputs} {p : Program} {snapshot : String}
    (e : Evidence i impl proof p snapshot) (out : Output) : Except String String :=
  match e with
  | .buffer _ => .error "no executions section"
  | .execution v => v.evidence.output "executions" out
  | .scan _ v => v.examples.derivation.output "executions" out
  | .command _ v => v.cases.output "executions" out
  | .copy _ v _ => v.examples.derivation.output "executions" out

theorem Evidence.lifetime {i : Inputs} {p : Program} {snapshot : String} {t : EntryCase.Theory}
    (e : Evidence i impl proof p snapshot) (exec : e.executions = some t)
    (file : File.Transfers p ir) : File.WithRegistry p ir t := by
  cases e with
  | buffer => contradiction
  | execution v =>
    cases exec
    exact file.withRegistry v.evidence v.registry
  | command _ v =>
    cases exec
    exact file.withRegistry v.cases v.registry
  | scan _ v =>
    cases exec
    exact file.withRegistry v.examples.derivation v.examples.registry
  | copy _ v _ =>
    cases exec
    exact file.withRegistry v.examples.derivation v.examples.registry

theorem Receipt.lifetime {t : EntryCase.Theory} (r : Receipt review impl proof ir)
    (exec : r.evidence.executions = some t) : File.WithRegistry r.source ir t :=
  r.evidence.lifetime exec r.transfers

private def compareArtifact (review ir : String) {i : Inputs} {p : Program} {snapshot : String}
    (checked : Evidence i impl proof p snapshot) : Except String (Receipt review impl proof ir) := do
  let .up same <- Copy.Interface.compareSnapshot i snapshot review
  let .mk text ok <- Copy.Interface.parse "compiler" (Gnosis.Compiler.Machine.checked p)
  if exactFile : text = ir then
    match entry : lookupFunction p p.entry with
    | some (.mk fn [(x,.i32)] .i32 body) =>
      if named : fn = p.entry then
        return .mk i p snapshot same.1 same.2 checked (by rw [ok,exactFile])
          (.intro x (.intro body (by rw [named] at entry; exact entry)))
      throw "invalid entry name"
    | _ => throw "unsupported release entry signature"
  throw "emitted file differs from checked program"

structure Provider where
  source : String
  spec : String
  binding : String
  proof : String

def check (review impl proof ir : String) (cli : Option Provider) (lib : Library)
    (depth : Nat := Limits.depth) : Except String (Receipt review impl proof ir) := do
  let i <- Copy.Interface.readInputs review
  let s := i.specification
  let b := i.binding
  if let some files := cli then
    let v <- Cli.verify files.source files.spec files.binding files.proof
    if Scan.isScan s then
      return <- compareArtifact review ir (.scan (i := i) v (<- Scan.verify impl s b proof (some v.lib) lib depth))
    if Commands.recognizes s then
      return <- compareArtifact review ir (.command (i := i) v (<- Commands.verify v impl s b proof lib depth))
    let api <- Copy.Interface.resolve s b i.dependencies
    let c <- CliCopy.verify v api impl proof lib depth
    return <- compareArtifact review ir (.copy (i := i) v c api)
  if Executions.recognizes s then
    return <- compareArtifact review ir (.execution (i := i) (<- Executions.verify impl s b proof lib depth))
  if BufferSource.recognizes s then
    return <- compareArtifact review ir (.buffer (i := i) (<- BufferSource.verify impl s b proof lib))
  throw "unsupported release contract or missing CLI provider"

end Gnosis.Verifier.Release
