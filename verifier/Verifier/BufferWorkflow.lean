import Verifier.BufferSource
import Verifier.StreamInterface
import Compiler.Render

/-! Bind the universal entry theorem and all mandatory execution witnesses
to the same checked ML program. Proof annotations cannot select the service,
initial heap, argument types, required executions or return condition. -/
namespace Gnosis.Verifier.Stream.BufferSource
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory (Heap)
open Gnosis.Libraries.Memory.Allocator (heap)
open Statement Statement.Finite

def Evidence.check (cert : Evidence) (spec : Spec) (fn : Function) :=
  Finite.check (Finite.Buffer.checkedMoves spec.limit) heap spec.contract fn cert.tree
    cert.raw cert.heads

def Spec.covered (spec : Spec) :=
  !spec.contract.results.isEmpty && spec.contract.results.all fun r =>
    spec.cases.any fun w => decide ((w.result,w.finish) = r)

def Spec.exercises (spec : Spec) (p : Program) (depth : Nat) :=
  spec.cases.all fun w => entryMatches p w.args &&
    w.check (Finite.Buffer.moves spec.limit) p spec.contract.initial depth

structure Verified (impl spec mapping proof : String) where
  source : Program
  fn : Function
  policy : Spec
  cert : Evidence
  lib : Gnosis.Prover.Reasoning.Library
  parsed : ML.parseProgram impl = .ok source
  audited : parseSpec spec = .ok policy
  bound : parseBind policy mapping = .ok ()
  submitted : parseProof policy fn proof lib = .ok cert
  named : source.moduleName = policy.ns /\ source.entry = "gnosis_main"
  lookup : lookupFunction source source.entry = some fn
  signature : fn.params.map Prod.snd = [.i32] /\ fn.result = .i32
  typed : checkProgram source = .ok ()
  initial : policy.contract.initial = []
  checked : cert.check policy fn = true
  covered : policy.covered = true
  witnesses : policy.exercises source cert.depth = true

def verify (impl spec mapping proof : String) (lib : Gnosis.Prover.Reasoning.Library := []) :
    Except String (Verified impl spec mapping proof) := do
  let .mk c audit <- Copy.Interface.parse "spec" (parseSpec spec)
  let .mk () bound <- Copy.Interface.parse "bind" (parseBind c mapping)
  let .mk p source <- Copy.Interface.parse "impl" (ML.parseProgram impl)
  let .mk () typed <- Copy.Interface.parse "types" (checkProgram p)
  if named : p.moduleName = c.ns /\ p.entry = "gnosis_main" then
    match hdr : lookupFunction p p.entry with
    | none => throw "impl: missing entry"
    | some fn =>
      if sig : fn.params.map Prod.snd = [.i32] /\ fn.result = .i32 then
        let .mk cert submitted <- Copy.Interface.parse "proof" (parseProof c fn proof lib)
        if initial : c.contract.initial = [] then
          if checked : cert.check c fn = true then
            if covered : c.covered = true then
              if witnesses : c.exercises p cert.depth = true then
                return .mk p fn c cert lib source audit bound submitted named hdr sig typed initial checked covered witnesses
              else throw "proof: required execution did not reach its result and consume its full script"
            else throw "spec: missing required return cases"
          else if !cert.tree.check (c.contract.table (Finite.Buffer.checkedMoves c.limit) cert.heads) fn.result then
            throw "proof: unsafe block or guard, unsupported request or insufficient loop invariant"
          else throw "proof: invalid entry assertion or R control edge"
        else throw "spec: expected an empty heap"
      else throw "impl: expected gnosis_main : i32 -> i32"
  else throw "impl: namespace or entry differs from binding"

variable {impl spec mapping proof : String} (v : Verified impl spec mapping proof)

namespace Verified

theorem accepts (count : Int32) : entryMatches v.source [.i32 count] = true := by
  have shape := v.signature.1
  rw [entryMatches, v.lookup]
  cases h : v.fn.params with
  | nil => simp [h] at shape
  | cons x xs =>
    simp [h] at shape
    simp [h, shape.2, shape.1, valueOfType]

variable {limit : Nat}

def entry (enough : v.policy.limit <= limit) (count : Int32) :
    Request.Entry (Buffers.Step limit) heap (invariant heap v.policy.contract.states)
      v.source [.i32 count] v.policy.contract.initial (outcomes heap v.policy.contract.results) :=
  Finite.entry (Finite.Buffer.covers enough) (fun _ _ h => Memory.Allocator.heap_inj h)
    v.typed v.lookup (v.accepts count) v.checked

/-- Every legal return, for any count, depth and unused suffix. -/
theorem returns (enough : v.policy.limit <= limit) {count : Int32} {depth : Nat} {used rest : Calls} {t : Heap} {x : Value}
    (legal : Api.Path (Buffers.Step limit) [] used t)
    (run : executeWithFuel v.source [.i32 count] {} depth (used ++ rest) =
      (.returned x, {remainingCalls := rest})) :
    List.Mem (x,t) v.policy.contract.results := by
  rw [<- v.initial] at legal
  exact Finite.returns (Finite.Buffer.covers enough) (Buffers.agreement _) v.typed v.lookup
    (v.accepts count) v.checked legal run

theorem required (w : Scenario Heap) (listed : List.Mem w v.policy.cases) :
    Api.Path (Buffers.Step v.policy.limit) [] w.calls w.finish /\
    executeWithFuel v.source w.args {} v.cert.depth w.calls = (.returned w.result, {}) /\
    WithEffects (Memory.Buffer.theory v.policy.limit) Memory.Buffer.stepSlot (heap []) (heap w.finish)
      v.fn.result v.fn.body (parameters v.fn w.args) w.calls (.returned w.result) [] := by
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp v.witnesses w listed)
  have app := Finite.entry (Finite.Buffer.covers (Nat.le_refl v.policy.limit)) (fun _ _ h => Memory.Allocator.heap_inj h)
    v.typed v.lookup ok.1 v.checked
  have hit := Scenario.witness (Finite.Buffer.exact _) (Buffers.agreement _) app ok.2
  have same : app.fn = v.fn := Option.some.inj (app.entry.symm.trans v.lookup)
  rw [same] at hit
  rw [<- v.initial]
  exact hit

/-- Every specified outcome occurs. The scripts are fixed by the spec. -/
theorem realized (r : Prod Value Heap) (hit : List.Mem r v.policy.contract.results) :
    exists w, List.Mem w v.policy.cases /\ (w.result,w.finish) = r /\
      Api.Path (Buffers.Step v.policy.limit) [] w.calls r.2 /\
      executeWithFuel v.source w.args {} v.cert.depth w.calls = (.returned r.1, {}) := by
  have cases := (Bool.and_eq_true_iff.mp v.covered).2
  let .intro w (.intro listed eq) := List.any_eq_true.mp (List.all_eq_true.mp cases r hit)
  have same : (w.result,w.finish) = r := of_decide_eq_true eq
  subst r
  have ok := v.required w listed
  exact .intro w (.intro listed (.intro rfl (.intro ok.1 ok.2.1)))

private theorem argument {args : List Value} (ok : entryMatches v.source args = true) :
    exists x, args = [.i32 x] := by
  have shape := v.signature.1
  rw [entryMatches, v.lookup] at ok
  cases h : v.fn.params with
  | nil => simp [h] at shape
  | cons x xs =>
    simp [h] at shape
    simp only [h, shape.2] at ok
    cases args with
    | nil => contradiction
    | cons a tail =>
      have n := eq_of_beq (Bool.and_eq_true_iff.mp ok).1
      have len : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj n.symm)
      subst tail
      have ty : valueOfType x.2 a = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
      rw [shape.1] at ty
      cases a <;> first | contradiction | exact .intro _ rfl

/-- Exact set of possible return pairs over all counts and legal scripts.
This does not say that each input terminates or forces a particular pair. -/
theorem returns_iff (enough : v.policy.limit <= limit) (x : Value) (t : Heap) :
    List.Mem (x,t) v.policy.contract.results <->
      exists count n cs, Api.Path (Buffers.Step limit) [] cs t /\
        executeWithFuel v.source [.i32 count] {} n cs = (.returned x, {}) := by
  constructor
  . intro hit
    let .intro w (.intro listed (.intro _ (.intro legal run))) := v.realized (x,t) hit
    let .intro count args := v.argument (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp v.witnesses w listed)).1
    rw [args] at run
    exact .intro count (.intro _ (.intro _ (.intro (Finite.Buffer.larger enough legal) run)))
  . intro h
    let .intro count (.intro n (.intro cs (.intro legal run))) := h
    exact v.returns enough (count := count) (depth := n) (rest := []) legal (by simpa using run)

/-- The invariant holds at interrupted boundaries too. At a pending
operation the continuation is safe for every permitted reply. -/
theorem safety (enough : v.policy.limit <= limit) (count : Int32) (n : Nat) (cs : Calls) :
    let (outcome,last) := executeWithFuel v.source [.i32 count] {} n cs
    exists used rest, cs = used ++ rest /\ last = {remainingCalls := rest} /\
      forall t, Api.Path (Buffers.Step limit) [] used t ->
        List.Mem t v.policy.contract.states /\
        exists edge, Prefix.Observed (Buffers.Step limit)
          (Request.valid heap (invariant heap v.policy.contract.states))
          (Request.ensures heap (outcomes heap v.policy.contract.results))
          ((v.entry enough count).action n) used rest t outcome edge := by
  have report := (v.entry enough count).inspect (Buffers.agreement _) n cs
  cases run : executeWithFuel v.source [.i32 count] {} n cs with
  | mk outcome last =>
    rw [run] at report
    let .intro used (.intro rest (.intro split (.intro frame all))) := report
    refine .intro used (.intro rest (.intro split (.intro frame ?_)))
    intro t legal
    rw [<- v.initial] at legal
    let .intro stable (.intro edge (.intro _ seen)) := all t legal
    exact .intro ((invariant_iff (state := heap) (fun _ _ h => Memory.Allocator.heap_inj h)).mp stable)
      (.intro edge seen)

def emit := Compiler.Machine.checked v.source

theorem emitted {text : String} (ok : v.emit = .ok text) :
    ML.parseProgram impl = .ok v.source /\ Compiler.compileProgram v.source = .ok text /\
      Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok text :=
  .intro v.parsed (Compiler.Machine.checked_ok ok)

end Verified
end Gnosis.Verifier.Stream.BufferSource
