import Verifier.RuntimeArguments
import Verifier.CommandWorkflow

/-! Discharge the argument read assumptions of a successful parser prefix
and of every in-bounds named projection with the runtime adapter. -/
namespace Gnosis.Verifier.Cli.Adapter
open Gnosis.Language Gnosis.Libraries Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Gnosis.Runtime.Arguments (initial)
open Gnosis.Language.Cli (Command operandSlot)
open OptionCode (Sized)
open OptionCode.Projection (Slots start width)

variable {argv : View} {r : Result} {c cmd : Command} {path : List String}

theorem probes (size : Sized argv) {cs : Calls} (h : Statement.Argv.Checks argv cs) :
    exists requests, execute (initial argv.words) requests = some (cs,initial argv.words) := by
  induction cs with
  | nil => exact .intro [] rfl
  | cons e es ih =>
    let .intro i (.intro k eq) := h e (.head _)
    let .intro xs rest := ih (fun _ hit => h _ (.tail _ hit))
    subst e
    refine .intro (.probe i k :: xs) ?_
    rw [execute, Request.run, byte (startup size)]
    simp [rest,Request.event,Statement.Argv.read,bind,Option.bind,pure]

/-- The same selector result suffices for a concrete shift after
any number of valid probes. An empty suffix is permitted. -/
theorem handoff (size : Sized argv) (accepted : Invocation cmd argv.words (path,r))
    {cs : Calls} (h : Statement.Argv.Checks argv cs) :
    exists requests u raw,
      execute (initial argv.words) requests = some (cs,initial argv.words) /\
      Runtime.Arguments.select.run (initial argv.words) (firstOperand argv r).toInt 0 =
        some (.mk (Int32.ofNat r.operands.length).toInt raw false) /\
      Represents raw u /\ u.selected = true /\ u.argv.words = r.operands := by
  let .intro xs valid := probes size h
  let .intro view hv := accepted.handoff size.1
  let s := Driver.State.mk false argv size.1
  have permits := (Driver.permits_iff s (firstOperand argv r)
    (.i32 (.ofNat r.operands.length)) (InputView.code true view.words)).mp
      (Driver.selection size.1 hv.start)
  let .intro a (.intro run (.intro answer (.intro rep (.intro flag _)))) :=
    selection (startup size) (firstOperand argv r)
  let u := (Driver.advance s (firstOperand argv r)).2
  have eq : a.answer = (Int32.ofNat r.operands.length).toInt := by
    rw [Value.i32.inj permits.1]
    exact answer
  have validCount : r.operands.length < 2^31 := by
    have sz := u.size
    unfold fits at sz
    have same : view = u.argv := Arguments.code_inj
      (congrArg (Object.Data.fork .leaf) (Object.Data.fork.inj permits.2).2)
    rw [<- same,hv.selected] at sz
    omega
  have success : a.invalid = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have val := flag.mp bad
    rw [eq, Int32.toInt_ofNat_of_lt validCount] at val
    omega
  have same : view = u.argv := Arguments.code_inj
    (congrArg (Object.Data.fork .leaf) (Object.Data.fork.inj permits.2).2)
  have picked : u.selected = true := by
    have tag := (Object.Data.fork.inj permits.2).1
    change Object.Data.fork .leaf .leaf = (if u.selected then .fork .leaf .leaf else .leaf) at tag
    cases hh : u.selected
    . rw [hh] at tag; contradiction
    rfl
  refine .intro xs (.intro u (.intro a.after (.intro valid (.intro ?_ (.intro rep
    (.intro picked ((congrArg View.words same.symm).trans hv.selected)))))))
  rw [run,<- eq,<- success]

def byteAt (w : List UInt8) (k : Int64) : Int :=
  if k.toInt < 0 then -1 else
    match w[k.toInt.toNat]? with
    | none => -1
    | some b => b.toNat

theorem access (size : Sized argv) {n : Nat} {w : List UInt8} (first : 1 <= n)
    (last : n <= argv.words.length) (hit : argv.words[n-1]? = some w) (k : Int64) :
    Runtime.Arguments.read.run (initial argv.words) (Int32.ofNat n).toInt k.toInt =
      some (.mk (byteAt w k) (initial argv.words) false) := by
  rw [byte (startup size), Statement.Argv.value_int, Arguments.result]
  have sz := size.1
  unfold fits at sz
  simp only [Int32.toInt_ofNat_of_lt (show n < 2^31 by omega)]
  unfold Arguments.get byteAt
  by_cases neg : k.toInt < 0
  . simp [neg]
  simp [neg,show Not ((n : Int) < 1) by omega,hit]

  cases w[k.toNatClampNeg]? <;> rfl

/-- A projection uses the same first-match lookup as the language.
A zero span supplies no read permission. -/
def Named (argv : View) (r : Result) (c : Command) (inner : EvalEnv) :=
  forall name d i, c.operands.zipIdx.find? (fun p => p.1.name == name) = some (d,i) ->
    d.name = name /\
    inner.lookup? (operandSlot i true) = some (.i32 (Int32.ofNat (start argv r i))) /\
    inner.lookup? (operandSlot i false) = some (.i32 (Int32.ofNat (width r d i))) /\
    forall j, j < width r d i ->
      exists w, r.operands[i+j]? = some w /\
        1 <= start argv r i /\ start argv r i + j <= argv.words.length /\
        forall k, Runtime.Arguments.read.run (initial argv.words)
          (Int32.ofNat (start argv r i + j)).toInt k.toInt =
          some (.mk (byteAt w k) (initial argv.words) false)

theorem named (size : Sized argv) (inv : Invocation cmd argv.words (path,r))
    {inner : EvalEnv} (h : Slots c argv r inner) : Named argv r c inner := by
  intro name d i found
  have hit := List.mem_of_find?_eq_some found
  have label := List.find?_some found
  have same : d.name = name := eq_of_beq label
  have values := h _ _ hit
  refine .intro same (.intro values.1 (.intro values.2 ?_))
  intro j bound
  let .intro x (.intro n (.intro w (.intro _ (.intro _ (.intro index
    (.intro _ (.intro first (.intro last (.intro original selected))))))))) :=
    h.read size.1 inv hit bound
  rw [index,Int.toNat_natCast] at last original
  have pos : 1 <= start argv r i := by omega
  refine .intro w (.intro selected (.intro pos (.intro last ?_)))
  rw [show start argv r i - 1 + j = start argv r i + j - 1 by omega] at original
  exact access size (by omega) last original

def Backed (p : Program) (argv : View) (cmd : Command) (out : Selection) :=
  exists name s leaf sp tail env reads,
    lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s) /\
    OptionCode.Tree.Route cmd out.1 leaf /\
    OptionCode.Tree.Located p s (OptionCode.arguments name argv.words.length)
      argv out leaf sp tail env reads /\
    (exists requests, execute (initial argv.words) requests = some (reads,initial argv.words)) /\
    exists a body inner,
      sp.plug (OptionCode.options leaf) (Symbolic.Silent.Pad.plug body a) = s /\
      Named argv out.2 leaf inner /\
      forall b cs v rest, Runs p b inner cs (.returned v) rest ->
        Runs p (sp.plug (OptionCode.options leaf) (a.plug b))
          (OptionCode.arguments name argv.words.length) (reads ++ cs) (.returned v) rest

theorem backed {p : Program} (size : Sized argv) (inv : Invocation cmd argv.words (path,r))
    (h : OptionCode.Tree.EntryAt p argv cmd (path,r)) : Backed p argv cmd (path,r) := by
  let .intro name (.intro s (.intro entry routeInfo)) := h
  let .intro leaf (.intro sp (.intro tail (.intro env (.intro reads (.intro route ok))))) := routeInfo
  let .intro a (.intro body (.intro inner (.intro eq (.intro layout run)))) := ok.operands
  exact .intro name (.intro s (.intro leaf (.intro sp (.intro tail (.intro env (.intro reads
    (.intro entry (.intro route (.intro ok (.intro (probes size ok.probes)
      (.intro a (.intro body (.intro inner (.intro eq (.intro (named size inv layout) run)))))))))))))))

end Gnosis.Verifier.Cli.Adapter

namespace Gnosis.Verifier.Stream.Commands
open Gnosis.Verifier.Cli

theorem Verified.arguments {li ls lb lp impl spec mapping proof : String}
    {lib : Gnosis.Verifier.Cli.Verified li ls lb lp} (w : Verified lib impl spec mapping proof)
    {argv : Gnosis.Libraries.Arguments.View} {out : Selection}
    (size : OptionCode.Sized argv) (ok : Grammar.Admits spec argv.words out) :
    Adapter.Backed w.source argv w.command out :=
  Adapter.backed size ((Grammar.reviewed_iff w.reviewed lib ..).mp ok) (w.arrival size ok)

end Gnosis.Verifier.Stream.Commands
