import Verifier.ReaderArguments

/-! Check a chosen invocation against the same reader proof for all
declared environment decisions and all finite input partitions. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream IR.Pattern
open Scan (Spec Input Reads)
open Symbolic (Domain Family)

def opening (a : Command) (s : Spec) (pre : Symbolic.Trace) : Opening :=
  .mk a.view.words.length (a.probes ++ lead s a pre)

structure Entered (site : Site) (s : Spec) (i : Input) (a : Command) where
  pre : Symbolic.Trace
  fixed : pre.all before
  saved : Slots
  starts : Starts site s i saved (opening a s pre)

def prepare (site : Site) (gas : Nat) (s : Spec) (i : Input) (a : Command) (js : List Job) :
    Except String (Option (Entered site s i a)) := do
  let some first := js.find? (fun j => j.trace.contains .block) | return none
  let pre := first.trace.takeWhile (fun e => e != .block)
  if fixed : pre.all before then
    match found : IR.lookup site.g.program entry with
    | none => throw "missing reader entry"
    | some fn =>
      if layout : fn.layout = site.g.layout then
        let .mk saved start <- startCheck site s i gas found layout (opening a s pre)
        return some (.mk pre fixed saved start)
      throw "reader layout differs from entry"
  throw "request before the reader depends on the result"

def Runs (ir : String) (a : Command) (calls : Calls) (status : Int32) :=
  File.Included ir entry a.view.words.length (events (a.probes ++ calls)) (.w32 status.toBitVec)

def Behavior (ir : String) (s : Spec) (i : Input) (a : Command) (j : Job) :=
  forall cs xs, Reads i cs xs j.failed -> xs.length < 2^63 ->
    let calls := Symbolic.calls (world s xs cs a.params) j.trace
    Runs ir a calls j.status /\
      Effects i cs j.failed calls (Symbolic.Resource.data xs j.trace) a.view

variable {site : Site} {s : Spec} {i : Input} {ir : String} {a : Command}

def interaction (gas : Nat) (dec : IR.decode ir = some site.g.program)
    (ok : Correct site s) (start : Option (Entered site s i a)) (j : Job) :
    Except String (PLift (Behavior ir s i a j)) := do
  let .up safe <- Symbolic.Resource.check i.capacity .empty j.trace
  if good : j.trace.all (accurate a) /\ i.handle = 1 then
    if j.trace.contains .block then
      let some launched := start | throw "missing scan entry proof"
      let rest := j.trace.drop (launched.pre.length + 1)
      if eq : j.trace = launched.pre ++ .block :: rest then
        let .mk qs agree <- encodeTrace s rest a.params
        let .up finish <- checkExit site gas launched.saved j.failed qs (.w32 j.status.toBitVec)
        return .up (by
          intro cs xs path small
          refine .intro ?_ (servicePath path s (accurateCalls path s a good.1) good.2 safe)
          have run := completed dec launched.starts ok path small finish
          rw [agree i xs cs] at run
          change Runs _ _ (Symbolic.calls _ j.trace) _
          rw [eq,splice launched.fixed]
          simpa only [opening,Runs,events,List.map_append,List.append_assoc] using run)
      throw "inconsistent requests before scanner entry"
    let .mk qs agree <- encodeTrace s j.trace a.params
    let .up direct <- checkDirect site.g.program gas
      ((events a.probes).map Request.fixed ++ qs) (.w32 j.status.toBitVec) a.view.words.length
    return .up (by
      intro cs xs path _
      refine .intro ?_ (servicePath path s (accurateCalls path s a good.1) good.2 safe)
      let .intro k run := direct (words i (s.result xs) 0)
      rw [List.map_append,Request.literal,agree i xs cs] at run
      unfold Runs events
      rw [List.map_append]
      exact File.includedOfReplay (fuel := k) dec run)
  throw "invalid argument reply or initial buffer handle"

def choice (p : Scan.Paths.Plan) (f : Family) (d : Domain) (active extra : List String)
    (err : Bool) : Job :=
  let use := Scan.Paths.conditions p active (d.tags ++ extra) err
  .mk (f.trace use) (f.status.eval use) err

def outcomes (p : Scan.Paths.Plan) (f : Family) (d : Domain) (active : List String) :=
  ((Symbolic.subsets f.choices).flatMap fun extra =>
    [choice p f d active extra false, choice p f d active extra true]).eraseDups

def Satisfies (ir : String) (s : Spec) (p : Scan.Paths.Plan) (f : Family)
    (d : Domain) (active : List String) (a : Command) :=
  forall (choose : String -> Bool) err cs xs, Reads p.channel.input cs xs err ->
    xs.length < 2^63 ->
    let extra := d.tags ++ f.choices.filter choose
    let actual := Scan.Paths.row p s f a.view a.result active extra err xs cs
    Runs ir a actual.calls actual.status /\
      Effects p.channel.input cs err actual.calls
        (Symbolic.Resource.data xs (f.trace (Scan.Paths.conditions p active extra err))) a.view

theorem selectedOutcome (p : Scan.Paths.Plan) (f : Family) (d : Domain) (active : List String)
    (choose : String -> Bool) (err : Bool) :
    List.Mem (choice p f d active (f.choices.filter choose) err) (outcomes p f d active) := by
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  exact .intro _ (.intro (Symbolic.exhaustive _ _) (by
    cases err
    . exact .head _
    . exact .tail _ (.head _)))

theorem satisfies {p : Scan.Paths.Plan} {f : Family} {d : Domain} {active : List String}
    (all : Symbolic.Every (outcomes p f d active) (Behavior ir s p.channel.input a)) :
    Satisfies ir s p f d active a := by
  intro choose err cs xs path small
  have hit := selectedOutcome p f d active choose err
  have h := all _ hit cs xs path small
  exact h

def replayAt (gas : Nat) (dec : IR.decode ir = some site.g.program) (ok : Correct site s)
    (p : Scan.Paths.Plan) (f : Family) (d : Domain) (active : List String) (a : Command) :
    Except String (PLift (Satisfies ir s p f d active a)) := do
  if f.choices.length > 10 then throw "reader choice limit exceeded"
  let js := outcomes p f d active
  let start <- prepare site gas s p.channel.input a js
  let .up all <- Symbolic.checkAll (interaction gas dec ok start) js
  return .up (satisfies all)

end Gnosis.Verifier.FileProof.Reader
