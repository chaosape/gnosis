import Verifier.ReaderServices

/-! Specialize the existing path families to an empty argument view.
Every declared output choice, byte string, read partition and terminal
outcome is quantified. One checker handles both early returns and
paths through the reader. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream IR.Pattern
open Scan (Input Spec Reads)
open Symbolic (Family Domain)

structure Job where
  trace : Symbolic.Trace
  status : Int32
  failed : Bool
  deriving DecidableEq

def job (p : Scan.Paths.Plan) (f : Family) (extra : List String) (failed : Bool) : Job :=
  let tests := Scan.Paths.conditions p [] extra failed
  .mk (f.trace tests) (f.status.eval tests) failed

def jobs (p : Scan.Paths.Plan) (f : Family) : List Job :=
  ((Symbolic.subsets f.choices).flatMap fun extra =>
    [job p f extra false, job p f extra true]).eraseDups

def Planned (ir : String) (s : Spec) (i : Input) (j : Job) :=
  forall cs xs, Reads i cs xs j.failed -> xs.length < 2^63 ->
    let actual := Symbolic.calls (world s xs cs) j.trace
    File.Included ir entry 0 (events actual) (.w32 j.status.toBitVec) /\
    Effects i cs j.failed actual (Symbolic.Resource.data xs j.trace)

def Fact (ir : String) (s : Spec) (p : Scan.Paths.Plan) (f : Family) :=
  (exists d, List.Mem d f.domains /\ Gnosis.Verifier.Cli.OptionCode.Paths.Matches d parsed /\
    d.tags = []) /\
  forall (choose : String -> Bool) err cs xs, Reads p.channel.input cs xs err ->
    xs.length < 2^63 ->
    let actual := Scan.Paths.row p s f argv parsed [] (f.choices.filter choose) err xs cs
    File.Included ir entry 0 (events actual.calls) (.w32 actual.status.toBitVec) /\
    Effects p.channel.input cs err actual.calls
      (Symbolic.Resource.data xs (f.trace (Scan.Paths.conditions p [] (f.choices.filter choose) err)))

variable {site : Site} {s : Spec} {i : Input} {saved : Slots}
    {ir : String} {p : Scan.Paths.Plan} {f : Family}

def openCall (i : Input) := Symbolic.Event.call .newBuffer
  [.lit (.i64 (Int64.ofNat i.capacity))] (.lit (.i64 i.handle))

def checkJob (gas : Nat) (dec : IR.decode ir = some site.g.program)
    (start : Starts site s i saved) (ok : Correct site s) (j : Job) :
    Except String (PLift (Planned ir s i j)) := do
  let .up safe <- Symbolic.Resource.check i.capacity .empty j.trace
  if clean : j.trace.all noProbes /\ i.handle = 1 then
    match h : j.trace with
    | e :: .block :: rest =>
      if alloc : e = openCall i then
        let .mk qs agree <- encodeTrace s rest
        let .up exit <- checkExit site gas saved j.failed qs (.w32 j.status.toBitVec)
        return .up (by
          intro cs xs path small
          refine .intro ?_ (services path s clean.1 clean.2 safe)
          have run := completed dec start ok path small exit
          rw [agree i xs cs] at run
          rw [h,alloc]
          have eq : Symbolic.calls (world s xs cs) (openCall i :: .block :: rest) =
              (allocation i :: cs) ++ Symbolic.calls (world s xs cs) rest := rfl
          rw [eq, events,List.map_append]
          exact run)
      throw "path allocation disagrees with reader channel"
    | _ =>
      let .mk qs agree <- encodeTrace s j.trace
      let .up direct <- checkDirect site.g.program gas qs (.w32 j.status.toBitVec)
      return .up (by
        intro cs xs path _
        refine .intro ?_ (services path s clean.1 clean.2 safe)
        let .intro k run := direct (words i (s.result xs) 0)
        rw [agree i xs cs] at run
        exact File.includedOfReplay (argc := 0) (fuel := k) dec run)
  throw "expected a first allocation with handle 1 and no argument queries"

def admits (d : Domain) :=
  (d.count.isNone || d.count == some 0) && d.first.isNone && d.tags.isEmpty

theorem selectedJob (p : Scan.Paths.Plan) (f : Family) (choose : String -> Bool) (err : Bool) :
    List.Mem (job p f (f.choices.filter choose) err) (jobs p f) := by
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  exact .intro _ (.intro (Symbolic.exhaustive _ _) (by
    cases err
    . exact .head _
    . exact .tail _ (.head _)))

theorem fact (reach : f.domains.any admits)
    (all : Symbolic.Every (jobs p f) (Planned ir s p.channel.input)) :
    Fact ir s p f := by
  constructor
  . let .intro d (.intro hit yes) := List.any_eq_true.mp reach
    simp only [admits,Bool.and_eq_true,Bool.or_eq_true,Option.isNone_iff_eq_none,
      beq_iff_eq,List.isEmpty_iff] at yes
    exact .intro d (.intro hit (.intro (.intro yes.1.1
      (by intro _ h; rw [yes.1.2] at h; contradiction)) yes.2))
  . intro choose err cs xs path small
    exact all _ (selectedJob p f choose err) cs xs path small

def checkFact (gas : Nat) (dec : IR.decode ir = some site.g.program)
    (start : Starts site s p.channel.input saved) (ok : Correct site s) (f : Family) :
    Except String (PLift (Fact ir s p f)) := do
  if f.choices.length > 10 then throw "reader choice limit exceeded"
  if reach : f.domains.any admits then
    let .up all <- Symbolic.checkAll (checkJob gas dec start ok) (jobs p f)
    return .up (fact reach all)
  throw "reader premise excludes the empty argument view"

end Gnosis.Verifier.FileProof.Reader
