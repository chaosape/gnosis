import Verifier.ReaderRun
import Verifier.TransferFrame
import Verifier.FileBehavior
import Verifier.ScanSummary

/-! Reach the proposed header from the decoded entry with a checked prefix.
The caller's saved values must survive every iteration. The body proof
also applies independently with any compatible linear resource frame. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream IR.Pattern
open Scan (Counts Input Spec Reads)
open Gnosis.Libraries

def entry := "gnosis_main"

def allocation (i : Input) : Gnosis.Language.StreamCall :=
  .mk .newBuffer [.i64 (Int64.ofNat i.capacity)] (.i64 i.handle)

structure Opening where
  argc : Nat
  calls : Calls

def stdin (i : Input) := Opening.mk 0 [allocation i]

def Opening.args (o : Opening) := [Word.w32 (Int32.ofNat o.argc).toBitVec]

def Starts (site : Site) (s : Spec) (i : Input) (saved : Slots) (o : Opening := stdin i) :=
  forall (r : Env) reserve, exists k b j,
    Matches site.g.layout (base site.ports i (.start s.initial) true false) b /\
    Aligned site.g.layout r saved b /\ reserve <= j /\
    (IR.execute site.g.program entry o.args k).follow (events o.calls) =
      some (site.g.run site.read b j)

def constants (pre : Frame) : Row Value := pre.map (fun (j,v) => (j,.literal v))

theorem literal (pre : Frame) (r : Env) : evaluateRow r (constants pre) = pre := by
  induction pre with
  | nil => rfl
  | cons p rest ih =>
    rw [constants,List.map_cons,evaluateRow,List.map_cons]
    exact congrArg (List.cons p) ih

def startCheck (site : Site) (s : Spec) (i : Input) (gas : Nat)
    {fn : IR.Proc} (found : IR.lookup site.g.program entry = some fn)
    (layout : fn.layout = site.g.layout) (o : Opening := stdin i) :
    Except String {saved : Slots // Starts site s i saved o} := do
  let init <- IR.Pattern.initial fn [.literal (.w32 (Int32.ofNat o.argc).toBitVec)]
  let code := fn.layout.code.drop (fn.args.length+1)
  let part <- slice site.g.program gas unrestricted site.g.layout (some site.read.id)
    init.cells empty code ((events o.calls).map Request.fixed)
  if done : part.rest = [] then
    match out : part.out with
    | .finish _ => throw "return before first read"
    | .visit slots =>
      let .up pre <- covers slots (constants (base site.ports i (.start s.initial) true false))
      return .mk slots (by
        intro r n
        let .intro b (.intro entered frame) := init.valid r
        rw [layout] at frame
        let .intro tr (.intro path finish) :=
          part.sound r b (fun _ => none) n (n+gas) frame (by intro _ _ h; contradiction) (Nat.le_refl _)
        rw [out] at finish
        let .intro l (.intro ls (.intro u (.intro j (.intro cut (.intro pos
          (.intro valid (.intro _ (.intro enough endAt)))))))) := finish
        cases Option.some.inj cut
        cases Option.some.inj (site.read.found.symm.trans pos)
        have matchRow := pre _ _ _ valid
        rw [literal] at matchRow
        refine .intro (n+gas+1) (.intro u (.intro j (.intro matchRow
          (.intro valid (.intro enough ?_)))))
        have beginAt : IR.enter fn o.args = some b := entered
        change (IR.execute site.g.program entry o.args _).follow _ = _
        rw [IR.execute,found]
        simp only [IR.start,beginAt]
        change (IR.executeFrom site.g.program (n+gas+1) fn.layout b code).follow _ = _
        rw [layout]
        have same : ((events o.calls).map Request.fixed) = part.used := by
          simpa only [done,List.append_nil] using part.split
        rw [<- same,Request.literal] at path
        exact path.trans (congrArg some endAt))
  throw "missing calls before the first read"

def restored (site : Site) (saved : Slots) (q err : Bool) : Slots :=
  fun j => if site.g.writes j then slots (header site.ports (initial q) false err) j else saved j

variable {site : Site} {s : Spec} {i : Input} {saved : Slots}
  {cs : Calls} {xs : List UInt8} {err : Bool}

theorem restore {b b' : Blocks.Frames.Bank} {c : Counts}
    (old : Aligned site.g.layout (words i c 0) saved b) (keep : Preserved site.g.writes b b')
    (out : Matches site.g.layout (base site.ports i c false err) b') :
    Aligned site.g.layout (words i c 0) (restored site saved c.flag err) b' := by
  have h : Matches site.g.layout (evaluateRow (words i c 0)
      (header site.ports (initial c.flag) false err)) b' := by
    simp only [evaluateRow,header,initial,Counts.start,List.map_cons,List.map_nil,value,words,
      numZero,addZero]
    exact out
  refine .intro out.1 ?_
  intro j v read
  unfold restored at read
  split at read
  . exact h.aligned.2 j v read
  . rename_i deny
    have same := keep j (Bool.eq_false_iff.mpr deny)
    simp only [Blocks.Frames.view,same]
    exact old.2 j v read

def Until (site : Site) (saved : Slots) (i : Input) (cs : Calls) (c : Counts) (err : Bool)
    (o : Opening := stdin i) :=
  forall reserve, exists k b j, Aligned site.g.layout (words i c 0) (restored site saved c.flag err) b /\
    Matches site.g.layout (base site.ports i c false err) b /\ reserve <= j /\
    (IR.execute site.g.program entry o.args k).follow (events (o.calls ++ cs)) =
      some (site.g.run site.leave b j)

theorem Starts.read {o : Opening} (start : Starts site s i saved o) (correct : Correct site s)
    (path : Reads i cs xs err) (small : xs.length < 2^63) :
    Until site saved i cs (s.result xs) err o := by
  intro reserve
  let .intro bound run := (correct i cs xs err path small).1 reserve
  let .intro k (.intro b (.intro j (.intro frame (.intro old (.intro enough beginAt))))) :=
    start (words i (s.result xs) 0) bound
  let .intro u (.intro r (.intro out (.intro keep (.intro le next)))) := run b j frame enough
  refine .intro k (.intro u (.intro r (.intro (restore old keep out) (.intro out (.intro le ?_)))))
  have split : events (o.calls ++ cs) = events o.calls ++ events cs := List.map_append
  rw [split,Trace.follow_append,beginAt,Option.bind_some,next]

open Gnosis.Language.ProgramMachine.Linear (Context Unique)
open Statement.IO

/-- The ordered file requests and the linear context changes use
the very same trace, for arbitrary disjoint caller resources. -/
theorem Starts.framed {o : Opening} (start : Starts site s i saved o) (correct : Correct site s)
    (path : Reads i cs xs err) (small : xs.length < 2^63)
    (canonical : err = true -> Scan.Canonical i cs)
    {id : Nat} (same : i.handle = Int64.ofNat id) (handle : id < 2^63)
    {d : Device} (ready : Ready d id i.capacity) (limit : Nat)
    (extra : Context) (fits : Unique (resources d ++ extra)) :
    Until site saved i cs (s.result xs) err o /\
    exists t, Api.Path (Framed limit extra) d cs t /\ Unique (resources t ++ extra) /\
      Ready t id i.capacity /\ Memory.Channel.view id t.history = [] /\
      received t.history = received d.history ++ xs /\ accepted t.history = accepted d.history := by
  let .intro t (.intro run post) := path.replay (limit := limit) canonical same handle ready
  let .intro framed unique := frameTransfers run path.stable fits
  exact .intro (start.read correct path small) (.intro t (.intro framed (.intro unique post)))

end Gnosis.Verifier.FileProof.Reader
