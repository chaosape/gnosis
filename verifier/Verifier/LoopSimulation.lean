import Verifier.LoopFrame
import Verifier.FileBehavior
import Prover.LoopRule

/-! A local simulation proof for a loop in a decoded file. Each edge
runs to the next visit with fresh register assumptions. Path length is
unbounded. Each particular completed path has a finite fuel bound. -/
namespace Gnosis.Verifier.FileProof.Loops
open Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream Gnosis.Verifier.Stream.ProtocolLoop
open IR.Pattern

def entry := "gnosis_main"

def code (d : Spec) : Value :=
  match d.status with
  | .constant i => .literal (.w32 i.toBitVec)
  | _ => .counter (key "count") 0

theorem code_eq (d : Spec) (argc : Nat) (cs : Calls) :
    value (environment argc (d.counts cs)) (code d) = .w32 (d.status.code cs).toBitVec := by
  unfold code Spec.counts
  cases d.status <;> simp [value,key,environment,totals,Result.code]

def Starts (m : IR.Module) (site : Site) (d : Spec) (inv : Invariant) :=
  forall argc n, exists k, Revisit m site (layout inv d.start) argc zeros n
    (IR.execute m entry [.w32 (Int32.ofNat argc).toBitVec] k) (events d.before)

def Moves (m : IR.Module) (site : Site) (d : Spec) (inv : Invariant) (gas : Nat) (e : Edge) :=
  forall argc counts b n k, At site (layout inv e.src) argc counts b -> n + (gas+1) <= k ->
    Revisit m site (layout inv e.dst) argc (advance counts (some (d.counts e.calls))) n
      (runAt m site b k) (events e.calls)

def Exits (m : IR.Module) (site : Site) (d : Spec) (inv : Invariant) (gas : Nat) :=
  forall argc counts b k, At site (layout inv d.stop) argc counts b -> gas+1 <= k ->
    (runAt m site b k).follow (events d.after) = some (.done (value (environment argc counts) (code d)))

def Summary (m : IR.Module) (site : Site) (d : Spec) (inv : Invariant) :=
  forall argc cs, Path d d.start cs d.stop -> exists bound, forall b k,
    At site (layout inv d.start) argc zeros b -> bound <= k ->
    (runAt m site b k).follow (events (cs ++ d.after)) = some (.done (.w32 (d.status.code cs).toBitVec))

def Behavior (ir : String) (d : Spec) :=
  forall argc cs, Path d d.start cs d.stop ->
    File.Included ir entry argc (events (d.before ++ cs ++ d.after)) (.w32 (d.status.code cs).toBitVec)

variable {m : IR.Module} {site : Site} {gas : Nat} {d : Spec} {inv : Invariant}

def startCheck (m : IR.Module) (site : Site) (gas : Nat) (d : Spec) (inv : Invariant)
    (found : IR.lookup m entry = some site.fn) : Except String (PLift (Starts m site d inv)) := do
  let init <- initial site.fn [.counter "" 0]
  let .up first <- checkVisit m site gas init.cells (site.fn.layout.code.drop (site.fn.args.length+1))
    (events d.before) none (layout inv d.start)
  return .up (by
    intro argc n
    let .intro b (.intro enter frame) := init.valid (environment argc zeros)
    have entered : IR.enter site.fn [.w32 (Int32.ofNat argc).toBitVec] = some b := by
      simpa [environment,value] using enter
    refine .intro (n + (gas+1)) ?_
    rw [IR.execute,found]
    simp only [IR.start,entered]
    exact first argc zeros b n _ frame (Nat.le_refl _))

def exitCheck (m : IR.Module) (site : Site) (gas : Nat) (d : Spec) (inv : Invariant) :
    Except String (PLift (Exits m site d inv gas)) := do
  let part <- slice m gas unrestricted site.fn.layout (some site.label) (abstractSlots (layout inv d.stop))
    empty site.code ((events d.after).map Request.fixed)
  if done : part.rest = [] then
    match h : part.out with
    | .visit _ => throw "loop does not exit from final state"
    | .finish v =>
      if status : v = code d then
        return .up (by
          intro argc counts b k frame fuel
          cases k with
          | zero => omega
          | succ j =>
            let .intro t (.intro path endAt) := part.sound _ b (fun _ => none) 0 j frame
              (by intro _ _ h; contradiction) (by omega)
            rw [h,status] at endAt
            have same : events d.after = part.used.map (Request.event (environment argc counts)) := by
              exact (Request.literal (environment argc counts) (events d.after)).symm.trans (congrArg _ (by simpa only [done,List.append_nil] using part.split))
            rw [same]
            exact path.trans (congrArg some endAt))
      throw "wrong loop status expression"
  throw "unconsumed calls at loop exit"

def edgeCheck (m : IR.Module) (site : Site) (gas : Nat) (d : Spec) (inv : Invariant) (e : Edge) :
    Except String (PLift (Moves m site d inv gas e)) :=
  (checkVisit m site gas (abstractSlots (layout inv e.src)) site.code (events e.calls)
    (some (d.counts e.calls)) (layout inv e.dst)).mapError (fun msg => s!"edge {e.src} to {e.dst}: {msg}")

private theorem eventsAppend (xs ys : Calls) : events (xs ++ ys) = events xs ++ events ys := by
  simp [events]

theorem iterate (all : Symbolic.Every d.edges (Moves m site d inv gas))
    (stop : Exits m site d inv gas) (argc : Nat) {x : String} {cs : Calls}
    (walk : Path d x cs d.stop) (pre : Calls) :
    exists bound, forall b k, At site (layout inv x) argc (d.counts pre) b -> bound <= k ->
      (runAt m site b k).follow (events (cs ++ d.after)) =
        some (.done (.w32 (d.status.code (pre ++ cs)).toBitVec)) := by
  generalize last : d.stop = z at walk
  induction walk generalizing pre with
  | done =>
    rw [<- last]
    refine .intro (gas+1) ?_
    intro b k frame enough
    simpa only [code_eq,List.append_nil,List.nil_append] using stop argc (d.counts pre) b k frame enough
  | @more a b c cs tail edge _ ih =>
    let .intro n later := ih (pre ++ cs) last
    refine .intro (n + (gas+1)) ?_
    intro bank k frame enough
    let .intro u (.intro j (.intro next (.intro le path))) := all _ edge argc _ bank n k frame enough
    have state : At site (layout inv b) argc (d.counts (pre ++ cs)) u := by
      rw [Spec.counts,totals_append]; exact next
    rw [<- List.append_assoc pre, List.append_assoc cs,eventsAppend,Trace.follow_append,path]
    exact later u j state le

theorem inductionStep (all : Symbolic.Every d.edges (Moves m site d inv gas))
    (stop : Exits m site d inv gas) : Summary m site d inv := by
  intro argc cs walk
  have h := iterate all stop argc walk []
  rw [Spec.counts,totals_nil,List.nil_append] at h
  exact h

theorem attach {ir : String} (dec : IR.decode ir = some m)
    (start : Starts m site d inv) (body : Summary m site d inv) : Behavior ir d := by
  intro argc cs walk
  let .intro bound finish := body argc cs walk
  let .intro k (.intro b (.intro j (.intro frame (.intro le path)))) := start argc bound
  apply File.includedOfReplay (fuel := k) dec
  rw [List.append_assoc,eventsAppend,Trace.follow_append,path]
  exact finish b j frame le

abbrev Composition (raw : Logic.Reasoning.Higher.Wire.Raw) :=
  Replayed LoopRule.obligation.rules LoopRule.obligation.goal raw

theorem sound {ir : String} {raw} (cert : Composition raw) (dec : IR.decode ir = some m)
    (start : Starts m site d inv) (all : Symbolic.Every d.edges (Moves m site d inv gas))
    (stop : Exits m site d inv gas) : Behavior ir d :=
  cert.sound (fun
    | 0 => Starts m site d inv
    | 1 => Symbolic.Every d.edges (Moves m site d inv gas)
    | 2 => Exits m site d inv gas
    | 3 => Summary m site d inv
    | 4 => Behavior ir d
    | _ => False) start all stop (fun p => inductionStep p.1 p.2) (attach dec)

end Gnosis.Verifier.FileProof.Loops
