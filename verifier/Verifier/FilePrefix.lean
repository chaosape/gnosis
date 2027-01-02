import Verifier.PrefixSupply

/-! Prefix safety at the same file and service boundary as trace
inclusion. No completed execution is required as input. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop.Inclusion
open Gnosis.Language Gnosis.Compiler.Machine Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)
open WindowAdapter
open Symbolic.Resource (memory)

variable {p : Program} {d : Spec} {tr rest : Trace Word} {cs pre tail : Calls}
  {w : Word} {limit fuel : Nat} {ir : String} {argv : View}

theorem residual (pre : Calls) (played : tr.follow (events pre) = some rest)
    (whole : Fits tr (events (pre ++ tail)) w) : Fits rest (events tail) w := by
  induction pre generalizing tr with
  | nil => rw [events,List.map_nil,Trace.follow] at played; cases played; exact whole
  | cons c pre ih =>
    cases tr <;> simp only [events,List.map_cons,Trace.follow] at played <;> try contradiction
    split at played
    . cases whole
      exact ih played (by assumption)
    . contradiction

theorem nextRequest {a : StreamCall}
    (played : tr.follow (events (pre ++ a :: cs)) = some rest)
    (whole : Fits tr (events (pre ++ tail)) w) :
    exists b more, tail = b :: more /\ (event a).symbol = (event b).symbol /\
      (event a).args = (event b).args := by
  rw [events,List.map_append,Trace.follow_append] at played
  cases h : tr.follow (events pre) with
  | none => simp [events] at h; simp [h] at played
  | some r =>
    have suffix := residual pre h whole
    rw [events] at h
    rw [h,Option.bind_some] at played
    cases r <;> simp [Trace.follow] at played
    cases tail with
    | nil => cases suffix
    | cons b tail =>
      cases suffix
      exact .intro b (.intro tail (.intro rfl (.intro played.1.1.symm played.1.2.symm)))

def Compatible (d : Spec) (tr : Trace Word) :=
  forall body, Path d d.start body d.stop ->
    Fits tr (events (d.before ++ body ++ d.after)) (.w32 (d.status.code body).toBitVec)

theorem fileFits {q : Named.Module} (cert : IR.Certified q ir) (name : q.entry = p.entry)
    (agree : forall args fuel, Named.execute q args fuel = execute (lower p) args fuel)
    (sim : forall n, Named.Flat.Corresponds q [.w32 n])
    (ok : Holds p d) (fits : argv.words.length + 1 < 2^31)
    (file : IR.run ir p.entry [.w32 (Int32.ofNat argv.words.length).toBitVec] fuel = some tr) :
    Compatible d tr := by
  rw [<- name,cert.same] at file
  cases file
  intro body path
  let .intro bound enough := (ok.run argv body fits path).2
  have below := (sim (Int32.ofNat argv.words.length).toBitVec).backward fuel _ (Nat.le_max_left _ bound)
  rw [agree] at below
  exact below.fits (enough _ (Nat.le_max_right ..)).2.1

theorem recoverPrefix (live : Live d) (pool : PoolSafety d) (check : closed d)
    (all : Compatible d tr) (played : tr.follow (events cs) = some rest)
    (legal : Responds limit cs) : Extends d cs := by
  have empty : d.before = [] := List.isEmpty_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1).1
  have recover (pre tail : Calls) (eq : cs = pre ++ tail) (ext : Extends d pre) :
      Extends d cs := by
    induction tail generalizing pre with
    | nil => rwa [eq,List.append_nil]
    | cons a tail ih =>
      let .intro body (.intro path (.intro more split)) := ext
      have expect := all _ path
      rw [empty,List.nil_append,split] at expect
      rw [eq] at played
      let .intro b (.intro post (.intro same matchCall)) := nextRequest played expect
      let .intro signedArgs (.intro free (.intro prior (.intro past answer))) := legal pre a tail eq
      apply ih (pre ++ [a]) (by simp [eq])
      rw [same] at split
      exact advance live pool check signedArgs free past answer matchCall .done path split
        (List.nil_append _).symm
  let .intro body walk := live.1
  exact recover [] cs rfl (.intro body (.intro walk (.intro _ rfl)))


/-- Every finite interaction, ending between calls, can still complete
on some legal continuation. The continuation starts at this exact
registry. A visible request must match its first operation. A timeout
may need more fuel. This does not force the environment to cooperate. -/
def CanResume (entry : String) (d : Spec) (ir : String) :=
  forall cap, d.windows = some cap -> forall limit, cap <= limit ->
    forall (argv : View), argv.words.length + 1 < 2^31 ->
    forall fuel tr, IR.run ir entry [.w32 (Int32.ofNat argv.words.length).toBitVec] fuel = some tr ->
    forall calls rest, tr.follow (events calls) = some rest ->
    Direct calls -> forall attempts state,
    Attempts.run limit {} none attempts = some (calls.filter memory,state) ->
    exists more w cmds last, Fits rest (events more) w /\
      Linked.run limit state cmds = some (more.filter memory,last) /\
      forall delays, Finished ir entry argv limit (calls ++ more) w
        (attempts ++ Attempts.expand delays 0 cmds) last

theorem continueWith {entry : String} (live : Live d) (pool : PoolSafety d)
    (copy : CompleteCopy d) (eligible : eligible d)
    (compatible : forall (argv : View), argv.words.length + 1 < 2^31 ->
      forall fuel tr, IR.run ir entry [.w32 (Int32.ofNat argv.words.length).toBitVec] fuel = some tr ->
        Compatible d tr)
    (finish : forall (argv : View), argv.words.length + 1 < 2^31 ->
      forall body, Path d d.start body d.stop ->
        exists k, (IR.run ir entry [.w32 (Int32.ofNat argv.words.length).toBitVec] k).bind
          (fun t => t.follow (events (d.before ++ body ++ d.after))) =
          some (.done (.w32 (d.status.code body).toBitVec))) :
    CanResume entry d ir := by
  intro cap windows limit room argv fits fuel tr file calls rest played bytes attempts state ran
  have all := compatible argv fits fuel tr file
  let .intro dev (.intro legal (.intro _ rep)) := projection ran
  have parts := Bool.and_eq_true_iff.mp eligible
  let .intro link present := Option.isSome_iff_exists.mp parts.2
  let .intro body (.intro path (.intro more split)) :=
    recoverPrefix live pool parts.1 all played (responds bytes legal)
  have empty : d.before = [] := List.isEmpty_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts.1).1).1).1
  have past := supplied ((Symbolic.Resource.transfer_iff ..).mp legal)
  let .intro chosen (.intro same (.intro walk valid)) :=
    pool.supplied cap windows body path limit room (supply dev.history)
  let .intro t (.intro _ whole) := valid.1
  let .intro extra eq := aligned
    (.append (.append (.fixed d.before) same) (.fixed d.after))
    (post := more) (by rw [empty,List.nil_append,split]) past whole
  rw [<- eq,List.filter_append] at whole
  have suffix := cancel past whole
  let .intro cmds (.intro last (.intro resumeRun _)) := resume ran rep (Pool.plain suffix)
  have expected := all _ walk
  rw [<- eq] at expected
  refine .intro extra (.intro _ (.intro cmds (.intro last
    (.intro (residual calls played expected) (.intro resumeRun ?_)))))
  intro delay
  have accepted := direct (copy link present _ walk).1 valid.2.2.2.2.1
  rw [<- eq] at accepted
  refine .intro ?_ (.intro accepted ?_)
  . have result := finish argv fits chosen walk
    rw [<- eq] at result
    exact result
  . rw [List.filter_append]
    exact extendAttempts ran ((Attempts.insertion delay 0 cmds).trans resumeRun)

def Continuable (p : Program) (d : Spec) (ir : String) := CanResume p.entry d ir

theorem continuation {q : Named.Module} (cert : IR.Certified q ir) (name : q.entry = p.entry)
    (agree : forall args fuel, Named.execute q args fuel = execute (lower p) args fuel)
    (sim : forall n, Named.Flat.Corresponds q [.w32 n])
    (ok : Holds p d) (eligible : eligible d) : Continuable p d ir := by
  apply continueWith ok.live ok.poolSafety ok.completeCopy eligible
  . exact fun _ fits _ _ file => fileFits cert name agree sim ok fits file
  . intro argv fits body walk
    let .intro bound enough := (ok.run argv _ fits walk).2
    have run := (enough bound (Nat.le_refl _)).2.1
    have below := (sim (Int32.ofNat argv.words.length).toBitVec).forward bound _ (Nat.le_refl _)
    rw [agree] at below
    refine .intro (Named.Flat.cost bound) ?_
    rw [<- name,cert.same,Option.bind_some]
    exact below.complete run

end Gnosis.Verifier.Stream.ProtocolLoop.Inclusion
