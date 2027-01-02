import Verifier.LoopDevice
import Verifier.FilePrefix

/-! The converse guarantee for closed buffer protocols. Start with a
file interaction and the service model. No source program, compilation
certificate, protocol path or successful exit is assumed. -/
namespace Gnosis.Verifier.FileProof.Loops
open Gnosis.Compiler.Machine Gnosis.Prover.Reasoning Gnosis.Libraries
open Gnosis.Verifier.Stream Gnosis.Verifier.Stream.ProtocolLoop
open ProtocolLoop.Inclusion WindowAdapter
open Symbolic.Resource (memory)

variable {ir spec cert : String} {d : Spec}

theorem Fact.compatible (ok : Fact ir d) {argc fuel : Nat} {tr : Trace Word}
    (file : IR.run ir entry [.w32 (Int32.ofNat argc).toBitVec] fuel = some tr) :
    Compatible d tr := by
  intro body path
  let .intro _ (.intro run fits) := (ok.file argc body path).safety fuel
  cases Option.some.inj (run.symm.trans file)
  exact fits

/-- Recover a protocol path from the file's actual requests, even
when later answers depend on earlier requests or observed bytes. -/
theorem Fact.recover (ok : Fact ir d) (closed : Inclusion.closed d)
    {argc limit : Nat} {cs : Calls} {w : Word}
    (actual : File.Completed ir entry argc (events cs) w) (legal : Responds limit cs) :
    exists body, Path d d.start body d.stop /\ cs = d.before ++ body ++ d.after /\
      w = .w32 (d.status.code body).toBitVec := by
  let .intro fuel ran := actual
  let .intro tr (.intro file played) := Option.bind_eq_some_iff.mp ran
  have all := ok.compatible file
  let .intro body (.intro path (.intro more split)) :=
    recoverPrefix ok.live ok.pool closed all played legal
  have empty : d.before = [] := List.isEmpty_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).1).1
  have eq : d.before ++ body ++ d.after = cs ++ more := by rw [empty,List.nil_append,split]
  have fits := all body path
  rw [eq] at fits
  have endAt := residual cs played fits
  cases more with
  | cons => cases endAt
  | nil =>
    cases endAt
    exact .intro body (.intro path (.intro (by rw [eq,List.append_nil]) rfl))

def Included (ir : String) (d : Spec) :=
  forall cap, d.windows = some cap -> forall limit, cap <= limit ->
    forall argv cs w attempts state, Finished ir entry argv limit cs w attempts state ->
      exists body, Path d d.start body d.stop /\ cs = d.before ++ body ++ d.after /\
        w = .w32 (d.status.code body).toBitVec /\ Recorded d limit cs body w state

theorem Fact.included (ok : Fact ir d) (closed : Inclusion.closed d) : Included ir d := by
  intro cap windows limit room argv cs w attempts state finished
  let .intro dev (.intro run (.intro hist rep)) := projection finished.2.2
  let .intro body (.intro path (.intro eq status)) :=
    ok.recover closed (argc := argv.words.length) finished.1 (responds finished.2.1 run)
  subst cs
  exact .intro body (.intro path (.intro rfl (.intro status
    (recorded ok.pool ok.completeCopy windows room path status run hist rep))))

theorem Fact.continuable (ok : Fact ir d) (checked : eligible d) : CanResume entry d ir := by
  apply continueWith ok.live ok.pool ok.completeCopy checked
  . exact fun _ _ _ _ file => ok.compatible file
  . intro argv _ body path
    let .intro k run := (ok.file argv.words.length body path).progress
    exact .intro k (run k (Nat.le_refl _))

/-- A real interaction exists even under arbitrary finite interruption
counts. Start the continuation theorem at the empty service registry. -/
def InhabitedRuns (ir : String) (d : Spec) :=
  exists cap, d.windows = some cap /\ forall limit, cap <= limit ->
    forall argv : Arguments.View, argv.words.length + 1 < 2^31 ->
      exists calls w commands state, forall delays,
        Finished ir entry argv limit calls w (Attempts.expand delays 0 commands) state

theorem Fact.inhabited (ok : Fact ir d) (checked : eligible d) : InhabitedRuns ir d := by
  have resume := ok.continuable checked
  simp only [eligible,closed,Bool.and_eq_true,Option.isSome_iff_exists] at checked
  let .intro cap windows := checked.1.1.2
  refine .intro cap (.intro windows ?_)
  intro limit room argv fits
  let .intro body path := ok.live.1
  let .intro tr (.intro file _) := (ok.file argv.words.length body path).safety 0
  let .intro cs (.intro w (.intro cmds (.intro state (.intro _ (.intro _ finish))))) :=
    resume cap windows limit room argv fits 0 tr file [] tr (by simp [events,Trace.follow])
      (fun _ h => nomatch h) [] {} rfl
  exact .intro cs (.intro w (.intro cmds (.intro state finish)))

def Services (ir : String) (d : Spec) :=
  Included ir d /\ CanResume entry d ir /\ InhabitedRuns ir d

theorem Fact.services (ok : Fact ir d) (checked : eligible d) : Services ir d :=
  .intro (ok.included (Bool.and_eq_true_iff.mp checked).1)
    (.intro (ok.continuable checked) (ok.inhabited checked))

theorem Checked.services (c : Checked spec ir cert)
    (all : c.theory.atoms.all (fun e => eligible e.2)) :
    Ground.Supported (c.theory.meaning (fun d => Fact ir d /\ Services ir d)) c.theory.claims /\
    exists e, List.Mem e c.theory.atoms /\ Fact ir e.2 /\ Services ir e.2 :=
  c.evidence.soundAt (fun _ hit _ h => .intro h (h.services (List.all_eq_true.mp all _ hit)))

variable {other alt : String}

/-- The registry operations, interruptions, return value and final
state are fixed before either file is run. No common fuel is required. -/
def Equivalent (ir other : String) (d : Spec) :=
  forall cap, d.windows = some cap -> forall limit, cap <= limit ->
    forall argv cs w attempts state,
      Finished ir entry argv limit cs w attempts state <->
      Finished other entry argv limit cs w attempts state

theorem Fact.transfer (left : Fact ir d) (right : Fact other d) (closed : Inclusion.closed d)
    {cap limit : Nat} (windows : d.windows = some cap) (room : cap <= limit)
    {argv cs w attempts state} (run : Finished ir entry argv limit cs w attempts state) :
    Finished other entry argv limit cs w attempts state := by
  let .intro body (.intro path (.intro eq (.intro status _))) :=
    left.included closed cap windows limit room argv cs w attempts state run
  let .intro k done := (right.file argv.words.length body path).progress
  exact .intro (.intro k (by rw [eq,status]; exact done k (Nat.le_refl _))) run.2

def SameService (ir other : String) (d : Spec) :=
  Shared ir other d /\ Services ir d /\ Services other d /\ Equivalent ir other d

theorem Checked.sameService (l : Checked spec ir cert) (r : Checked spec other alt)
    (eq : l.packet.claims.premises = r.packet.claims.premises)
    (all : l.theory.atoms.all (fun e => eligible e.2)) :
    Ground.Supported (l.theory.meaning (SameService ir other)) l.theory.claims /\
    exists e, List.Mem e l.theory.atoms /\ SameService ir other e.2 := by
  apply (l.paired r eq).soundAt
  intro e hit _ h
  have ok := List.all_eq_true.mp all e hit
  have closed := (Bool.and_eq_true_iff.mp ok).1
  refine .intro (shared h.1 h.2) (.intro (h.1.services ok) (.intro (h.2.services ok) ?_))
  intro cap windows limit room argv cs w attempts state
  exact .intro (h.1.transfer h.2 closed windows room) (h.2.transfer h.1 closed windows room)

end Gnosis.Verifier.FileProof.Loops
