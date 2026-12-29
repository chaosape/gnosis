import Verifier.JointEntry
import Verifier.ResourceWitness

/-! A single R statement for an indexed copy. Both path witnesses
are existentially quantified inside R. Session evidence, instruction
leaves and authorized resource steps remain separate local inputs. -/
namespace Gnosis.Verifier.Stream.Copy.Joint
open Gnosis.Language Gnosis.Libraries
open Logic.Reasoning.Higher
open Execution.Evidence (Table)

def bytes := Services.vector ApiCode.byte

private theorem bytes_inj {a b : Data} (h : bytes a = bytes b) : a = b := by
  have same (xs : Data) : bytes xs = ApiCode.list ApiCode.byte xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (Object.Data.fork (ApiCode.byte x)) ih
  rw [same, same] at h
  exact ApiCode.list_injective ApiCode.byte_injective h

def flag : Bool -> Formula []
  | true => .imp .bot .bot
  | false => .bot

def balance (r : Result) : Formula [] :=
  ApiEmbedding.sequent Services.program Services.appendSlot
    (Services.triple (bytes r.accepted) (bytes r.pending) (bytes r.received))

def accounting (r : Result) : Formula [] :=
  .conj (balance r)
    (.conj (.imp (flag (!r.stopped)) (dataEq (bytes r.pending) (bytes [])))
      (.conj (.imp (flag r.stopped) (flag r.failed))
        (.imp (flag (!r.failed)) (dataEq (bytes r.accepted) (bytes r.received)))))

structure Accounted (r : Result) : Prop where
  balance : r.accepted ++ r.pending = r.received
  drained : r.stopped = false -> r.pending = []
  failedOnStop : r.stopped = true -> r.failed = true
  success : r.failed = false -> r.accepted = r.received

private theorem conditional {b : Bool} {A : Formula []} (h : b = true -> Derives .free [] A) :
    Derives .free [] (.imp (flag b) A) := by
  apply Derives.introImp
  cases b
  . exact .absurd _ (.hyp _ (.head _))
  . exact Inclusion.transport (h rfl) (fun m => nomatch m)

private theorem sameBytes {a b : Data} (h : a = b) :
    Derives .free [] (dataEq (bytes a) (bytes b)) := by
  subst b
  exact .same _ _

variable {r : Result}

theorem Accounted.prove (h : Accounted r) : Derives .free [] (accounting r) := by
  refine .pair _ _ ?_ (.pair _ _ (conditional ?_) (.pair _ _ (conditional ?_) (conditional ?_)))
  . apply (ApiEmbedding.sequent_iff ..).mpr
    apply Api.forward
    apply (Services.append_iff ApiCode.byte r.accepted r.pending _).mpr
    rw [h.balance]
    rfl
  . intro running
    exact sameBytes (h.drained (by simpa using running))
  . intro stopped
    rw [h.failedOnStop stopped]
    exact .introImp _ _ (.hyp _ (.head _))
  . intro success
    exact sameBytes (h.success (by simpa using success))

private theorem flag_iff {M : Model []} {w : World M} {b} :
    Forces M w Subst.empty (flag b) <-> b = true := by
  cases b with
  | false => exact .intro (fun h => False.elim h) (by intro eq; contradiction)
  | true => exact .intro (fun _ => rfl) (fun _ _ _ h => h)

theorem reflectAccount {M : Model []} {w : World M}
    (h : Forces M w Subst.empty (accounting r)) : Accounted r := by
  let .intro bal (.intro drain (.intro fail success)) := h
  have le := M.frame.refl w
  constructor
  . have eq := (Services.append_iff ApiCode.byte r.accepted r.pending _).mp
      (ApiEmbedding.reflectGround bal)
    exact bytes_inj eq.symm
  . intro running
    exact bytes_inj (dataEq_sound (drain w le (flag_iff.mpr (by simp [running]))))
  . intro stopped
    exact flag_iff.mp (fail w le (flag_iff.mpr stopped))
  . intro ok
    exact bytes_inj (dataEq_sound (success w le (flag_iff.mpr (by simp [ok]))))

theorem accounting_iff : Derives .free [] (accounting r) <-> Accounted r :=
  .intro (fun h => reflectAccount (h.soundness trivialModel () Subst.empty
    (by intro _ m; cases m))) Accounted.prove

/-- One subject for both existential paths, the descriptor query and
the observation claims. The tables do not supply any of the joins. -/
def copyGoal (p : Program) (body : Stmt) (steps accesses : Table)
    (cap n : Nat) (cs : Calls) (r : Result) (call : Request) : Formula [] :=
  .conj (statement p body steps cap n cs r call)
    (.conj (Resource.goal accesses cs r.received r.accepted) (accounting r))

def Combined (q : Check) (p : Program) (cap n : Nat) (cs : Calls) (r : Result) (call : Request) :=
  exists body steps accesses, lookup p body /\ Local p body steps /\
    Resource.Local cap q accesses /\
    Protocol.Supported (copyGoal p body steps accesses cap n cs r call)

variable {q : Check} {p : Program} {cap n : Nat} {cs : Calls} {call : Request}

theorem combined_iff :
    Combined q p cap n cs r call <->
      Checked p cap n cs r call /\ Safe cap .empty cs /\
        MemorySteps cap cs r.received r.accepted q /\ Accounted r := by
  constructor
  . intro h
    let .intro body (.intro steps (.intro accesses (.intro entry (.intro ok (.intro localOk
      (.intro H (.intro valid proof))))))) := h
    have rest : Protocol.Supported
        (.conj (Resource.goal accesses cs r.received r.accepted) (accounting r)) :=
      .intro H (.intro valid (.second _ _ proof))
    let .intro M (.intro w (.intro path account)) := rest.realize
    have mem := Resource.reflect localOk path
    refine .intro ?_ (.intro mem.1 (.intro mem.2 (reflectAccount account)))
    exact .intro body (.intro steps (.intro entry (.intro ok
      (.intro H (.intro valid (.first _ _ proof))))))
  . intro h
    let .intro checked (.intro safe (.intro mem account)) := h
    let .intro body (.intro steps (.intro entry (.intro ok (.intro H (.intro valid proof))))) := checked
    let .intro accesses (.intro localOk path) := Resource.introduce safe mem
    refine .intro body (.intro steps (.intro accesses (.intro entry (.intro ok (.intro localOk
      (.intro H (.intro valid ?_)))))))
    exact .pair _ _ proof (.pair _ _
      (Inclusion.transport path (fun m => nomatch m))
      (Inclusion.transport account.prove (fun m => nomatch m)))

theorem Combined.entry (h : Combined q p cap n cs r call) : Checked p cap n cs r call :=
  (combined_iff.mp h).1

end Gnosis.Verifier.Stream.Copy.Joint
