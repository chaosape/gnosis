import Verifier.RegistryBytes

/-! Reachability alone would allow orphaned headers. Track the domain
of the entire registry image and the physical representation of its
head, including across retirement and reuse of a base address. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes
open Gnosis.Runtime.Registry Gnosis.Language
open Gnosis.Runtime.Window (Block)

variable {a : Layout} {s t : State} {h out : Image} {x : Command} {c : StreamCall}
  {limit i n : Nat} {xs : List Command} {cs : Calls}

structure Owned (a : Layout) (s : State) (h : Image) : Prop where
  live : forall p, Not (h (some p) = none) -> exists i b, Live s i b /\ p = a i
  root : exists p, p < 2^64 /\ h none = some (pack none (0,p))

theorem Owned.start : Owned a {} (initial a []) := by
  constructor
  . intro p hit
    simp [initial,encode] at hit
  . exact .intro 0 (.intro (by decide) rfl)

private theorem presentHeader {loc : Location} {k : Nat} {nodes : Chain} {b : Block}
    (image : Models a (inspect h) loc k nodes) (hit : lookup i nodes = some b) :
    Not (h (some (a i)) = none) := by
  induction nodes generalizing loc k with
  | nil => cases hit
  | cons pair nodes ih =>
    let .mk j d := pair
    rw [lookup] at hit
    split at hit
    . rename_i same
      subst j
      have data := image.2.2.first
      intro absent
      simp [inspect,absent] at data
    . exact ih image.2.2 hit

theorem Owned.domain (owns : Owned a s h) (image : Models a (inspect h) none 0 s.nodes)
    (p : Nat) : Not (h (some p) = none) <-> exists i b, Live s i b /\ p = a i := by
  refine .intro (owns.live p) ?_
  rintro h
  let .intro j (.intro b (.intro hit eq)) := h
  rw [eq]
  exact presentHeader image hit

theorem Owned.vacant (owns : Owned a s h) (room : Room a s n) :
    h (some (a (s.issued+1))) = none := by
  by_cases occupied : h (some (a (s.issued+1))) = none
  . exact occupied
  exfalso
  let .intro j (.intro b (.intro hit eq)) := owns.live _ occupied
  apply room.2 j b hit (a j)
  . unfold region headerSize; omega
  . unfold region headerSize; omega

theorem Owned.empty (owns : Owned a s h) (image : Models a (inspect h) none 0 s.nodes)
    (done : s.nodes = []) : h = initial a [] := by
  funext j
  cases j with
  | none =>
    let .intro p (.intro fits eq) := owns.root
    have read := roundTrip (loc := none) (k := 0) (by decide) fits (fun _ => rfl)
    rw [done] at image
    change inspect h none = some (0,0) at image
    simp [inspect,eq,read] at image
    subst p
    exact eq
  | some p =>
    have absent : h (some p) = none := by
      by_cases occupied : h (some p) = none
      . exact occupied
      let .intro i (.intro b (.intro hit _)) := owns.live p occupied
      rw [Live,done] at hit
      cases hit
    exact absent

private theorem grow (owns : Owned a s h) (room : Room a s n)
    (installed : install h (a (s.issued+1)) (s.issued+1) = some out) :
    Owned a (push s n) out := by
  simp only [install,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at installed
  let .intro pair (.intro _ eq) := installed
  cases pair
  subst out
  constructor
  . intro p hit
    by_cases same : p = a (s.issued+1)
    . exact .intro (s.issued+1) (.intro (freshBlock n)
        (.intro (by simp [Live,push,add,lookup,freshBlock]) same))
    simp [same] at hit
    let .intro j (.intro b (.intro live atBase)) := owns.live p hit
    have diff : Not (j = s.issued+1) := fun e => same (atBase.trans (congrArg a e))
    exact .intro j (.intro b (.intro (by simpa [Live,push,add,lookup,diff] using live) atBase))
  . have fit := room.1.bounded
    unfold sizeMax at fit
    exact .intro (a (s.issued+1)) (.intro (by omega) (by simp))

private theorem retire (owns : Owned a s h) (ok : Placed a s)
    (move : step limit s (.free i) = some (c,t)) {u : Update}
    (done : release h i s.nodes.length = some (u,out))
    (result : Released a s t i h u out) : Owned a t out := by
  simp only [release,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at done
  let .intro upd (.intro found (.intro eq image)) := done
  subst upd
  subst out
  constructor
  . intro p hit
    have ne : Not (p = u.victim) := by
      intro same
      rw [same,result.dead] at hit
      contradiction
    have prior : Not (h (some p) = none) := by
      intro gone
      simp [commit,ne,gone] at hit
    let .intro j (.intro b (.intro live atBase)) := owns.live p prior
    have diff : Not (i = j) := by
      intro same
      exact ne (by rw [result.victim,same,atBase])
    simp [step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro (.intro d old) (.intro _ post)) := move
    subst t
    exact .intro j (.intro b (.intro (by
      change lookup j (edit i none s.nodes) = some b
      rw [change ok.tokens.1 old,ite_eq_right diff]
      exact live) atBase))
  . let .intro p (.intro fits eq) := owns.root
    by_cases headLink : none = u.link
    . have bound := loadBound (C.search found).2.2.2
      refine .intro u.successor (.intro bound ?_)
      simp [commit,headLink.symm,eq,storeNext,pack,Memory.little_length]
    . exact .intro p (.intro fits (by simp [commit,headLink,eq]))

theorem Owned.advance (owns : Owned a s h) (ok : Placed a s)
    (move : step limit s x = some (c,t)) (room : Permitted a s x)
    (done : Change a s h x t out) : Owned a t out := by
  cases x with
  | alloc n =>
    simp [step] at move
    rw [<- move.2.2]
    exact grow owns room done
  | free i =>
    let .intro u (.intro found (.intro result _)) := done
    exact retire owns ok move found result
  | refuse _ =>
    simp [step] at move
    rw [<- move.2]
    change out = h at done
    rw [done]
    exact owns
  | load _ _ | write _ _ _ _ _ =>
    change out = h at done
    subst out
    simp [step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ eq))))) := move
    subst t
    exact .mk owns.live owns.root
  | read fd i n bs r =>
    change out = h at done
    subst out
    simp [step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro b (.intro hit (.intro d (.intro _ (.intro _ eq))))) := move
    subst t
    refine .mk ?_ owns.root
    intro p used
    let .intro j (.intro e (.intro live base)) := owns.live p used
    refine .intro j ?_
    change exists b, lookup j (edit i (some d) s.nodes) = some b /\ p = a j
    rw [change ok.tokens.1 hit]
    split
    . exact .intro d (.intro rfl base)
    . exact .intro e (.intro live base)

theorem Run.owned (path : Run a limit s h xs cs t out) (owns : Owned a s h) : Owned a t out := by
  induction path with
  | done => exact owns
  | next ok _ move room done _ ih => exact ih (owns.advance ok move room done)

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes

namespace Gnosis.Verifier.Stream.Schedule
open WindowAdapter Linked.Physical Symbolic.Resource

/-- The same service trace and SL witness as checkedRegistry, but the
entire final header image equals the initial one. -/
theorem checkedLifetime {argc : Nat} {cs : Calls} {ok : PLift (Legal argc cs)}
    (pass : check argc cs = .ok ok) :
    exists xs t, Links.Bytes.Run spaced ceiling {} (Links.Bytes.initial spaced [])
      xs (cs.filter memory) t (Links.Bytes.initial spaced []) /\ t.nodes = [] /\
      exists dev, Transfer ceiling (cs.filter memory) dev /\
        t.history = dev.history /\ Represents (Linked.abstractState t) dev := by
  let .intro xs (.intro t (.intro out (.intro path (.intro empty (.intro head rest))))) :=
    checkedRegistry pass
  have image : Links.Models spaced (Links.Bytes.inspect out) none 0 t.nodes := by
    rw [empty]
    exact head
  have same := (path.owned .start).empty image empty
  rw [same] at path
  exact .intro xs (.intro t (.intro path (.intro empty rest)))

end Gnosis.Verifier.Stream.Schedule

namespace Gnosis.Verifier.Stream.Schedule
open Gnosis.Libraries WindowAdapter Linked.Physical Symbolic.Resource

/-- The device in the quoted SL path is the device represented by this
registry run. The image includes every header, even unreachable ones. -/
def Restored (cs : Calls) :=
  exists dev, ServiceTrace.Buffer ceiling cs dev /\
    (forall i, Memory.lookup dev.heap i = none) /\
    exists xs t, Links.Bytes.Run spaced ceiling {} (Links.Bytes.initial spaced [])
      xs (cs.filter memory) t (Links.Bytes.initial spaced []) /\ t.nodes = [] /\
      t.history = dev.history /\ Represents (Linked.abstractState t) dev

theorem restored {argc : Nat} {cs : Calls} {ok : PLift (Legal argc cs)}
    (pass : check argc cs = .ok ok) : Restored cs := by
  let .intro xs (.intro t (.intro path (.intro empty
    (.intro dev (.intro transfer (.intro same rep)))))) := checkedLifetime pass
  refine .intro dev (.intro ((ServiceTrace.buffer ..).mpr ?_) (.intro ?_
    (.intro xs (.intro t (.intro path (.intro empty (.intro same rep)))))))
  . rw [Transfer,List.filter_filter] at transfer
    simpa [Transfer] using transfer
  . intro i
    have slot := rep.slot i
    simpa [Linked.abstractState,empty,Runtime.Registry.lookup,Slot] using slot

def checkRestored (argc : Nat) (cs : Calls) :
    Except String (PLift (Legal argc cs /\ Restored cs)) :=
  match pass : check argc cs with
  | .error e => .error e
  | .ok ok => .ok (.up (.intro ok.down (restored pass)))

end Gnosis.Verifier.Stream.Schedule
