import Libraries.Api.Shares
import Verifier.ServiceContext
import Verifier.Physical

/-! Borrowed observations retain the same device and allocation
identities. Writes and retirement in the lifted service path still
require the entire owned key, including every outstanding share. -/
namespace Gnosis.Verifier.Stream.Schedule
open Gnosis.Language Gnosis.Libraries Gnosis.Runtime.Window
open Api.Shares WindowAdapter

abbrev Shared (I : Type) := Resource Key Fact I

def SharedStep (I : Type) := Api.Framed (pcm Key Fact I) (fun s => whole I (own s)) Step

theorem shareStep {I : Type} (index : I) {x y : Context} {c : StreamCall} (step : Linear x c y) :
    SharedStep I (whole I x) c (whole I y) := by
  let .intro s (.intro t (.intro f (.intro move (.intro pre post)))) := step
  exact .intro s (.intro t (.intro (whole I f) (.intro move
    (.intro ((whole_iff index).mpr pre) ((whole_iff index).mpr post)))))

theorem sharePath {I : Type} (index : I) {x y : Context} {cs : Calls} (path : Api.Path Linear x cs y) :
    Api.Path (SharedStep I) (whole I x) cs (whole I y) := by
  induction path with
  | nil => exact .nil _
  | cons move _ ih => exact .cons (shareStep index move) ih

theorem Legal.shared {n : Nat} {cs : Calls} (ok : Legal n cs) {I : Type} (index : I) :
    exists last, Api.Path (SharedStep I) (whole I (own (initial n))) cs (whole I (own last)) /\
      last.trace = cs.reverse /\ (forall i, own last (.buffer i) = none) /\
      forall fd, own last (.input fd) = none := by
  let .intro t (.intro _ (.intro path rest)) := ok.linear
  exact .intro t (.intro (sharePath index path) rest)

variable {I : Type} {x y z : Shared I} {i off : Nat} {v w : UInt8}

/-- Permission to observe a byte. The history update belongs to the
ordered step. Neither observer receives a second history resource. -/
def Observes (x : Shared I) (i off : Nat) (v : UInt8) :=
  exists b, Read x (.buffer i) (.buffer b) /\ byte b (.mk off 0 ceiling) = some v

theorem agreeByte (split : Join x y z) (p : Observes x i off v) (q : Observes y i off w) :
    v = w := by
  let .intro b (.intro l left) := p
  let .intro d (.intro r right) := q
  have same := Fact.buffer.inj (agree split l r)
  subst d
  exact Option.some.inj (left.symm.trans right)

/-- This observation uses the same byte that the linked operation
returns. Any nonempty share suffices, even under address aliasing. -/
theorem observeLoad {s : State} {t : Linked.State} {c : StreamCall}
    (split : Join x y (whole I (own s))) {b : Block}
    (held : Read x (.buffer i) (.buffer b))
    (move : Linked.step ceiling s.buffers (.load i off) = some (c,t)) :
    exists val, c = Statement.IO.byte i off val /\ Observes x i off val /\ t = s.buffers := by
  let .intro j piece := held
  have live : own s (.buffer i) = some (.buffer b) := included split piece
  simp only [own,Option.map_eq_some_iff] at live
  let .intro d (.intro hit eq) := live
  cases eq
  simp [Linked.step,Option.bind_eq_some_iff,hit] at move
  let .intro _ (.intro val (.intro got (.intro call unchanged))) := move
  exact .intro val (.intro call.symm (.intro (.intro b (.intro held got)) unchanged.symm))

def takeBuffer (i : Nat) : Prod Key Bool -> Bool
  | (.buffer j, side) => i == j && side
  | _ => false

/-- A concrete split grants both readers the same live buffer. -/
theorem borrow {s : State} {b : Block} (live : own s (.buffer i) = some (.buffer b)) :
    exists x y : Shared Bool, Join x y (whole Bool (own s)) /\
      Read x (.buffer i) (.buffer b) /\ Read y (.buffer i) (.buffer b) := by
  refine .intro _ (.intro _ (.intro (partition (whole Bool (own s)) (takeBuffer i))
    (.intro (.intro true ?_) (.intro false ?_))))
  all_goals simp [portion,takeBuffer,whole,live]

/-- Any framed service step that owns the buffer internally excludes
an external borrower. The same holds for a newly produced allocation. -/
theorem noBorrow {s : State} {b : Block} (live : own s (.buffer i) = some (.buffer b))
    (join : Join (whole I (own s)) y z) (f : Fact) : Not (Read y (.buffer i) f) :=
  exclusive (k := Key.buffer i) (v := Fact.buffer b) (w := f) join (fun _ => live)

theorem borrowedLoad {s : State} {t : Linked.State} {c : StreamCall}
    (move : Linked.step ceiling s.buffers (.load i off) = some (c,t)) :
    exists x y : Shared Bool, Join x y (whole Bool (own s)) /\
      exists val, c = Statement.IO.byte i off val /\ Observes x i off val /\
        Observes y i off val /\ t = s.buffers := by
  have live : exists b, own s (.buffer i) = some (.buffer b) := by
    simp [Linked.step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro b (.intro hit _)) := move
    exact .intro b (by simp [own,hit])
  let .intro b hit := live
  let .intro x (.intro y (.intro split (.intro left right))) := borrow hit
  let .intro v (.intro call (.intro vx same)) := observeLoad split left move
  have rev : Join y x (whole Bool (own s)) := (pcm Key Fact Bool).comm split
  let .intro w (.intro _ (.intro wy _)) := observeLoad rev right move
  have eq := agreeByte split vx wy
  subst w
  exact .intro x (.intro y (.intro split (.intro v (.intro call (.intro vx (.intro wy same))))))

end Gnosis.Verifier.Stream.Schedule
