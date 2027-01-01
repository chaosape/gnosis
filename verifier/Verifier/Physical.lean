import Verifier.ServiceSchedule
import Verifier.ChainRegistry

/-! A physical layout of the live POSIX nodes. A token can have a
different address from its integer value. Storage can be reused after
release. Only simultaneously live allocations must be disjoint. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical
open Gnosis.Runtime.Registry
open Gnosis.Runtime.Window (Block)
open Gnosis.Language

abbrev Layout := Nat -> Nat

def region (base : Nat) (b : Block) (ptr : Nat) :=
  base <= ptr /\ ptr < base + headerSize + b.data.length

def payload (a : Layout) (i k : Nat) := a i + headerSize + k

structure Fits (base : Nat) (b : Block) : Prop where
  nonnull : 0 < base
  aligned : base % 8 = 0
  bounded : base + headerSize + b.data.length <= sizeMax
  initialized : b.valid <= b.data.length

def Live (s : State) (i : Nat) (b : Block) := lookup i s.nodes = some b

structure Placed (a : Layout) (s : State) : Prop where
  tokens : Good s
  fits : forall i b, Live s i b -> Fits (a i) b
  apart : forall i b j d, Live s i b -> Live s j d -> Not (i = j) ->
    forall ptr, region (a i) b ptr -> Not (region (a j) d ptr)

def Readable (a : Layout) (s : State) (ptr : Nat) (x : UInt8) :=
  exists i b k, Live s i b /\ k < b.valid /\ b.data[k]? = some x /\ ptr = payload a i k

variable {a : Layout} {s t : State} {i j k limit : Nat} {b d : Block}
  {x : UInt8} {c : StreamCall}

theorem address (h : Placed a s) (live : Live s i b) (index : k < b.valid) :
    region (a i) b (payload a i k) /\ payload a i k < 2^64 := by
  let f := h.fits i b live
  have := f.initialized
  have := f.bounded
  unfold payload region sizeMax at *
  omega

theorem unique (h : Placed a s) {ptr : Nat} {y : UInt8}
    (p : Readable a s ptr x) (q : Readable a s ptr y) : x = y := by
  let .intro u (.intro v (.intro m (.intro hit (.intro range (.intro get eq))))) := p
  let .intro w (.intro z (.intro n (.intro hit' (.intro range' (.intro get' eq'))))) := q
  by_cases same : u = w
  . subst w
    have blocks := Option.some.inj (hit.symm.trans hit')
    subst z
    unfold payload at eq eq'
    have offsets : m = n := by omega
    subst n
    exact Option.some.inj (get.symm.trans get')
  exact False.elim (h.apart u v w z hit hit' same ptr
    (by rw [eq]; exact (address h hit range).1)
    (by rw [eq']; exact (address h hit' range').1))

/-- Decompose the actual list edit into one bypass. If the prefix is
empty the head changes. Otherwise its last node points to the suffix. -/
theorem bypass {nodes : Chain} (hit : lookup i nodes = some b) :
    exists before after : Chain, nodes = before ++ (i,b) :: after /\
      edit i none nodes = before ++ after /\ Not (List.Mem i (before.map Prod.fst)) := by
  induction nodes with
  | nil => cases hit
  | cons x xs ih =>
    let .mk j d := x
    by_cases eq : i = j
    . subst j
      simp [lookup] at hit
      subst d
      exact .intro [] (.intro xs (by simp [edit]; intro m; cases m))
    . rw [lookup,ite_eq_right eq] at hit
      let .intro l (.intro r (.intro pre (.intro post no))) := ih hit
      refine .intro ((j,d) :: l) (.intro r (.intro ?_ (.intro ?_ ?_)))
      . rw [List.cons_append, <- pre]
      . rw [edit,ite_eq_right eq,post,List.cons_append]
      . intro bad
        cases bad with
        | head => exact eq rfl
        | tail _ t => exact no t

theorem release (h : Placed a s) (hit : Live s i b) :
    Placed a (replace s i none) /\
    (forall ptr x, Readable a (replace s i none) ptr x <->
      Readable a s ptr x /\ Not (region (a i) b ptr)) := by
  have unchanged := change h.tokens.1 hit none
  have old {j : Nat} {d : Block} (live : Live (replace s i none) j d) :
      Not (i = j) /\ Live s j d := by
    change lookup j (edit i none s.nodes) = some d at live
    rw [unchanged] at live
    split at live
    . contradiction
    . exact .intro (by assumption) live
  refine .intro (.mk (editValid h.tokens i none)
    (fun j d ok => h.fits j d (old ok).2)
    (fun j d r e u v => h.apart j d r e (old u).2 (old v).2)) ?_
  intro ptr val
  constructor
  . rintro hread
    let .intro j (.intro d (.intro n (.intro live (.intro idx (.intro get pos))))) := hread
    let .intro diff prior := old live
    refine .intro (.intro j (.intro d (.intro n (.intro prior (.intro idx (.intro get pos)))))) ?_
    exact h.apart j d i b prior hit (Ne.symm diff) ptr (by rw [pos]; exact (address h prior idx).1)
  . rintro hread
    let .intro r outside := hread
    let .intro j (.intro d (.intro n (.intro live (.intro idx rest)))) := r
    have diff : Not (i = j) := by
      intro eq
      subst j
      have same := Option.some.inj (hit.symm.trans live)
      subst d
      rw [rest.2] at outside
      exact outside (address h hit idx).1
    refine .intro j (.intro d (.intro n (.intro ?_ (.intro idx rest))))
    change lookup j (edit i none s.nodes) = some d
    rw [unchanged,ite_eq_right diff]
    exact live

theorem freed (h : Placed a s) (move : step limit s (.free i) = some (c,t)) :
    exists b, Live s i b /\ Placed a t /\
      (forall ptr x, Readable a t ptr x <-> Readable a s ptr x /\ Not (region (a i) b ptr)) /\
      exists before after : Chain, s.nodes = before ++ (i,b) :: after /\
        t.nodes = before ++ after /\ Not (List.Mem i (before.map Prod.fst)) := by
  simp [step,Option.bind_eq_some_iff] at move
  let .intro _ (.intro (.intro b hit) (.intro _ out)) := move
  subst t
  exact .intro b (.intro hit (.intro (release h hit).1 (.intro (release h hit).2 (bypass hit))))

def freshBlock (n : Nat) : Block := .mk (List.replicate n 0) 0

/-- The exact obligation on the allocator. Old addresses of retired
tokens are allowed. No claim that every request can be satisfied. -/
def Room (a : Layout) (s : State) (n : Nat) :=
  Fits (a (s.issued+1)) (freshBlock n) /\
  forall i b, Live s i b -> forall ptr, region (a i) b ptr ->
    Not (region (a (s.issued+1)) (freshBlock n) ptr)

theorem allocate (h : Placed a s) {n : Nat} (room : Room a s n) :
    Placed a (push s n) := by
  have classify {j : Nat} {v : Block} (ok : Live (push s n) j v) :
      (j = s.issued+1 /\ v = freshBlock n) \/ Live s j v := by
    simp only [Live,push,add,lookup] at ok
    split at ok
    . exact .inl (.intro (by assumption) (Option.some.inj ok).symm)
    . exact .inr ok
  refine .mk (addValid h.tokens n) ?_ ?_
  . intro j v hit
    rcases classify hit with eq | old
    . rw [eq.1,eq.2]; exact room.1
    exact h.fits j v old
  . intro j v k w x y diff ptr r u
    rcases classify x with left | old
    . rw [left.1,left.2] at r
      rcases classify y with right | other
      . exact diff (left.1.trans right.1.symm)
      exact room.2 k w other ptr u r
    rcases classify y with right | other
    . rw [right.1,right.2] at u
      exact room.2 j v old ptr r u
    exact h.apart j v k w old other diff ptr r u

/-- Updating an initialized prefix cannot resize the object. -/
theorem overwrite (h : Placed a s) (hit : Live s i b)
    (len : d.data.length = b.data.length) (valid : d.valid <= d.data.length)
    (log : List Gnosis.Libraries.Memory.Channel.Event) :
    Placed a {replace s i (some d) with history := log} := by
  have old {j : Nat} {v : Block} (live : lookup j (edit i (some d) s.nodes) = some v) :
      exists w, Live s j w /\ v.data.length = w.data.length /\ v.valid <= v.data.length := by
    rw [change h.tokens.1 hit] at live
    split at live
    . rename_i eq
      subst j
      cases live
      exact .intro b (.intro hit (.intro len valid))
    exact .intro v (.intro live (.intro rfl (h.fits j v live).initialized))
  refine .mk (editValid h.tokens i (some d)) ?_ ?_
  . intro j v live
    let .intro w (.intro was (.intro size init)) := old live
    have f := h.fits j w was
    exact .mk f.nonnull f.aligned (by rw [size]; exact f.bounded) init
  . intro j v k w x y diff ptr r u
    let .intro b1 (.intro x1 (.intro len1 _)) := old x
    let .intro b2 (.intro y1 (.intro len2 _)) := old y
    unfold region at r u
    rw [len1] at r
    rw [len2] at u
    exact h.apart j b1 k b2 x1 y1 diff ptr r u

def Permitted (a : Layout) (s : State) : Command -> Prop
  | .alloc n => Room a s n
  | _ => True

theorem preserve (h : Placed a s) {x : Command} (move : step limit s x = some (c,t))
    (grant : Permitted a s x) : Placed a t := by
  cases x with
  | free i => exact (freed h move).choose_spec.2.1
  | alloc n =>
    simp [step] at move
    rw [<- move.2.2]
    exact allocate h grant
  | refuse n => simp [step] at move; rw [<- move.2]; exact h
  | read fd i n bs r =>
    simp [step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro b (.intro hit (.intro d (.intro got (.intro _ eq))))) := move
    subst t
    simp [Runtime.Window.receive,inputCheck] at got
    let .intro guard (.intro bound out) := got
    subst d
    apply overwrite h hit
    . simp only [List.length_append,List.length_drop]
      omega
    . simp
  | load i off =>
    simp [step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ eq))))) := move
    subst t
    exact h
  | write fd i off n r =>
    simp [step,Option.bind_eq_some_iff] at move
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ eq))))) := move
    subst t
    exact .mk h.tokens h.fits h.apart

theorem load (h : Placed a s) {off : Nat}
    (move : step limit s (.load i off) = some (c,t)) :
    exists val, c = Statement.IO.byte i off val /\
      Readable a s (payload a i off) val /\ payload a i off < 2^64 := by
  simp [step,Option.bind_eq_some_iff] at move
  let .intro _ (.intro b (.intro hit (.intro val (.intro got (.intro call _))))) := move
  simp [Runtime.Window.byte,loadCheck] at got
  exact .intro val (.intro call.symm
    (.intro (.intro i (.intro b (.intro off (.intro hit (.intro got.1 (.intro got.2 rfl))))))
      (address h hit got.1).2))

/-- An allocator contract imposed only on successful allocations at the
actual intermediate state. Failure needs no free address space. -/
def Grants (a : Layout) (limit : Nat) (s : State) : List Command -> Prop
  | [] => True
  | x :: xs => forall c t, step limit s x = some (c,t) ->
      Permitted a s x /\ Grants a limit t xs

theorem placedRun {xs : List Command} {cs : Calls}
    (h : Placed a s) (ok : run limit s xs = some (cs,t))
    (grants : Grants a limit s xs) : Placed a t := by
  induction xs generalizing s cs with
  | nil => simp [run] at ok; rw [<- ok.2]; exact h
  | cons x xs ih =>
    cases move : step limit s x with
    | none => simp [run,move] at ok
    | some pair =>
      cases pair with
      | mk event mid =>
        have allow := grants event mid move
        cases rest : run limit mid xs with
        | none => simp [run,move,rest] at ok
        | some more =>
          cases more with
          | mk es final =>
            simp [run,move,rest] at ok
            have eq := ok.2
            subst final
            exact ih (preserve h move allow.1) rest allow.2

theorem refinement {xs : List Command} {cs : Calls}
    (ok : run limit {} xs = some (cs,t)) (grants : Grants a limit {} xs) :
    Placed a t /\ exists dev, Symbolic.Resource.Transfer limit cs dev /\
      t.history = dev.history /\ Represents (abstractState t) dev := by
  have init : Placed a {} := by
    refine .mk initial ?_ ?_
    . intro i b hit; cases hit
    . intro i b j d hit; cases hit
  exact .intro (placedRun init ok grants) (Linked.refinement ok)

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical

namespace Gnosis.Verifier.Stream.Schedule
open WindowAdapter Linked.Physical Symbolic.Resource

theorem Legal.physical {argc : Nat} {cs : Calls} (ok : Legal argc cs) :
    exists xs t, Linked.run ceiling {} xs = some (cs.filter memory,t) /\
      t.nodes = [] /\ forall a : Layout, Grants a ceiling {} xs ->
        Placed a t /\ (forall ptr byte, Not (Readable a t ptr byte)) /\
          exists dev, Symbolic.Resource.Transfer ceiling (cs.filter memory) dev /\
            t.history = dev.history /\ Represents (Linked.abstractState t) dev := by
  let .intro xs (.intro t (.intro trace empty)) := ok.2.2
  refine .intro xs (.intro t (.intro trace (.intro empty ?_)))
  intro a grants
  have facts := Linked.Physical.refinement trace grants
  refine .intro facts.1 (.intro ?_ facts.2)
  intro ptr byte read
  let .intro i (.intro b (.intro k (.intro live _))) := read
  simp [Live,empty,Gnosis.Runtime.Registry.lookup] at live

end Gnosis.Verifier.Stream.Schedule
