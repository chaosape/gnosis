import Verifier.TransferOwnership

/-! Safety of successful calls. The public negative results quantify
over all final states and all valid choices of input data. -/
namespace Gnosis.Verifier.Stream.Statement.IO
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Channel (view)
open Channel.Access (Slice)

variable {s t u w : Device} {e : StreamCall} {limit i j n k off : Nat}
  {fd : Int32} {r : Int64} {v : UInt8} {cs : Calls}

private theorem natInj (a : i < 2^63) (b : j < 2^63)
    (eq : Int64.ofNat i = Int64.ofNat j) : i = j := by
  have val := congrArg Int64.toInt eq
  rw [Int64.toInt_ofNat_of_lt a, Int64.toInt_ofNat_of_lt b] at val
  exact Int.ofNat_inj.mp val

theorem Status.count (status : Status k r) (small : k < 2^63) : r.toInt.toNat = k := by
  rcases status with eq | bad
  . rw [eq, Int64.toInt_ofNat_of_lt small, Int.toNat_natCast]
  . rw [bad.1, bad.2]
    rfl

theorem Step.changes (step : Step limit s e t) : Change limit s.heap t.heap := by
  cases step with
  | buffer life =>
    cases life with
    | alloc _ _ _ run | free _ run =>
      exact Allocator.changed ((Language.Memory.transition_iff .rfl .rfl).mp run)
    | refused => exact .unchanged _
  | receive _ _ _ _ _ _ hit => exact .store hit
  | observe | send => exact .unchanged _

theorem changes (run : Api.Path (Step limit) s cs t) : Changes limit s.heap t.heap := by
  induction run with
  | nil => exact .done _
  | cons step _ ih => exact .cons step.changes ih

theorem Step.read (step : Step limit s (input fd i n r) t)
    (handle : i < 2^63) (size : n < 2^63) :
    exists bs : List UInt8, t.history = .received fd i bs :: s.history /\
      Memory.write s.heap {id := i} bs = some t.heap /\
      Status bs.length r /\ bs.length <= n /\ 0 < n /\
      exists old, lookup s.heap i = some old /\ n <= old.length := by
  generalize eq : input fd i n r = call at step
  cases step with
  | buffer life => cases life <;> cases eq
  | observe | send => cases eq
  | receive hi hn pos fits bound status stored =>
    simp only [input, StreamCall.mk.injEq, List.cons.injEq, Value.i32.injEq, Value.i64.injEq,
      and_true, true_and] at eq
    let .intro (.intro same (.intro a b)) ret := eq
    rw [same, natInj handle hi a, natInj size hn b, ret]
    exact .intro _ (.intro rfl (.intro stored (.intro status (.intro bound (.intro pos fits)))))

theorem Step.byte (step : Step limit s (IO.byte i off v) t)
    (handle : i < 2^63) (index : off < 2^63) :
    t = s /\ Slice s i off 1 [v] := by
  generalize eq : IO.byte i off v = call at step
  cases step with
  | buffer life => cases life <;> cases eq
  | receive | send => cases eq
  | @observe _ _ b hi ho hit =>
    simp only [IO.byte, StreamCall.mk.injEq, List.cons.injEq, Value.i64.injEq,
      and_true, true_and] at eq
    have small (x : UInt8) : x.toNat < 2^63 := by have := x.toNat_lt; omega
    rw [natInj handle hi eq.1.1, natInj index ho eq.1.2,
      UInt8.toNat_inj.mp (natInj (small v) (small b) eq.2)]
    exact .intro rfl hit

theorem Step.write (step : Step limit s (output fd i off n r) t)
    (handle : i < 2^63) (index : off < 2^63) (size : n < 2^63) :
    exists bs, Slice s i off n bs /\ 0 < n /\ Status r.toInt.toNat r /\
      r.toInt.toNat <= n /\
      t = {s with history := .accepted fd i (bs.take r.toInt.toNat) :: s.history} := by
  generalize eq : output fd i off n r = call at step
  cases step with
  | buffer life => cases life <;> cases eq
  | receive | observe => cases eq
  | send hi ho hn pos le status hit =>
    simp only [output, StreamCall.mk.injEq, List.cons.injEq, Value.i32.injEq, Value.i64.injEq,
      and_true, true_and] at eq
    let .intro (.intro same (.intro a (.intro b c))) ret := eq
    rw [same, natInj handle hi a, natInj index ho b, natInj size hn c, ret,
      status.count (Nat.lt_of_le_of_lt le hn)]
    exact .intro _ (.intro hit (.intro pos (.intro status (.intro le rfl))))

theorem Step.validLength (step : Step limit s (input fd i n r) t)
    (handle : i < 2^63) (size : n < 2^63) :
    (view i t.history).length = r.toInt.toNat := by
  let .intro bs (.intro hist (.intro _ (.intro status (.intro bound _)))) := step.read handle size
  simp [hist, view, status.count (Nat.lt_of_le_of_lt bound size)]

theorem Step.byteValue (step : Step limit s (IO.byte i off v) t)
    (handle : i < 2^63) (index : off < 2^63) :
    (view i s.history)[off]? = some v := by
  have hit := (step.byte handle index).2
  have lt : off < (view i s.history).length := hit.1
  have val := hit.2.1
  rw [List.drop_eq_getElem_cons lt, List.take_succ_cons, List.take_zero] at val
  rw [List.getElem?_eq_getElem lt, (List.cons.inj val).1]

/-- An input both establishes and limits access. For every representable
index the byte reply is determined by this input's new payload. -/
theorem afterRead (step : Step limit s (input fd i n r) t)
    (handle : i < 2^63) (size : n < 2^63) (index : off < 2^63) :
    Step limit t (byte i off v) u <->
      u = t /\ (view i t.history)[off]? = some v := by
  constructor
  . intro hit
    exact .intro (hit.byte handle index).1 (hit.byteValue handle index)
  . intro h
    let .intro same val := h
    subst u
    let .intro bs (.intro hist (.intro stored _)) := step.read handle size
    have visible : view i t.history = bs := by simp [hist, view]
    rw [visible] at val
    let .intro lt eq := List.getElem?_eq_some_iff.mp val
    subst v
    apply Step.observe handle index
    rw [Slice, visible]
    refine .intro lt (.intro ?_ ?_)
    . rw [List.drop_eq_getElem_cons lt]; rfl
    . let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro load _)))))) := write_safe stored
      let .intro old (.intro live (.intro bound bytes)) := read_exact.mp load
      apply read_exact.mpr
      refine .intro old (.intro live (.intro (by change off + 1 <= old.length; omega) ?_))
      have pos : off < old.length := by omega
      have cell := congrArg (fun xs : Memory.Bytes => xs[off]?) bytes
      simp only [List.drop_zero, List.getElem?_take, lt, ite_true, initialized,
        List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem pos,
        Option.map_some, Option.some.injEq] at cell
      rw [List.drop_eq_getElem_cons pos, cell]
      rfl

/-- This condition talks about stream calls, so an alias that issues a
new read also ends the previous view. Reads of other handles are allowed. -/
def NoRead (i : Nat) (cs : Calls) :=
  forall fd n r, Not (Membership.mem cs (input fd i n r))

theorem sameView (run : Api.Path (Step limit) s cs t) (quiet : NoRead i cs) :
    view i t.history = view i s.history := by
  induction run with
  | nil => rfl
  | cons first _ ih =>
    rw [ih (fun fd n r hit => quiet fd n r (.tail _ hit))]
    cases first with
    | buffer | observe | send => rfl
    | @receive fd j n r _ _ _ _ _ _ _ _ _ =>
      have ne : Not (i = j) := by
        intro eq
        subst j
        exact quiet fd n r (.head _)
      simp [view, ne]

theorem noStaleByte (first : Step limit s (input fd i n r) t)
    (more : Api.Path (Step limit) t cs u) (quiet : NoRead i cs)
    (handle : i < 2^63) (size : n < 2^63) (index : off < 2^63)
    (past : r.toInt.toNat <= off) : Not (Step limit u (byte i off v) w) := by
  intro hit
  have valid := (hit.byte handle index).2.1
  rw [sameView more quiet, first.validLength handle size] at valid
  omega

theorem noStaleWrite (first : Step limit s (input fd i n r) t)
    (more : Api.Path (Step limit) t cs u) (quiet : NoRead i cs)
    (handle : i < 2^63) (size : n < 2^63) (index : off < 2^63)
    {out : Int32} {status : Int64} (count : k < 2^63)
    (past : r.toInt.toNat < off + k) :
    Not (Step limit u (output out i off k status) w) := by
  intro hit
  let .intro bs (.intro range _) := hit.write handle index count
  have valid := range.1
  rw [sameView more quiet, first.validLength handle size] at valid
  omega

theorem retired {h : Int64} (hit : Step limit s (Buffers.release h) t)
    (later : Api.Path (Step limit) t cs u) : lookup u.heap h.toInt.toNat = none := by
  generalize eq : Buffers.release h = call at hit
  cases hit with
  | receive | send | observe => cases eq
  | buffer act =>
    cases act with
    | alloc | refused => cases eq
    | free handle move =>
      cases eq
      have run := (Language.Memory.transition_iff .rfl .rfl).mp move
      simp only [Allocator.perform, Option.map_eq_some_iff, Prod.mk.injEq, and_true,
        exists_eq_right] at run
      rw [Int64.toInt_ofNat_of_lt handle, Int.toNat_natCast]
      exact stale_after run (changes later)

theorem noAccessAfterFree (hit : Step limit s (Buffers.release (Int64.ofNat i)) t)
    (later : Api.Path (Step limit) t cs u) (handle : i < 2^63) (index : off < 2^63)
    (size : n < 2^63) :
    Not (Step limit u (byte i off v) w) /\
    Not (Step limit u (input fd i n r) w) /\ Not (Step limit u (output fd i off n r) w) /\
    Not (Step limit u (Buffers.release (Int64.ofNat i)) w) := by
  have gone := retired hit later
  rw [Int64.toInt_ofNat_of_lt handle, Int.toNat_natCast] at gone
  have absent {a : Address} {bs : List UInt8} {k : Nat} (same : a.id = i)
      (load : Memory.read u.heap a k = some bs) : False := by
    let .intro old (.intro live _) := read_exact.mp load
    rw [same, gone] at live
    cases live
  refine .intro (fun p => absent rfl (p.byte handle index).2.2.2)
    (.intro ?_ (.intro ?_ ?_))
  . intro p
    let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro live _))))))) := p.read handle size
    rw [gone] at live
    cases live
  . intro p
    let .intro _ (.intro range _) := p.write handle index size
    exact absent rfl range.2.2
  . intro p
    generalize eq : Buffers.release (Int64.ofNat i) = call at p
    cases p with
    | receive | send | observe => cases eq
    | buffer act =>
      cases act with
      | alloc | refused => cases eq
      | free lt move =>
        have val := (List.cons.inj (StreamCall.mk.inj eq).2.1).1
        have same := natInj handle lt (Value.i64.inj val)
        let .intro _ (.intro _ (.intro shape _)) := move.2.2.2
        let .intro old (.intro live _) := shape
        rw [same] at gone
        rw [gone] at live
        cases live

private theorem splitPath (xs ys : Calls) (run : Api.Path (Step limit) s (xs ++ ys) t) :
    exists u, Api.Path (Step limit) s xs u /\ Api.Path (Step limit) u ys t := by
  induction xs generalizing s with
  | nil => exact .intro s (.intro (.nil _) run)
  | cons e xs ih =>
    cases run with
    | cons first tail =>
      let .intro u (.intro start stop) := ih tail
      exact .intro u (.intro (.cons first start) stop)

variable {ty : Ty} {a : Stmt} {env : EvalEnv} {z : EvalResult} {rest : Calls}
  {before between after : Calls}

def entries : Calls -> Nat
  | [] => 0
  | c :: cs =>
    match c.op with
    | .read | .write => entries cs + 1
    | _ => entries cs

/-- Dropping exactly the number of subsequent I/O operations recovers
the prior state of the log, including when bytes or handles repeat. -/
theorem historyAt (trace : Api.Path (Step limit) s cs t) :
    t.history.drop (entries cs) = s.history := by
  induction trace with
  | nil => rfl
  | @cons _ _ dest _ es step _ ih =>
    cases step with
    | buffer action => cases action <;> exact ih
    | observe => exact ih
    | receive | send =>
      change dest.history.drop (entries es + 1) = _
      rw [<- List.drop_drop, ih]
      rfl

/-- Isolate any two consumed calls in their original order. An unused
reply is never subject to the protocol, even when it is malformed. -/
theorem Runs.pair {x y : StreamCall}
    (run : Runs limit s t ty a env
      ((before ++ x :: (between ++ y :: after)) ++ rest) z rest) :
    exists p q r u, Step limit p x q /\ Api.Path (Step limit) q between r /\
      Step limit r y u /\ Api.Path (Step limit) u after t := by
  let .intro used (.intro eq acts) := ((path ..).mp run).2
  rw [<- List.append_cancel_right eq] at acts
  let .intro _ (.intro _ tail) := splitPath before _ acts
  cases tail with
  | cons first later =>
    let .intro _ (.intro steps last) := splitPath between _ later
    cases last with
    | cons second endPath =>
      exact .intro _ (.intro _ (.intro _ (.intro _ (.intro first (.intro steps (.intro second endPath))))))

theorem validByte (handle : i < 2^63) (size : n < 2^63) (index : off < 2^63)
    (quiet : NoRead i between)
    (run : Runs limit s t ty a env
      ((before ++ input fd i n r :: (between ++ byte i off v :: after)) ++ rest) z rest) :
    off < r.toInt.toNat /\ exists bs : List UInt8, bs.length = r.toInt.toNat /\
      bs[off]? = some v /\ t.history[entries after + entries between]? = some (.received fd i bs) := by
  let .intro p (.intro q (.intro u (.intro w (.intro first (.intro steps (.intro last suffixTrace)))))) := run.pair
  have valid := (last.byte handle index).2.1
  have value := last.byteValue handle index
  rw [sameView steps quiet, first.validLength handle size] at valid
  rw [sameView steps quiet] at value
  refine .intro valid (.intro (view i q.history) (.intro (first.validLength handle size)
    (.intro value ?_)))
  rw [<- List.getElem?_drop, historyAt suffixTrace, (last.byte handle index).1]
  have prior := historyAt steps
  let .intro bs (.intro hist _) := first.read handle size
  rw [hist] at prior
  have atHead := congrArg List.head? prior
  simpa [hist, view] using atHead

/-- A write offers only bytes made visible by the most recent read.
Both entries are identified by position in the final log. A short
write records the accepted prefix, even when a later write repeats it. -/
theorem validWrite (handle : i < 2^63) (size : n < 2^63) (index : off < 2^63)
    {out : Int32} {status : Int64} (count : k < 2^63) (quiet : NoRead i between)
    (run : Runs limit s t ty a env
      ((before ++ input fd i n r :: (between ++ output out i off k status :: after)) ++ rest)
        z rest) :
    off + k <= r.toInt.toNat /\ status.toInt.toNat <= k /\
      exists bs : List UInt8, bs.length = r.toInt.toNat /\
        t.history[entries after + 1 + entries between]? = some (.received fd i bs) /\
        t.history[entries after]? =
          some (.accepted out i ((bs.drop off).take status.toInt.toNat)) := by
  let .intro p (.intro q (.intro u (.intro w (.intro first (.intro steps (.intro last tail)))))) := run.pair
  let .intro all (.intro slice (.intro _ (.intro _ (.intro le eq)))) := last.write handle index count
  have valid := slice.1
  rw [sameView steps quiet, first.validLength handle size] at valid
  refine .intro valid (.intro le (.intro (view i q.history)
    (.intro (first.validLength handle size) (.intro ?_ ?_))))
  . have prior := historyAt (Api.Path.cons last tail)
    change t.history.drop (entries after + 1) = u.history at prior
    rw [<- List.getElem?_drop, prior]
    let .intro bs (.intro hist _) := first.read handle size
    have old := historyAt steps
    rw [hist] at old
    simpa [hist, view] using congrArg List.head? old
  . have logged := historyAt tail
    rw [eq, slice.2.1, sameView steps quiet, List.take_take, Nat.min_eq_left le] at logged
    simpa using congrArg List.head? logged

theorem noByteAfterFree (handle : i < 2^63) (index : off < 2^63) :
    Not (Runs limit s t ty a env
      ((before ++ Buffers.release (Int64.ofNat i) :: (between ++ byte i off v :: after)) ++ rest)
        z rest) := by
  intro run
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro first (.intro steps (.intro last _)))))) := run.pair
  exact (noAccessAfterFree (fd := 0) (r := 0) (n := 1) first steps handle index
    (by decide)).1 last

end Gnosis.Verifier.Stream.Statement.IO
