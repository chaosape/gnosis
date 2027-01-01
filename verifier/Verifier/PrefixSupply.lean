import Verifier.FileInclusion

/-! Recover the same supplied prefix, including the payload of each
read, when a complete walk chooses new byte observations. -/
namespace Gnosis.Verifier.Stream.ProtocolLoop.Inclusion
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO (Device)
open Symbolic.Resource (memory)
open Pool (Supply Delivered)

variable {src : Supply} {s t u : Device} {limit : Nat} {a b pre post : Calls}

private def payload (log : List Channel.Event) (i n : Nat) :=
  match log.reverse[i]? with
  | some (.received _ _ bs) => if bs.length = n then bs else List.replicate n 0
  | _ => List.replicate n 0

def supply (log : List Channel.Event) : Supply where
  bytes prev _ _ n := payload log prev.length n
  size := by intros; unfold payload; split
             . split <;> simp_all
             . simp

theorem supplied (path : Api.Path (Statement.IO.Step limit) s a t) :
    Api.Path (Delivered (supply t.history) limit) s a t := by
  induction path with
  | nil => exact .nil _
  | @cons start mid dest c tail step more ih =>
    refine .cons (.intro step ?_) ih
    intro read
    cases step with
    | buffer h => cases h <;> contradiction
    | observe | send => contradiction
    | @receive fd i n r h bs id size _ _ le status _ =>
      refine .intro fd (.intro i (.intro n (.intro r (.intro rfl (.intro id (.intro size ?_))))))
      have hist := Statement.IO.historyAt more
      change dest.history.drop _ = .received fd i bs :: start.history at hist
      have split := List.take_append_drop (Statement.IO.entries tail) dest.history
      rw [hist] at split
      have atIndex : dest.history.reverse[start.history.length]? = some (.received fd i bs) := by
        have eq := congrArg List.reverse split
        rw [<- eq,List.reverse_append,List.reverse_cons,List.append_assoc,List.getElem?_append_right
          (by simp),List.length_reverse,Nat.sub_self]
        rfl
      rw [status.count (Nat.lt_of_le_of_lt le size)]
      simp [supply,payload,atIndex]

private def heapAfter (h : Heap) : StreamCall -> Option Heap
  | .mk .newBuffer [.i64 n] (.i64 r) =>
    if r = -1 then some h else (malloc limit h n.toInt.toNat).map Prod.fst
  | .mk .freeBuffer [.i64 i] .unit => Memory.free h {id := i.toInt.toNat}
  | _ => none

private theorem storage {h k : Heap} {c : StreamCall} (step : Statement.Buffers.Step limit h c k) :
    heapAfter (limit := limit) h c = some k := by
  cases step with
  | refused => simp [heapAfter,Statement.Buffers.request]
  | @alloc _ _ n i size id _ move =>
    have pos : Not (Int64.ofNat i = -1) := by
      intro eq
      have x := congrArg Int64.toInt eq
      rw [Int64.toInt_ofNat_of_lt id] at x
      change (_ : Int) = -1 at x
      omega
    have run := (Language.Memory.transition_iff .rfl .rfl).mp move
    simp only [Allocator.perform,Option.map_eq_some_iff] at run
    let .intro (out, ptr) (.intro success eq) := run
    cases eq
    simp [heapAfter,Statement.Buffers.request,pos,Int64.toInt_ofNat_of_lt size,success]
  | free id move =>
    have run := (Language.Memory.transition_iff .rfl .rfl).mp move
    simp only [Allocator.perform,Option.map_eq_some_iff,Prod.mk.injEq,and_true,exists_eq_right] at run
    simp [heapAfter,Statement.Buffers.release,Int64.toInt_ofNat_of_lt id,run]


private theorem inputLog {fd : Int32} {i n : Nat} {r : Int64}
    (step : Delivered src limit s (Statement.IO.input fd i n r) t) (small : i < 2^63) :
    t.history = .received fd i (src.bytes s.history fd i r.toInt.toNat) :: s.history := by
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro eq (.intro id (.intro _ hist)))))) :=
    step.2 rfl
  simp only [Statement.IO.input,StreamCall.mk.injEq,List.cons.injEq,Value.i32.injEq,
    Value.i64.injEq,true_and,and_true] at eq
  have nat := congrArg Int64.toInt eq.1.2.1
  rw [Int64.toInt_ofNat_of_lt small,Int64.toInt_ofNat_of_lt id] at nat
  rw [eq.1.1,Int.ofNat_inj.mp nat,eq.2,hist]

private theorem bufferStep {c : StreamCall} {h : Heap}
    (first : Statement.Buffers.Step limit s.heap c h) (second : Statement.IO.Step limit s c u) :
    {s with heap := h} = u := by
  cases second with
  | buffer other =>
    have eq := Option.some.inj ((storage first).symm.trans (storage other))
    rw [eq]
  | receive | observe | send => cases first

theorem determined {c : StreamCall}
    (x : Delivered src limit s c t) (y : Delivered src limit s c u) : t = u := by
  have first := x.1
  cases first with
  | buffer h => exact bufferStep h y.1
  | observe id idx _ => exact (y.1.byte id idx).1.symm
  | send id idx size _ le status part =>
    let .intro bs (.intro hit (.intro _ (.intro _ (.intro _ eq)))) := y.1.write id idx size
    rw [eq,status.count (Nat.lt_of_le_of_lt le size),hit.2.1,part.2.1]
  | receive id size _ _ _ _ stored =>
    have same := (inputLog x id).trans (inputLog y id).symm
    let .intro bs (.intro log (.intro fill _)) := y.1.read id size
    rw [log] at same
    simp only [List.cons.injEq,Channel.Event.received.injEq,true_and,and_true] at same
    subst bs
    rw [stored] at fill
    cases u
    simp_all

private theorem splitDelivered (path : Api.Path (Delivered src limit) s (a ++ b) t) :
    exists m, Api.Path (Delivered src limit) s a m /\ Api.Path (Delivered src limit) m b t := by
  induction a generalizing s with
  | nil => exact .intro s (.intro (.nil _) path)
  | cons c a ih =>
    cases path with
    | cons step more =>
      let .intro mid (.intro before after) := ih more
      exact .intro mid (.intro (.cons step before) after)

theorem cancel (past : Api.Path (Delivered src limit) s a t)
    (whole : Api.Path (Delivered src limit) s (a ++ b) u) :
    Api.Path (Delivered src limit) t b u := by
  induction past with
  | nil => exact whole
  | cons first _ ih =>
    cases whole with
    | cons other rest =>
      cases determined first other
      exact ih rest


private theorem headByte {i off : Nat} {v : UInt8}
    (step : Statement.IO.Step limit s (Statement.IO.byte i off v) t) :
    i < 2^63 /\ off < 2^63 -> (Channel.view i s.history)[off]? = some v :=
  fun h => step.byteValue h.1 h.2

/-- If the original walk has already performed a byte observation, a
second realization on the same input must observe precisely that byte.
Even when an index wraps, compare the concrete indices carried by the
two device derivations. -/
private theorem observed {i off : Nat} {v w : UInt8}
    (x : Statement.IO.Step limit s (Statement.IO.byte i off v) t)
    (y : Statement.IO.Step limit s (Statement.IO.byte i off w) u) : v = w := by
  generalize eq : Statement.IO.byte i off v = c at x
  cases x with
  | buffer h => cases h <;> cases eq
  | receive | send => cases eq
  | @observe j k b id idx visible =>
    simp only [Statement.IO.byte,StreamCall.mk.injEq,List.cons.injEq,Value.i64.injEq,
      true_and,and_true] at eq
    have bytes := congrArg Int64.toInt eq.2
    have small (x : UInt8) : x.toNat < 2^63 := by have := x.toNat_lt; omega
    rw [Int64.toInt_ofNat_of_lt (small _),Int64.toInt_ofNat_of_lt (small _)] at bytes
    have same := UInt8.toNat_inj.mp (Int.ofNat_inj.mp bytes)
    subst b
    have rwCall : Statement.IO.byte i off w = Statement.IO.byte j k w := by
      rw [Statement.IO.byte,Statement.IO.byte,eq.1.1,eq.1.2]
    rw [rwCall] at y
    have a := headByte (Statement.IO.Step.observe (limit := limit) id idx visible) (.intro id idx)
    exact Option.some.inj (a.symm.trans (y.byteValue id idx))

private theorem lengths (same : SameSchedule a b) : a.length = b.length := by
  induction same with
  | fixed => rfl
  | observe => simp [Observation.script]
  | append _ _ x y => simp [x,y]

theorem aligned (same : SameSchedule a b) (eq : a = pre ++ post)
    (past : Api.Path (Delivered src limit) s (pre.filter memory) t)
    (whole : Api.Path (Delivered src limit) s (b.filter memory) u) :
    List.IsPrefix pre b := by
  induction same generalizing s t u pre post with
  | fixed => exact .intro _ eq.symm
  | observe o v w =>
    cases pre with
    | nil => exact .intro _ rfl
    | cons c pre =>
      have hd := (List.cons.inj eq).1
      subst c
      rw [List.filter_cons_of_pos (by rfl)] at past
      rw [Observation.memory] at whole
      cases past with
      | cons first _ =>
        cases whole with
        | cons next _ =>
          cases observed first.1 next.1
          exact .intro _ eq.symm
  | @append left first right last one _ ih jh =>
    rw [List.filter_append] at whole
    let .intro mid (.intro l r) := splitDelivered whole
    rcases List.append_eq_append_iff.mp eq with long | short
    . let .intro part (.intro split suffix) := long
      rw [split,List.filter_append] at past
      let .intro q (.intro before after) := splitDelivered past
      let .intro extra h := ih (pre := left) (post := []) (List.append_nil _).symm before l
      have size : left.length = first.length := lengths one
      have nil : extra = [] := by
        have len := congrArg List.length h
        rw [List.length_append] at len
        exact List.length_eq_zero_iff.mp (by omega)
      rw [nil,List.append_nil] at h
      subst first
      have states := cancel before (b := []) (by rwa [List.append_nil] : Api.Path (Delivered src limit) s (left.filter memory ++ []) mid)
      cases states
      let .intro tail eq' := jh suffix after r
      exact .intro tail (by rw [split,List.append_assoc,eq'])
    . let .intro part (.intro split _) := short
      let .intro extra h := ih split past l
      exact .intro (extra ++ last) (by rw [<- List.append_assoc,h])


open WindowAdapter

theorem good {q r : Linked.State} {cmds : List Command}
    (initial : Linked.Good q) (path : Linked.run limit q cmds = some (a,r)) :
    Linked.Good r := by
  induction cmds generalizing q a with
  | nil => simp [Linked.run] at path; rwa [<- path.2]
  | cons c cmds ih =>
    simp [Linked.run,Option.bind_eq_some_iff] at path
    let .intro _ (.intro _ (.intro step (.intro _ (.intro more _)))) := path
    exact ih (Linked.preserve initial step) more

theorem resume {q : Linked.State} {attempts : List Attempts.Attempt}
    (ran : Attempts.run limit {} none attempts = some (a,q))
    (rep : Represents (Linked.abstractState q) t)
    (more : Api.Path (Statement.IO.Step limit) t b u) :
    exists commands state, Linked.run limit q commands = some (b,state) /\
      Represents (Linked.abstractState state) u := by
  let .intro commands (.intro finalState (.intro success related)) := backward rep more
  have valid := good Linked.initial (Attempts.erasure ran)
  have eq := (Linked.agreement valid limit commands).trans success
  let .intro pair (.intro run same) := Option.map_eq_some_iff.mp eq
  cases pair with
  | mk events state =>
    let .intro cs slots := Prod.mk.inj same
    rw [<- cs]
    exact .intro _ (.intro _ (.intro run (by rwa [slots])))

theorem extendAttempts {q r f : Linked.State} {xs ys : List Attempts.Attempt}
    {pending : Option Runtime.Transfer.Request}
    (one : Attempts.run limit q pending xs = some (a,r))
    (two : Attempts.run limit r none ys = some (b,f)) :
    Attempts.run limit q pending (xs ++ ys) = some (a ++ b,f) := by
  induction xs generalizing q pending a with
  | nil =>
    cases pending <;> simp [Attempts.run] at one
    rw [one.1,one.2]
    exact two
  | cons x xs ih =>
    rw [List.cons_append,Attempts.run]
    rw [Attempts.run] at one
    split at one
    . contradiction
    . rename_i no
      rw [ite_eq_right no]
      split at one
      . rename_i again
        rw [ite_eq_left again]
        split at one
        . rename_i quiet
          rw [ite_eq_left quiet]
          exact ih one
        . contradiction
      . rename_i done
        rw [ite_eq_right done]
        simp [Option.bind_eq_some_iff] at one
        let .intro e (.intro mid (.intro step (.intro events (.intro next same)))) := one
        rw [<- same]
        simp [step,ih next]

end Gnosis.Verifier.Stream.ProtocolLoop.Inclusion
