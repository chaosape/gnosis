import Verifier.PoolWindow
import Verifier.ProtocolCounter

/-! A sequence invariant for an input and output descriptor. Interleave
direct single-byte offers and accepted buffered writes in call order.
Each annotation names a remaining suffix of a specific input. -/
namespace Gnosis.Verifier.Stream.ByteFlow
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO (Device received byte input output)
open Symbolic.Resource (memory Transfer transfer_iff)

structure Link where
  source : Int32
  sink : Int32

def Link.allows (l : Link) : StreamCall -> Bool
  | .mk .read (.i32 fd :: _) _ => fd == l.source
  | .mk .write (.i32 fd :: _) _ | .mk .putByte (.i32 fd :: _) _ => fd == l.sink
  | .mk .newBuffer .. | .mk .freeBuffer .. | .mk .bufferByte .. => true
  | _ => false

abbrev Bytes := List UInt8

structure Log where
  device : Device := {}
  sent : Bytes := []

def accepted (c : StreamCall) (t : Device) : Bytes :=
  match c with
  | .mk .write _ _ => match t.history with
    | .accepted _ _ part :: _ => part
    | _ => []
  | .mk .putByte [.i32 _,.i64 b] (.i32 r) =>
    if r = 0 then [UInt8.ofNat b.toInt.toNat] else []
  | _ => []

def Record (limit : Nat) (s : Log) (c : StreamCall) (t : Log) :=
  (if memory c then Statement.IO.Step limit s.device c t.device else t.device = s.device) /\
    t.sent = s.sent ++ accepted c t.device

variable {s t : Log} {limit : Nat} {cs ds : Calls} {c : StreamCall}

theorem lift {u : Device} (path : Api.Path (Statement.IO.Step limit) s.device (cs.filter memory) u) :
    exists t, Api.Path (Record limit) s cs t /\ t.device = u := by
  induction cs generalizing s with
  | nil => cases path; exact .intro s (.intro (.nil _) rfl)
  | cons c cs ih =>
    rw [List.filter_cons] at path
    split at path
    . rename_i yes
      cases path with
      | @cons _ mid _ _ _ step tail =>
        let .intro t (.intro more eq) := ih (s := .mk mid (s.sent ++ accepted c mid)) tail
        exact .intro t (.intro (.cons (.intro (by rw [ite_eq_left yes]; exact step) rfl) more) eq)
    . rename_i no
      let .intro t (.intro more eq) := ih (s := .mk s.device (s.sent ++ accepted c s.device)) path
      exact .intro t (.intro (.cons (.intro (by rw [ite_eq_right no]) rfl) more) eq)

theorem erase (run : Api.Path (Record limit) s cs t) :
    Api.Path (Statement.IO.Step limit) s.device (cs.filter memory) t.device := by
  induction run with
  | nil => exact .nil _
  | cons first _ ih =>
    have step := first.1
    rw [List.filter_cons]
    split
    . rename_i yes; rw [ite_eq_left yes] at step; exact .cons step ih
    . rename_i no; rw [ite_eq_right no] at step; rwa [step] at ih

theorem transfer (limit : Nat) (cs : Calls) (u : Device) :
    Transfer limit cs u <-> exists t, Api.Path (Record limit) {} cs t /\ t.device = u := by
  rw [transfer_iff]
  exact .intro (fun h => lift (s := {}) h) (fun h => by
    let .intro t (.intro path eq) := h
    rw [<- eq]
    exact erase path)

def Outcome (t : Log) (n : Nat) :=
  (n = 0 /\ received t.device.history = t.sent) \/
  (n = 1 /\ List.IsPrefix t.sent (received t.device.history))

inductive Debt where
  | clear
  | pending (id start length : Nat)
  | finished
  deriving DecidableEq

def Debt.holds (s : Log) (n : Nat) : Debt -> Prop
  | .clear => n = 0 /\ received s.device.history = s.sent
  | .pending i off len =>
    let owed := (Channel.view i s.device.history).drop off
    n = 0 /\ owed.length = len /\ received s.device.history = s.sent ++ owed
  | .finished => Outcome s n

def Rule (a : Debt) (cs : Calls) (k : Nat) (b : Debt) :=
  forall limit s t n, Debt.holds s n a -> Api.Path (Record limit) s cs t ->
    Debt.holds t (n + k) b

variable {a b d : Debt} {k m : Nat}

theorem Rule.append (h : Rule a cs k b) (g : Rule b ds m d) :
    Rule a (cs ++ ds) (k + m) d := by
  intro limit s t n ok run
  have split {x y : Log} {xs ys : Calls} (walk : Api.Path (Record limit) x (xs ++ ys) y) :
      exists z, Api.Path (Record limit) x xs z /\ Api.Path (Record limit) z ys y := by
    induction xs generalizing x with
    | nil => exact .intro x (.intro (.nil _) walk)
    | cons c rest ih =>
      cases walk with
      | cons head tail =>
        let .intro z (.intro pre post) := ih tail
        exact .intro z (.intro (.cons head pre) post)
  let .intro u (.intro left right) := split run
  rw [<- Nat.add_assoc]
  exact g limit u t _ (h limit s u _ ok left) right

theorem Rule.endClear (ok : Rule a cs k .clear) : Rule a cs k .finished :=
  fun limit s t n h path => Or.inl (ok limit s t n h path)

theorem Rule.single
    (move : forall limit s t n, Debt.holds s n a -> Record limit s c t -> Debt.holds t (n+k) b) :
    Rule a [c] k b := by
  intro limit s t n h path
  cases path with
  | cons first rest => cases rest; exact move limit s t n h first

def quiet (c : StreamCall) := c.op == .newBuffer || c.op == .freeBuffer

theorem silent (a : Debt) (yes : cs.all quiet) : Rule a cs 0 a := by
  induction cs with
  | nil => intro limit s t n h path; cases path; exact h
  | cons c cs ih =>
    let .intro head tail := Bool.and_eq_true_iff.mp yes
    refine Rule.append (k := 0) (Rule.single ?_) (ih tail)
    intro limit s t n ok run
    have move := run.1
    have same := run.2
    have pair : t.device.history = s.device.history /\ t.sent = s.sent := by
      generalize t.device = u at move same |-
      cases c with
      | mk op args r =>
        simp only [quiet,Bool.or_eq_true,beq_iff_eq] at head
        rcases head with eq | eq <;> subst op <;>
          change Statement.IO.Step limit _ _ _ at move <;>
          cases move <;> exact .intro rfl (by simpa [accepted] using same)
    cases a <;> simp only [Debt.holds,Outcome,pair.1,pair.2,Nat.add_zero] at * <;> assumption

def refill (i n : Nat) (r : Int64) : Debt :=
  if n = 0 then (if r = -1 then .finished else .clear) else .pending i 0 n

def errorCount (r : Int64) := if r = -1 then 1 else 0

theorem read {i size : Nat} (id : i < 2^63) (small : size < 2^63) (fd : Int32) (r : Int64) :
    Rule .clear [input fd i size r] (errorCount r) (refill i r.toInt.toNat r) := by
  apply Rule.single
  intro limit s t n ok step
  change n = 0 /\ _ at ok
  have move : Statement.IO.Step limit s.device (input fd i size r) t.device := step.1
  let .intro bs (.intro _ (.intro log (.intro _ (.intro len _)))) := Pool.effect move id small
  have same : t.sent = s.sent := by simpa [accepted,input] using step.2
  by_cases fail : r = -1
  . subst r
    have zero : bs.length = 0 := len
    have nil := List.length_eq_zero_iff.mp zero
    apply Or.inr
    rw [ok.1]
    exact .intro rfl (.intro [] (by rw [log,received,nil,same,ok.2]))
  rw [errorCount,ite_eq_right fail,ok.1,Nat.zero_add]
  by_cases zero : r.toInt.toNat = 0
  . rw [refill,ite_eq_left zero,ite_eq_right fail]
    have nil := List.length_eq_zero_iff.mp (len.trans zero)
    exact .intro rfl (by rw [log,received,nil,same,ok.2,List.append_nil])
  rw [refill,ite_eq_right zero,Debt.holds,log,received,ok.2,same]
  simp [Channel.view,len]

def pay (i off len paid : Nat) : Debt :=
  if paid = 0 then .finished
  else if paid = len then .clear else .pending i (off + paid) (len - paid)

def missed (paid : Nat) := if paid = 0 then 1 else 0

theorem advance {i off len paid n : Nat} (ok : Debt.holds s n (.pending i off len))
    (hist : received t.device.history = received s.device.history)
    (shown : Channel.view i t.device.history = Channel.view i s.device.history)
    (out : t.sent = s.sent ++ ((Channel.view i s.device.history).drop off).take paid)
    (bound : paid <= len) :
    Debt.holds t (n + missed paid) (pay i off len paid) := by
  let .intro zero (.intro size eq) := ok
  subst n
  rw [Nat.zero_add]
  by_cases none : paid = 0
  . subst paid
    apply Or.inr
    exact .intro rfl (.intro ((Channel.view i s.device.history).drop off) (by rw [hist,eq,out,List.take_zero,List.append_nil]))
  rw [pay,missed,ite_eq_right none,ite_eq_right none]
  split
  . rename_i full
    exact .intro rfl (by rw [hist,eq,out,List.take_of_length_le (by omega)])
  rw [Debt.holds,hist,shown,eq,out,<- List.drop_drop]
  simp only [List.append_assoc,List.take_append_drop]
  simp only [List.length_drop, true_and, size] at *

theorem write {i off len size : Nat} (hi : i < 2^63) (ho : off < 2^63) (hn : size < 2^63)
    (fd : Int32) (r : Int64) (bound : r.toInt.toNat <= len) :
    Rule (.pending i off len) [output fd i off size r]
      (missed r.toInt.toNat) (pay i off len r.toInt.toNat) := by
  apply Rule.single
  intro limit s t n ok step
  have move : Statement.IO.Step limit s.device (output fd i off size r) t.device := step.1
  let .intro bs (.intro slice (.intro _ (.intro _ (.intro fits log)))) := move.write hi ho hn
  refine advance ok (by rw [log,received]) (by rw [log,Channel.view]) ?_ bound
  rw [step.2,log,output,accepted,slice.2.1,List.take_take,Nat.min_eq_left fits]

def put (fd : Int32) (v : UInt8) (r : Int32) : StreamCall :=
  .mk .putByte [.i32 fd,.i64 (Int64.ofNat v.toNat)] (.i32 r)

def putCount (r : Int32) := if r = 0 then 1 else 0

theorem offer {i off len : Nat} (hi : i < 2^63) (ho : off < 2^63) (fd : Int32)
    (v : UInt8) (r : Int32) (pos : 0 < len) :
    Rule (.pending i off len) [byte i off v,put fd v r]
      (missed (putCount r)) (pay i off len (putCount r)) := by
  intro limit s t n ok path
  cases path with
  | @cons _ u _ _ _ first rest =>
    cases rest with
    | cons second last =>
      cases last
      have load : Statement.IO.Step limit s.device (byte i off v) u.device := first.1
      have one := load.byte hi ho
      have same : u.sent = s.sent := by simpa [accepted,byte] using first.2
      have eq : t.device = s.device := Eq.trans (show t.device = u.device from second.1) one.1
      refine advance ok (by rw [eq]) (by rw [eq]) ?_ (by unfold putCount; split <;> omega)
      have small : v.toNat < 2^63 := by have := v.toNat_lt; omega
      rw [second.2,same,put,accepted,Int64.toInt_ofNat_of_lt small,Int.toNat_natCast,UInt8.ofNat_toNat]
      unfold putCount
      split
      . rw [<- one.2.2.1]
      . rfl

/-- An edge can forget that it has no outstanding bytes at the exit.
A live suffix cannot be forgotten there. -/
private def accept (dst : Debt) (count : Nat) (rule : Rule a cs k b) :
    Except String (PLift (Rule a cs count dst)) := do
  if same : count = k then
    if target : b = dst then
      return .up (by rw [same,<- target]; exact rule)
    if last : b = .clear /\ dst = .finished then
      return .up (by rw [same,last.2]; rw [last.1] at rule; exact rule.endClear)
    throw "unaccounted input suffix or incorrect pending range"
  throw "incorrect failure count for byte flow"

def check (a : Debt) (cs : Calls) (count : Nat) (b : Debt) :
    Except String (PLift (Rule a cs count b)) := do
  if yes : cs.all quiet then return <- accept b count (silent a yes)
  match ha : a, hc : cs with
  | .clear, [.mk .read [.i32 fd,.i64 h,.i64 size] (.i64 r)] =>
    let i := h.toInt.toNat
    let n := size.toInt.toNat
    if args : i < 2^63 /\ Int64.ofNat i = h /\ n < 2^63 /\ Int64.ofNat n = size then
      let .up rule <- accept b count (read args.1 args.2.2.1 fd r)
      return .up (by
        rw [ha,hc,<- args.2.1,<- args.2.2.2]
        exact rule)
    throw "invalid input buffer"
  | .pending i off len, [.mk .write [.i32 fd,.i64 h,.i64 start,.i64 size] (.i64 r)] =>
    let n := size.toInt.toNat
    if args : i < 2^63 /\ Int64.ofNat i = h /\ off < 2^63 /\ Int64.ofNat off = start /\
        n < 2^63 /\ Int64.ofNat n = size /\ n <= len /\ r.toInt.toNat <= len then
      let .up rule <- accept b count (write args.1 args.2.2.1 args.2.2.2.2.1 fd r args.2.2.2.2.2.2.2)
      return .up (by
        rw [ha,hc,<- args.2.1,<- args.2.2.2.1,<- args.2.2.2.2.2.1]
        exact rule)
    throw "write skips, repeats or exceeds pending input"
  | .pending i off len, [.mk .bufferByte _ (.i64 v), .mk .putByte [.i32 fd,_] (.i32 r)] =>
    let x := UInt8.ofNat v.toInt.toNat
    if args : i < 2^63 /\ off < 2^63 /\ 0 < len /\ cs = [byte i off x,put fd x r] then
      let .up rule <- accept b count (offer args.1 args.2.1 fd x r args.2.2.1)
      return .up (by rw [ha,args.2.2.2]; exact rule)
    throw "byte offer must use the next pending input byte"
  | _, _ => throw "unsupported byte flow or missing pending range"

end Gnosis.Verifier.Stream.ByteFlow
