import Libraries.Memory.Step
import Libraries.Scalar

/-! Adapter for the two stream buffer lifetime operations. A successful
allocation must issue a fresh positive handle in the signed i64 range.
A refused request leaves the heap and frontier unchanged. -/
namespace Gnosis.Libraries.Memory.Buffer
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots
open Services (pack3 pack4 event)

abbrev slots : Slots := [U] :: (Scalar.slots ++ Allocator.slots)
def stepSlot : Slot slots [U] := .here
def inject : Labels (Scalar.slots ++ Allocator.slots) slots := fun i => .there i
def numbers : Labels Scalar.slots slots := fun i => inject (left Allocator.slots i)
def memory : Labels Allocator.slots slots := fun i => inject (right Scalar.slots i)

variable {G : Scope}

private def fits (n w : Expr G) : Body slots G :=
  .call (numbers Scalar.unsignedSlot) (pack3 (.lit (natCode 63)) n w)
private def int (n : Expr G) := event 3 (.fork .leaf n)
private def call (op : Nat) (a v : Expr G) := Expr.fork (event op (.fork a .leaf)) v

private def allocate (limit : Nat) : Body slots [U] :=
  ruleFor q with h n x id y t k =>
    .both (.equal q (pack3 h (call 0 (int n) (int id)) t))
      (.both (fits n x) (.both (fits id y)
        (.both (.equal n (.fork .leaf k))
          (.call (memory Allocator.stepSlot)
            (pack4 (.lit (natCode limit)) h (event 0 n) (.fork t (event 0 (.fork id .leaf))))))))

private def release (limit : Nat) : Body slots [U] :=
  ruleFor q with h id y t =>
    .both (.equal q (pack3 h (call 1 (int id) (event 0 .leaf)) t))
      (.both (fits id y) (.call (memory Allocator.stepSlot)
        (pack4 (.lit (natCode limit)) h (event 2 (.fork id .leaf)) (.fork t .leaf))))

private def refused : Body slots [U] :=
  ruleFor q with h a x =>
    .both (.equal q (pack3 h (call 0 (event 3 a) (.lit (taggedCode 3 (Scalar.signedCode (-1))))) h))
      (.call (numbers Scalar.signedSlot) (pack3 (.lit (natCode 63)) a x))

private def linked := Scalar.theory.link Allocator.theory
def theory (limit : Nat) : Program slots where
  body := fun i => match i with
    | .here => .either (allocate limit) (.either (release limit) refused)
    | .there j => (linked.body j).map inject

variable (limit : Nat)

private theorem imported (i : Slot (Scalar.slots ++ Allocator.slots) [U]) (d : Data) :
    Provable (theory limit) (inject i) d <-> Provable linked i d := by
  apply transport (f := @inject)
  intro K j
  rfl

theorem scalar (i : Slot Scalar.slots [U]) (d : Data) :
    Holds (theory limit) (numbers i) d <-> Holds Scalar.theory i d := by
  rw [<- adequate, <- adequate, numbers, imported, linked, linkLeft]

theorem alloc (i : Slot Allocator.slots [U]) (d : Data) :
    Holds (theory limit) (memory i) d <-> Holds Allocator.theory i d := by
  rw [<- adequate, <- adequate, memory, imported, linked, linkRight]

def newCall (a v : Data) :=
  Data.fork (taggedCode 0 (.fork (taggedCode 3 a) .leaf)) (taggedCode 3 v)
def freeCall (id : Data) :=
  Data.fork (taggedCode 1 (.fork (taggedCode 3 (.fork .leaf id)) .leaf)) (taggedCode 0 .leaf)

theorem peel (h : Heap) (e t : Data) :
    Provable (theory limit) stepSlot (.fork (Allocator.heap h) (.fork e t)) <->
    (exists n x, Scalar.Unsigned 63 n x /\ exists id y, Scalar.Unsigned 63 id y /\
      e = newCall (.fork .leaf n) (.fork .leaf id) /\ (exists k, n = .fork .leaf k) /\
      Holds Allocator.theory Allocator.stepSlot
        (args (natCode limit) (Allocator.heap h) (taggedCode 0 n)
          (.fork t (taggedCode 0 (.fork id .leaf))))) \/
    (exists id y, Scalar.Unsigned 63 id y /\ e = freeCall id /\
      Holds Allocator.theory Allocator.stepSlot (args (natCode limit)
        (Allocator.heap h) (taggedCode 2 (.fork id .leaf)) (.fork t .leaf))) \/
    (exists a x, Scalar.Signed 63 a x /\ e = newCall a (Scalar.signedCode (-1)) /\
      t = Allocator.heap h) := by
  rw [adequate]
  change Run _ (single _) (.either (allocate limit) (.either (release limit) refused)) <-> _
  simp only [allocate, release, refused, fits, call, int, Run.test, Run.pair, Run.existsValue,
    Run.choice, Run.invoke, scalar, alloc, pack4, pack3, event, Services.tagTerm, Services.quote,
    Services.pair, Services.fork, Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq,
    and_assoc, exists_and_left, exists_eq_left', newCall, freeCall, taggedCode,
    args, Scalar.Signed, Scalar.Unsigned]
  simp only [<- exists_and_left, <- exists_and_right]
  apply or_congr
  . repeat' (apply exists_congr; intro)
    rw [and_left_comm, and_left_comm (a := e = _)]
  apply or_congr
  all_goals
    repeat' (apply exists_congr; intro)
  . rw [and_left_comm]
  . rw [<- and_assoc, and_comm]

theorem bounded (P : Data -> Prop) :
    (exists a x, Scalar.Unsigned 63 a x /\ P a) <->
      exists n, n < 2^63 /\ P (natCode n) := by
  constructor
  . intro h
    let .intro a (.intro x (.intro ok use)) := h
    let .intro n (.intro lt (.intro eq _)) := (Scalar.unsigned ..).mp ok
    subst a
    exact .intro n (.intro lt use)
  . intro h
    let .intro n (.intro lt use) := h
    exact .intro _ (.intro _ (.intro ((Scalar.unsigned ..).mpr
      (.intro n (.intro lt (.intro rfl rfl)))) use))

theorem positive (n : Nat) : (exists k, natCode n = .fork .leaf k) <-> 0 < n := by
  cases n <;> simp [natCode]

theorem action (h : Heap) (op : Allocator.Request) (r : Allocator.Reply) (t : Data) :
    Allocator.raw limit h op (.fork t (Allocator.reply r)) <->
    exists u, t = Allocator.heap u /\ Allocator.perform limit h op = some (u,r) := by
  rw [Allocator.step_exact]
  constructor
  . intro h
    let .intro u (.intro v (.intro act eq)) := h
    rw [Allocator.reply_inj (Data.fork.inj eq).2]
    exact .intro u (.intro (Data.fork.inj eq).1 act)
  . intro h
    let .intro u (.intro val act) := h
    exact .intro u (.intro r (.intro act (by rw [val]; rfl)))

theorem exact (h : Heap) (e t : Data) :
    Provable (theory limit) stepSlot (.fork (Allocator.heap h) (.fork e t)) <->
    (exists n, n < 2^63 /\ exists id, id < 2^63 /\
      e = newCall (.fork .leaf (natCode n)) (.fork .leaf (natCode id)) /\ 0 < n /\
      exists u, t = Allocator.heap u /\
        Allocator.perform limit h (.malloc n) = some (u,.address {id})) \/
    (exists id, id < 2^63 /\ e = freeCall (natCode id) /\
      exists u, t = Allocator.heap u /\ Allocator.perform limit h (.free {id}) = some (u,.done)) \/
    (exists a x, Scalar.Signed 63 a x /\ e = newCall a (Scalar.signedCode (-1)) /\
      t = Allocator.heap h) := by
  rw [peel]
  simp only [bounded, positive]
  simp only [<- action]
  rfl

end Gnosis.Libraries.Memory.Buffer
