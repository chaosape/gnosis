import Libraries.Memory.Channel

/-! Capacity is checked before input. Byte access and output must agree
with both the latest visible prefix and the allocation's actual bytes. -/
namespace Gnosis.Libraries.Memory.Channel.Access
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (pack3 pack4 event)

abbrev slots : Slots := [U] :: [U] :: Channel.slots
def capacity : Slot slots [U] := .here
def window : Slot slots [U] := .there .here
def inject : Labels Channel.slots slots := fun i => .there (.there i)
def memory : Labels Allocator.slots slots := fun i => inject (liftSlot (Buffer.memory i))

private def space : Body slots [U] :=
  ruleFor q with h i n old gone =>
    .both (.equal q (pack3 h i n))
      (.both (.call (memory Allocator.editSlot) (pack4 h i old (.fork .leaf gone)))
        (.call (inject spanSlot) (.fork n old)))

private def slice (limit : Nat) : Body slots [U] :=
  ruleFor q with h log i off n out shown =>
    .both (.equal q (pack3 (.fork h log) (.fork i off) (.fork n out)))
      (.both (.call (inject latestSlot) (pack3 i log shown))
        (.both (.call (memory Allocator.fetchSlot) (pack4 shown off n out))
          (.call (memory Allocator.stepSlot) (pack4 (.lit (natCode limit)) h
            (event 4 (.fork (.fork i off) n)) (.fork h (event 1 out))))))

def theory (limit : Nat) : Program slots where
  body := fun j => match j with
    | .here => space
    | .there .here => slice limit
    | .there (.there i) => ((Channel.theory limit).body i).map inject

variable (limit : Nat)

theorem imported (i : Slot Channel.slots [U]) (d : Data) :
    Holds (theory limit) (inject i) d <-> Holds (Channel.theory limit) i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @inject)
  intro K j
  cases j <;> repeat' first | rfl | (rename_i i; cases i)

theorem allocator (i : Slot Allocator.slots [U]) (d : Data) :
    Holds (theory limit) (memory i) d <-> Holds Allocator.theory i d := by
  rw [memory, imported, Channel.imported, Buffer.alloc]

def Room (h i n : Data) := Holds (theory limit) capacity (.fork h (.fork i n))
def Window (s i off n out : Data) :=
  Holds (theory limit) window (.fork s (.fork (.fork i off) (.fork n out)))

local macro "peelAccess" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.invoke, allocator, imported,
    pack3, pack4, event, Services.tagTerm, Services.quote, Services.pair, Services.fork,
    Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq, and_assoc,
    exists_and_left, exists_eq_left, exists_eq_left', true_and, and_true])

theorem room (h : Heap) (i n : Nat) :
    Room limit (Allocator.heap h) (natCode i) (natCode n) <->
      exists old, lookup h i = some old /\ n <= old.length := by
  have edit (old gone : Data) : Holds Allocator.theory Allocator.editSlot
      (.fork (Allocator.heap h) (.fork (natCode i) (.fork old (.fork .leaf gone)))) <->
      exists xs, lookup h i = some xs /\ old = encode xs /\
        gone = Allocator.heap (h.set (i-1) none) :=
    Allocator.edit_exact h i old none gone
  change Run _ (single _) space <-> _
  unfold space
  peelAccess
  simp only [edit]
  constructor
  . intro h
    let .intro old (.intro gone (.intro used ok)) := h
    let .intro xs (.intro live (.intro val _)) := used
    subst old
    exact .intro xs (.intro live ((span ..).mp ok))
  . intro h
    let .intro xs (.intro live ok) := h
    exact .intro _ (.intro _ (.intro (.intro xs (.intro live (.intro rfl rfl))) ((span ..).mpr ok)))

private theorem readRow (h : Heap) (a : Address) (n : Nat) (out : Data) :
    Allocator.raw limit h (.read a n) (.fork (Allocator.heap h) (taggedCode 1 out)) <->
    exists bs, read h a n = some bs /\ out = Allocator.payload bs := by
  rw [Allocator.step_exact]
  constructor
  . intro h
    let .intro u (.intro r (.intro run eq)) := h
    let .intro bs (.intro hit same) := Option.map_eq_some_iff.mp run
    cases same
    exact .intro bs (.intro hit (Data.fork.inj (Data.fork.inj eq).2).2)
  . intro h
    let .intro bs (.intro hit val) := h
    subst out
    exact .intro _ (.intro (.bytes bs) (.intro (by simp [Allocator.perform, hit]) rfl))

private theorem fetch (bs : List UInt8) (off n : Nat) (out : Data) :
    Holds Allocator.theory Allocator.fetchSlot (args (data bs) (natCode off) (natCode n) out) <->
      off + n <= bs.length /\ out = Allocator.payload ((bs.drop off).take n) := by
  rw [data, Allocator.fetch_exact]
  have eq : (initialized bs).length = bs.length := List.length_map _
  have part : ((initialized bs).drop off).take n = initialized ((bs.drop off).take n) := by
    simp [initialized]
  simp only [readBytes, eq, part]
  split
  . rw [(unpack_iff _ _).mpr rfl]
    simp_all
  . rename_i bad
    simp [bad]

def Slice (s : State) (i off n : Nat) (bs : List UInt8) :=
  off + n <= (view i s.history).length /\
    bs = ((view i s.history).drop off).take n /\ read s.heap {id := i, offset := off} n = some bs

theorem window_iff (s : State) (i off n : Nat) (out : Data) :
    Window limit (code s) (natCode i) (natCode off) (natCode n) out <->
    exists bs, Slice s i off n bs /\ out = Allocator.payload bs := by
  have shape : Window limit (code s) (natCode i) (natCode off) (natCode n) out <->
      exists shown, Latest limit (natCode i) (log s.history) shown /\
        Holds Allocator.theory Allocator.fetchSlot (args shown (natCode off) (natCode n) out) /\
        Allocator.raw limit s.heap (.read {id := i, offset := off} n)
          (.fork (Allocator.heap s.heap) (taggedCode 1 out)) := by
    change Run _ (single _) (slice limit) <-> _
    unfold slice code Latest Allocator.raw Allocator.request Allocator.address args taggedCode
    peelAccess
  simp only [shape, latest, exists_eq_left, fetch, readRow]
  constructor
  . intro h
    let .intro (.intro bound val) (.intro bs (.intro hit eq)) := h
    exact .intro bs (.intro (.intro bound (.intro (Allocator.payload_inj (eq.symm.trans val)) hit)) eq)
  . intro h
    let .intro bs (.intro (.intro bound (.intro val hit)) eq) := h
    exact .intro (.intro bound (by rw [eq, val])) (.intro bs (.intro hit eq))

end Gnosis.Libraries.Memory.Channel.Access
