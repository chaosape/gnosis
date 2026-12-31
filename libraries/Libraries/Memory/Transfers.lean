import Libraries.Memory.ChannelAccess

/-! Link buffer lifetime, input, byte observation and output in one
positive SL family. Event witnesses and intermediate states are bound
in SL. Only a legal request can reach an I/O result clause. -/
namespace Gnosis.Libraries.Memory.Transfers
open Api Object Channel
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 pack4)

abbrev slots : Slots := [U] :: Access.slots
def stepSlot : Slot slots [U] := .here
def inject : Labels Access.slots slots := fun i => .there i
def chan : Labels Channel.slots slots := fun i => inject (Access.inject i)
def buf : Labels Buffer.slots slots := fun i => chan (liftSlot i)
def num : Labels Scalar.slots slots := fun i => buf (Buffer.numbers i)
def mem : Labels Allocator.slots slots := fun i => buf (Buffer.memory i)

variable {G : Scope}
private def word (a x : Expr G) : Body slots G :=
  .call (num Scalar.unsignedSlot) (pack3 (.lit (natCode 63)) a x)

private def fdCheck (fd x : Expr G) : Body slots G :=
  .call (num Scalar.signedSlot) (pack3 (.lit (natCode 31)) fd x)

private def signed (x : Expr G) := event 3 (.fork .leaf x)
private def result (e op k : Expr G) : Body slots G :=
  .either (.equal e (.fork op (signed k)))
    (.both (.equal k .leaf) (.equal e (.fork op (.lit (taggedCode 3 (Scalar.signedCode (-1)))))))

private def range (s i off n out : Expr G) : Body slots G :=
  .call (inject Access.window) (pack3 s (.fork i off) (.fork n out))

private def lifetime : Body slots [U] :=
  ruleFor q with h es e t =>
    .both (.equal q (pack3 (.fork h es) e (.fork t es)))
      (.call (buf Buffer.stepSlot) (pack3 h e t))

private def receive (limit : Nat) : Body slots [U] :=
  ruleFor q with h es e t fd x i y n z k bs u pred =>
    .both (.equal q (pack3 (.fork h es) e t))
      (.both (fdCheck fd x) (.both (word i y) (.both (word n z)
        (.both (.call (chan chunkSlot) (.fork k bs))
          (.both (.equal n (.fork .leaf pred))
            (.both (.call (inject Access.capacity) (pack3 h i n))
              (.both (.call (num Scalar.orderSlot) (.fork k n))
                (.both (result e (event 3 (pack4 (event 2 fd) (signed i) (signed n) .leaf)) k)
                  (.both (.equal t (.fork u (.fork (event 0 (pack3 fd i bs)) es)))
                    (.call (mem Allocator.stepSlot) (pack4 (.lit (natCode limit)) h
                      (event 5 (.fork (.fork i .leaf) bs)) (.fork u .leaf))))))))))))

private def byte : Body slots [U] :=
  ruleFor q with s e i x off y b =>
    .both (.equal q (pack3 s e s))
      (.both (word i x) (.both (word off y)
        (.both (range s i off (.fork .leaf .leaf) (.fork b .leaf))
          (.equal e (.fork (event 7 (pack3 (signed i) (signed off) .leaf)) (signed b))))))

private def send : Body slots [U] :=
  ruleFor q with h es e t fd x i y off z n w k v all part pred =>
    .both (.equal q (pack3 (.fork h es) e t))
      (.both (fdCheck fd x) (.both (word i y) (.both (word off z) (.both (word n w)
        (.both (word k v) (.both (.equal n (.fork .leaf pred))
          (.both (.call (num Scalar.orderSlot) (.fork k n))
            (.both (result e (event 4 (.fork (event 2 fd)
              (pack4 (signed i) (signed off) (signed n) .leaf))) k)
              (.both (range (.fork h es) i off n all)
                (.both (range (.fork h es) i off k part)
                  (.equal t (.fork h (.fork (event 1 (pack3 fd i part)) es)))))))))))))

def theory (limit : Nat) : Program slots where
  body := fun j => match j with
    | .here => .either lifetime (.either (receive limit) (.either byte send))
    | .there i => ((Access.theory limit).body i).map inject

variable (limit : Nat)

private theorem imported (i : Slot Access.slots [U]) (d : Data) :
    Holds (theory limit) (inject i) d <-> Holds (Access.theory limit) i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @inject)
  intro K j
  rfl

private theorem fromChannel (i : Slot Channel.slots [U]) (d : Data) :
    Holds (theory limit) (chan i) d <-> Holds (Channel.theory limit) i d := by
  rw [chan, imported, Access.imported]

private theorem fromBuffer (i : Slot Buffer.slots [U]) (d : Data) :
    Holds (theory limit) (buf i) d <-> Holds (Buffer.theory limit) i d := by
  rw [buf, fromChannel, Channel.imported]

theorem scalar (i : Slot Scalar.slots [U]) (d : Data) :
    Holds (theory limit) (num i) d <-> Holds Scalar.theory i d := by
  rw [num, fromBuffer, Buffer.scalar]

private theorem allocator (i : Slot Allocator.slots [U]) (d : Data) :
    Holds (theory limit) (mem i) d <-> Holds Allocator.theory i d := by
  rw [mem, fromBuffer, Buffer.alloc]

def Outcome (e op k : Data) :=
  e = .fork op (taggedCode 3 (.fork .leaf k)) \/
    (k = .leaf /\ e = .fork op (taggedCode 3 (Scalar.signedCode (-1))))

def arg (n : Data) := taggedCode 3 (.fork .leaf n)
def receiveOp (fd i n : Data) :=
  taggedCode 3 (.fork (taggedCode 2 fd) (.fork (arg i) (.fork (arg n) .leaf)))
def byteCall (i off b : Data) :=
  Data.fork (taggedCode 7 (.fork (arg i) (.fork (arg off) .leaf))) (arg b)
def sendOp (fd i off n : Data) :=
  taggedCode 4 (.fork (taggedCode 2 fd) (.fork (arg i) (.fork (arg off) (.fork (arg n) .leaf))))

local macro "peelTransfer" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
    scalar, allocator, fromChannel, fromBuffer, imported,
    range, word, fdCheck, signed, result, pack3, pack4, event, Services.tagTerm, Services.quote,
    Services.pair, Services.fork, Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', true_and, and_true])

private def Check (s : State) (e t : Data) (b : Body slots [U]) :=
  Run (theory limit) (single (.fork (code s) (.fork e t))) b

variable (s : State) (e t : Data)

private theorem life :
    Check limit s e t lifetime <->
    exists u, t = .fork u (log s.history) /\
      Provable (Buffer.theory limit) Buffer.stepSlot (.fork (Allocator.heap s.heap) (.fork e u)) := by
  simp only [adequate]
  unfold Check lifetime code
  peelTransfer

private theorem byteRow :
    Check limit s e t byte <->
    t = code s /\ exists i x, Scalar.Unsigned 63 i x /\
    exists off y, Scalar.Unsigned 63 off y /\ exists b,
      Access.Window limit (code s) i off (natCode 1) (.fork b .leaf) /\ e = byteCall i off b := by
  unfold Check byte Scalar.Unsigned Access.Window byteCall arg taggedCode
  rw [show natCode 1 = .fork .leaf .leaf from rfl]
  peelTransfer

private theorem receiveRow :
    Check limit s e t (receive limit) <->
    exists fd x, Scalar.Signed 31 fd x /\ exists i y, Scalar.Unsigned 63 i y /\
    exists n z, Scalar.Unsigned 63 n z /\ exists k bs, Chunk limit k bs /\
      (exists pred, n = .fork .leaf pred) /\ Access.Room limit (Allocator.heap s.heap) i n /\
      Scalar.Le k n /\ Outcome e (receiveOp fd i n) k /\
      exists u, t = .fork u (.fork (taggedCode 0 (.fork fd (.fork i bs))) (log s.history)) /\
        Holds Allocator.theory Allocator.stepSlot
          (args (natCode limit) (Allocator.heap s.heap) (taggedCode 5 (.fork (.fork i .leaf) bs))
            (.fork u .leaf)) := by
  unfold Check receive code Chunk Access.Room Scalar.Signed Scalar.Unsigned Scalar.Le
    Outcome receiveOp arg taggedCode args
  peelTransfer
  simp only [exists_and_right, exists_and_left, taggedCode]

private theorem sendRow :
    Check limit s e t send <->
    exists fd x, Scalar.Signed 31 fd x /\ exists i y, Scalar.Unsigned 63 i y /\
    exists off z, Scalar.Unsigned 63 off z /\ exists n w, Scalar.Unsigned 63 n w /\
    exists k v, Scalar.Unsigned 63 k v /\ (exists pred, n = .fork .leaf pred) /\
      Scalar.Le k n /\ Outcome e (sendOp fd i off n) k /\
      (exists all, Access.Window limit (code s) i off n all) /\
      exists part, Access.Window limit (code s) i off k part /\
        t = .fork (Allocator.heap s.heap)
          (.fork (taggedCode 1 (.fork fd (.fork i part))) (log s.history)) := by
  unfold Check send code Scalar.Signed Scalar.Unsigned Scalar.Le Access.Window
    Outcome sendOp arg taggedCode
  peelTransfer
  simp only [exists_and_right, exists_and_left, taggedCode]

theorem withFD (P : Data -> Prop) :
    (exists a x, Scalar.Signed 31 a x /\ P a) <-> exists fd, P (descriptor fd) := by
  constructor
  . intro h
    let .intro a (.intro x (.intro ok use)) := h
    let .intro i (.intro lo (.intro hi (.intro val _))) := (Scalar.signed ..).mp ok
    rw [val, <- Int32.toInt_ofInt_of_le lo hi] at use
    exact .intro (Int32.ofInt i) use
  . intro h
    let .intro fd use := h
    exact .intro _ (.intro _ (.intro ((Scalar.signed ..).mpr (.intro fd.toInt
      (.intro fd.le_toInt (.intro fd.toInt_lt (.intro rfl rfl))))) use))

private theorem withChunk (P : Data -> Data -> Prop) :
    (exists k bs, Chunk limit k bs /\ P k bs) <->
      exists bs, P (natCode bs.length) (data bs) := by
  constructor
  . intro h
    let .intro k (.intro raw (.intro ok use)) := h
    let .intro bs (.intro len val) := (chunk ..).mp ok
    rw [len, val] at use
    exact .intro bs use
  . intro h
    let .intro bs use := h
    exact .intro _ (.intro _ (.intro ((chunk ..).mpr (.intro bs (.intro rfl rfl))) use))

private theorem store (i : Nat) (bs : List UInt8) (u : Data) :
    Holds Allocator.theory Allocator.stepSlot
      (args (natCode limit) (Allocator.heap s.heap)
        (taggedCode 5 (.fork (.fork (natCode i) .leaf) (data bs))) (.fork u .leaf)) <->
    exists h, u = Allocator.heap h /\ write s.heap {id := i} bs = some h := by
  apply (Buffer.action limit s.heap (.write {id := i} bs) .done u).trans
  simp [Allocator.perform]

def Incoming :=
  exists fd i, i < 2^63 /\ exists n, n < 2^63 /\ exists bs : List UInt8,
    0 < n /\ (exists old, lookup s.heap i = some old /\ n <= old.length) /\ bs.length <= n /\
    Outcome e (receiveOp (descriptor fd) (natCode i) (natCode n)) (natCode bs.length) /\
    exists h, t = code {heap := h, history := .received fd i bs :: s.history} /\
      write s.heap {id := i} bs = some h

private theorem receive_iff : Check limit s e t (receive limit) <-> Incoming s e t := by
  simp only [receiveRow, withFD, Buffer.bounded, withChunk, Buffer.positive, Access.room, Scalar.le,
    store, Incoming]
  have pack (v : Data) (P : Heap -> Prop) :
      (exists u, t = .fork u v /\ exists h, u = Allocator.heap h /\ P h) <->
      exists h, t = .fork (Allocator.heap h) v /\ P h := by
    constructor
    . intro h
      let .intro u (.intro eq (.intro heap (.intro val hit))) := h
      subst u
      exact .intro _ (.intro eq hit)
    . intro h
      let .intro heap (.intro eq hit) := h
      exact .intro _ (.intro eq (.intro _ (.intro rfl hit)))
  simp only [pack]
  rfl

def Observe :=
  t = code s /\ exists i, i < 2^63 /\ exists off, off < 2^63 /\
    exists b : UInt8, Access.Slice s i off 1 [b] /\
      e = byteCall (natCode i) (natCode off) (natCode b.toNat)

private theorem byte_iff : Check limit s e t byte <-> Observe s e t := by
  simp only [byteRow, Buffer.bounded, Access.window_iff, Observe]
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  apply exists_congr
  intro off
  apply and_congr_right
  intro _
  constructor
  . intro h
    let .intro b (.intro (.intro bs (.intro hit eq)) val) := h
    have len := (read_safe hit.2.2).1
    cases bs with
    | nil => cases len
    | cons first rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj len)
      subst rest
      have same : b = natCode first.toNat := (Data.fork.inj eq).1
      subst b
      exact .intro first (.intro hit val)
  . intro h
    let .intro b (.intro hit eq) := h
    exact .intro _ (.intro (.intro [b] (.intro hit rfl)) eq)

def Outgoing :=
  exists fd i, i < 2^63 /\ exists off, off < 2^63 /\ exists n, n < 2^63 /\
    exists k, k < 2^63 /\ 0 < n /\ k <= n /\
      Outcome e (sendOp (descriptor fd) (natCode i) (natCode off) (natCode n)) (natCode k) /\
      (exists all, Access.Slice s i off n all) /\
      exists part, Access.Slice s i off k part /\
        t = code {s with history := .accepted fd i part :: s.history}

private theorem send_iff : Check limit s e t send <-> Outgoing s e t := by
  simp only [sendRow, withFD, Buffer.bounded, Buffer.positive, Scalar.le, Outgoing]
  have full (i off n : Nat) :
      (exists out, Access.Window limit (code s) (natCode i) (natCode off) (natCode n) out) <->
      exists bs, Access.Slice s i off n bs := by
    constructor
    . intro h
      let .intro out ok := h
      let .intro bs (.intro hit _) := (Access.window_iff ..).mp ok
      exact .intro bs hit
    . intro h
      let .intro bs hit := h
      exact .intro _ ((Access.window_iff ..).mpr (.intro bs (.intro hit rfl)))
  have part (i off k : Nat) (P : Data -> Prop) :
      (exists out, Access.Window limit (code s) (natCode i) (natCode off) (natCode k) out /\
        P out) <-> exists bs, Access.Slice s i off k bs /\ P (Allocator.payload bs) := by
    constructor
    . intro h
      let .intro out (.intro ok use) := h
      let .intro bs (.intro hit eq) := (Access.window_iff ..).mp ok
      subst out
      exact .intro bs (.intro hit use)
    . intro h
      let .intro bs (.intro hit use) := h
      exact .intro _ (.intro ((Access.window_iff ..).mpr (.intro bs (.intro hit rfl))) use)
  simp only [full, part]
  rfl

theorem exact :
    Provable (theory limit) stepSlot (.fork (code s) (.fork e t)) <->
    (exists u, t = .fork u (log s.history) /\
      Provable (Buffer.theory limit) Buffer.stepSlot (.fork (Allocator.heap s.heap) (.fork e u))) \/
    Incoming s e t \/ Observe s e t \/ Outgoing s e t := by
  rw [adequate, <- life, <- receive_iff limit, <- byte_iff limit, <- send_iff limit]
  change Run _ (single _) (.either lifetime (.either (receive limit) (.either byte send))) <-> _
  simp only [Run.choice, Check]

end Gnosis.Libraries.Memory.Transfers
