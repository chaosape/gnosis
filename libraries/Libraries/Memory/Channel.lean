import Libraries.Memory.Buffer

/-! A stream buffer owns ordinary bytes. The most recent read on its
handle determines the visible prefix, including an empty prefix at EOF
or on a failed I/O attempt. Transfer records are stored newest first.
The source call list supplies the distinct request counts and statuses. -/
namespace Gnosis.Libraries.Memory.Channel
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3 pack4 vector)

inductive Event where
  | received (fd : Int32) (id : Nat) (bytes : List UInt8)
  | accepted (fd : Int32) (id : Nat) (bytes : List UInt8)

structure State where
  heap : Heap := []
  history : List Event := []

def view (id : Nat) : List Event -> List UInt8
  | [] => []
  | .received _ j bs :: es => if id = j then bs else view id es
  | .accepted _ _ _ :: es => view id es

def data (bs : List UInt8) := encode (initialized bs)
def descriptor (fd : Int32) := Scalar.signedCode fd.toInt
def record : Event -> Data
  | .received fd i bs => taggedCode 0 (.fork (descriptor fd) (.fork (natCode i) (data bs)))
  | .accepted fd i bs => taggedCode 1 (.fork (descriptor fd) (.fork (natCode i) (Allocator.payload bs)))
def log (es : List Event) := vector record es
def code (s : State) := Data.fork (Allocator.heap s.heap) (log s.history)

theorem data_inj {xs ys : List UInt8} (h : data xs = data ys) : xs = ys := by
  have eq := encodeInjective h
  have both := congrArg unpack eq
  have a := (unpack_iff (initialized xs) xs).mpr rfl
  have b := (unpack_iff (initialized ys) ys).mpr rfl
  rw [a, b] at both
  exact Option.some.inj both

private theorem descriptor_inj {i j : Int32} (h : descriptor i = descriptor j) : i = j := by
  apply Int32.toInt_inj.mp
  unfold descriptor Scalar.signedCode at h
  have same := Scalar.code_inj (Data.fork.inj h).2
  have sign := (Data.fork.inj h).1
  split at sign <;> split at sign <;> first | contradiction | omega

private theorem record_inj {e f : Event} (h : record e = record f) : e = f := by
  cases e <;> cases f <;> simp [record, taggedCode, tagCode] at h
  . rw [descriptor_inj h.1, Scalar.code_inj h.2.1, data_inj h.2.2]
  . rw [descriptor_inj h.1, Scalar.code_inj h.2.1, Allocator.payload_inj h.2.2]

theorem code_inj {s t : State} (h : code s = code t) : s = t := by
  have inj {xs ys : List Event} (eq : log xs = log ys) : xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | cases eq
    | cons x xs ih =>
      cases ys with
      | nil => cases eq
      | cons y ys =>
        simp only [log, vector, Data.fork.injEq] at eq
        rw [record_inj eq.1, ih eq.2]
  cases s; cases t
  simp only [code, Data.fork.injEq] at h
  rw [Allocator.heap_inj h.1, inj h.2]

abbrev slots : Slots := [U] :: [U] :: [U] :: Buffer.slots
def chunkSlot : Slot slots [U] := .here
def spanSlot : Slot slots [U] := .there .here
def latestSlot : Slot slots [U] := .there (.there .here)
def liftSlot : Labels Buffer.slots slots := fun i => .there (.there (.there i))

private def chunkBody : Body slots [U] :=
  .either (.equal Services.v0 (.fork .leaf .leaf))
    (ruleFor q with a bits n tail =>
      .both (.equal q (.fork (.fork .leaf n) (.fork (.fork .leaf a) tail)))
        (.both (.call (liftSlot (Buffer.numbers Scalar.unsignedSlot))
          (pack3 (.lit (natCode 8)) a bits)) (.call chunkSlot (.fork n tail))))

private def spanBody : Body slots [U] :=
  .either (ruleFor q with xs => .equal q (.fork .leaf xs))
    (ruleFor q with n x xs =>
      .both (.equal q (.fork (.fork .leaf n) (.fork x xs))) (.call spanSlot (.fork n xs)))

private def less {G : Scope} (a b : Expr G) : Body slots G :=
  .call (liftSlot (Buffer.numbers Scalar.orderSlot)) (.fork (.fork .leaf a) b)

private def latestBody : Body slots [U] :=
  .either (ruleFor q with i => .equal q (pack3 i .leaf .leaf))
    (.either (ruleFor q with i fd j bs es out =>
      .both (.equal q (pack3 i (.fork (event 0 (pack3 fd j bs)) es) out))
        (.either (.both (.equal i j) (.equal out bs))
          (.both (.either (less i j) (less j i)) (.call latestSlot (pack3 i es out)))))
    (ruleFor q with i send es out =>
      .both (.equal q (pack3 i (.fork (event 1 send) es) out))
        (.call latestSlot (pack3 i es out))))

def theory (limit : Nat) : Program slots where
  body := fun j => match j with
    | .here => chunkBody
    | .there .here => spanBody
    | .there (.there .here) => latestBody
    | .there (.there (.there i)) => ((Buffer.theory limit).body i).map liftSlot

variable (limit : Nat)

theorem imported (i : Slot Buffer.slots [U]) (d : Data) :
    Holds (theory limit) (liftSlot i) d <-> Holds (Buffer.theory limit) i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @liftSlot)
  intro K j
  cases j <;> repeat' first | rfl | (rename_i i; cases i)

def Chunk (n xs : Data) := Holds (theory limit) chunkSlot (.fork n xs)
def Span (n xs : Data) := Holds (theory limit) spanSlot (.fork n xs)
def Latest (i es out : Data) := Holds (theory limit) latestSlot (.fork i (.fork es out))

local macro "peelChannel" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.choice, Run.existsValue, Run.invoke, imported, Buffer.scalar,
    pack3, Services.v0, event, Services.tagTerm, Services.quote, Services.pair, Services.fork,
    Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq, and_assoc,
    exists_and_left, exists_eq_left, exists_eq_left', true_and, and_true,
    false_and, and_false, false_or, or_false, true_or, or_true])

theorem span (n : Nat) (xs : Bytes) :
    Span limit (natCode n) (encode xs) <-> n <= xs.length := by
  induction n generalizing xs with
  | zero =>
    change Run _ (single _) spanBody <-> _
    unfold spanBody
    simp only [natCode]
    peelChannel
    simp
  | succ n ih =>
    cases xs <;> change Run _ (single _) spanBody <-> _
    all_goals unfold spanBody; simp only [natCode, encode, vector]; peelChannel
    . simp
    . simpa [Span, encode] using ih _

private theorem byte (a : Data) :
    (exists x, Scalar.Unsigned 8 a x) <-> exists b : UInt8, a = natCode b.toNat := by
  constructor
  . intro h
    let .intro x ok := h
    let .intro n (.intro lt (.intro val _)) := (Scalar.unsigned ..).mp ok
    exact .intro (UInt8.ofNatLT n lt) val
  . intro h
    let .intro b eq := h
    exact .intro _ ((Scalar.unsigned ..).mpr (.intro b.toNat (.intro b.toNat_lt (.intro eq rfl))))

private theorem chunkStep (n xs : Data) :
    Chunk limit n xs <-> (n = .leaf /\ xs = .leaf) \/
      exists b : UInt8, exists k tail, n = .fork .leaf k /\
        xs = .fork (.fork .leaf (natCode b.toNat)) tail /\ Chunk limit k tail := by
  change Run _ (single _) chunkBody <-> _
  unfold chunkBody Chunk
  peelChannel
  have valid := byte
  unfold Scalar.Unsigned at valid
  simp only [<- exists_and_left]
  apply or_congr_right
  constructor
  . intro h
    let .intro a (.intro w (.intro k (.intro tail (.intro eq (.intro val (.intro ok run)))))) := h
    let .intro b same := (valid a).mp (.intro w ok)
    subst a
    exact .intro b (.intro k (.intro tail (.intro eq (.intro val run))))
  . intro h
    let .intro b (.intro k (.intro tail (.intro eq (.intro val run)))) := h
    let .intro w ok := (valid _).mpr (.intro b rfl)
    exact .intro _ (.intro w (.intro k (.intro tail (.intro eq (.intro val (.intro ok run))))))

theorem chunk (n xs : Data) :
    Chunk limit n xs <-> exists bs, n = natCode bs.length /\ xs = data bs := by
  constructor
  . induction xs generalizing n with
    | leaf =>
      rw [chunkStep]
      intro h
      rcases h with done | more
      . exact .intro [] (.intro done.1 rfl)
      . let .intro b (.intro k (.intro tail (.intro _ (.intro eq _)))) := more
        cases eq
    | fork x xs _ ih =>
      rw [chunkStep]
      intro h
      rcases h with done | more
      . cases done.2
      . let .intro b (.intro k (.intro tail (.intro size (.intro eq ok)))) := more
        cases eq
        let .intro bs (.intro len val) := ih k ok
        exact .intro (b :: bs) (.intro (by rw [size, len]; rfl) (by rw [val]; rfl))
  . intro h
    let .intro bs (.intro size val) := h
    clear h
    subst n xs
    induction bs with
    | nil => exact (chunkStep ..).mpr (.inl (.intro rfl rfl))
    | cons b bs ih => exact (chunkStep ..).mpr (.inr
        (.intro b (.intro _ (.intro _ (.intro rfl (.intro rfl ih))))))

theorem latest (i : Nat) (es : List Event) (out : Data) :
    Latest limit (natCode i) (log es) out <-> out = data (view i es) := by
  induction es with
  | nil =>
    change Run _ (single _) latestBody <-> _
    unfold latestBody less
    simp only [log, vector]
    peelChannel
    simp
    rfl
  | cons e es ih =>
    unfold Latest log at ih
    cases e <;> change Run _ (single _) latestBody <-> _
    all_goals
      unfold latestBody less
      simp only [log, vector, record, taggedCode, tagCode]
      peelChannel
    . rename_i fd j bs
      have lt (x y : Nat) : Holds Scalar.theory Scalar.orderSlot
          (.fork (.fork .leaf (natCode x)) (natCode y)) <-> x+1 <= y := Scalar.le (x+1) y
      have eq : natCode i = natCode j <-> i = j := .intro Scalar.code_inj (congrArg _)
      by_cases same : i = j
      . simp [same, lt, view, tagCode, show Not (j+1 <= j) by omega]
      . simp [eq, same, lt, view, tagCode, ih, show i+1 <= j \/ j+1 <= i by omega]
    . simpa [tagCode, view] using ih

end Gnosis.Libraries.Memory.Channel
