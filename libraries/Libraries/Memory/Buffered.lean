import Libraries.Memory.Transfers

/-! Buffer effects of a sequential file client. Opening, closing and
reporting have checked signatures and preserve the entire buffer state.
Descriptor ownership is a separate protocol on the same calls. -/
namespace Gnosis.Libraries.Memory.Buffered
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (event pack3)

abbrev slots : Slots := [U] :: Transfers.slots
def stepSlot : Slot slots [U] := .here
def inject : Labels Transfers.slots slots := fun i => .there i

private def word {G : Scope} (a x : Expr G) : Body slots G :=
  .call (inject (Transfers.num Scalar.signedSlot)) (pack3 (.lit (natCode 31)) a x)

private def control (op : Nat) : Body slots [U] :=
  ruleFor q with s e a x b y =>
    .both (.equal q (pack3 s e s))
      (.both (word a x) (.both (word b y)
        (.equal e (.fork (event op (.fork (event 2 a) .leaf)) (event 2 b)))))

private def report : Body slots [U] :=
  ruleFor q with s e a x =>
    .both (.equal q (pack3 s e s))
      (.both (word a x) (.equal e (.fork (event 6 (.fork (event 2 a) .leaf)) (event 0 .leaf))))

def theory (limit : Nat) : Program slots where
  body := fun j => match j with
    | .here => .either (.call (inject Transfers.stepSlot) Services.v0)
        (.either (control 2) (.either (control 5) report))
    | .there i => ((Transfers.theory limit).body i).map inject

variable (limit : Nat)

private theorem imported (i : Slot Transfers.slots [U]) (d : Data) :
    Holds (theory limit) (inject i) d <-> Holds (Transfers.theory limit) i d := by
  rw [<- adequate, <- adequate]
  apply transport (f := @inject)
  intro K j
  rfl

def request (op : Nat) (i : Int32) :=
  taggedCode op (.fork (taggedCode 2 (Channel.descriptor i)) .leaf)

def call (op : Nat) (i r : Int32) := Data.fork (request op i) (taggedCode 2 (Channel.descriptor r))
def diagnostic (i : Int32) := Data.fork (request 6 i) (taggedCode 0 .leaf)

theorem exact (s e t : Data) :
    Provable (theory limit) stepSlot (.fork s (.fork e t)) <->
    Provable (Transfers.theory limit) Transfers.stepSlot (.fork s (.fork e t)) \/
      (t = s /\ ((exists i fd, e = call 2 i fd) \/ (exists fd r, e = call 5 fd r) \/
        (exists i, e = diagnostic i))) := by
  rw [adequate, adequate]
  change Run _ (single _) (.either (.call _ Services.v0)
    (.either (control 2) (.either (control 5) report))) <-> _
  simp only [Run.choice, Run.invoke, Run.pair, Run.test, Run.existsValue, control, report,
    word, imported, Transfers.scalar, Services.v0, pack3, event, Services.tagTerm, Services.quote,
    Services.pair, Services.fork, Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq,
    and_assoc, exists_and_left, exists_eq_left',
    call, diagnostic, request, taggedCode]
  have fd := Transfers.withFD
  unfold Scalar.Signed at fd
  simp only [fd, and_or_left]

end Gnosis.Libraries.Memory.Buffered
