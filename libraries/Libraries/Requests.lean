import Libraries.Scalar
import Libraries.Api.Adequacy

/-! A pending service request has no supplied reply. To enable it the SL
theory must exhibit a well-formed result and a successor in the same step.
Only the three return types of the current stream ABI are supported. -/
namespace Gnosis.Libraries.Requests
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots
open Services (pack3 event)

variable {R : Slots}

abbrev slots (R : Slots) : Slots := [U] :: (Scalar.slots ++ R)
def enabled : Slot (slots R) [U] := .here
def inject : Labels (Scalar.slots ++ R) (slots R) := fun i => .there i
def numbers : Labels Scalar.slots (slots R) := fun i => inject (left R i)
def service : Labels R (slots R) := fun i => inject (right Scalar.slots i)

private def signed (i : Slot R [U]) (tag width : Nat) : Body (slots R) [U] :=
  ruleFor q with s a x w t =>
    .both (.equal q (pack3 (.lit (tagCode tag)) s a))
      (.both (.call (numbers Scalar.signedSlot) (pack3 (.lit (natCode width)) x w))
        (.call (service i) (pack3 s (.fork a (event tag x)) t)))

private def body (i : Slot R [U]) : Body (slots R) [U] :=
  .either (ruleFor q with s a t =>
    .both (.equal q (pack3 .leaf s a))
      (.call (service i) (pack3 s (.fork a (event 0 .leaf)) t)))
    (.either (signed i 2 31) (signed i 3 63))

variable (p : Program R) (i : Slot R [U])
def theory : Program (slots R) where
  body := fun j => match j with
    | .here => body i
    | .there k => ((Scalar.theory.link p).body k).map inject

def query (tag : Nat) (s a : Data) := Data.fork (tagCode tag) (.fork s a)

private theorem imported (j : Slot (Scalar.slots ++ R) [U]) (d : Data) :
    Provable (theory p i) (inject j) d <-> Provable (Scalar.theory.link p) j d := by
  apply transport (f := @inject R)
  intro K k
  rfl

private theorem scalar (j : Slot Scalar.slots [U]) (d : Data) :
    Holds (theory p i) (numbers j) d <-> Holds Scalar.theory j d := by
  rw [<- adequate, <- adequate, numbers, imported, linkLeft]

private theorem step (d : Data) :
    Holds (theory p i) (service i) d <-> Provable p i d := by
  rw [<- adequate, service, imported, linkRight]

local macro "unpackRequest" : tactic => `(tactic|
  (rw [adequate]
   change Run _ (single _) (body _) <-> _
   unfold body signed query
   simp only [Run.choice, Run.test, Run.pair, Run.existsValue, Run.invoke, scalar, step,
     pack3, event, Services.tagTerm, Services.quote, Services.pair, Services.fork, Services.v0,
     Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq, tagCode, and_assoc,
     exists_and_left, exists_eq_left, exists_eq_left', true_and, and_true, false_and,
     and_false, false_or, or_false, true_or, or_true]))

theorem unit (s a : Data) :
    Provable (theory p i) enabled (query 0 s a) <->
      exists t, Provable p i (.fork s (.fork (.fork a (taggedCode 0 .leaf)) t)) := by
  unpackRequest
  <;> simp [taggedCode, tagCode]

theorem i32 (s a : Data) :
    Provable (theory p i) enabled (query 2 s a) <->
      exists x w, Scalar.Signed 31 x w /\
        exists t, Provable p i (.fork s (.fork (.fork a (taggedCode 2 x)) t)) := by
  unfold Scalar.Signed
  unpackRequest
  <;> simp [taggedCode, tagCode]

theorem i64 (s a : Data) :
    Provable (theory p i) enabled (query 3 s a) <->
      exists x w, Scalar.Signed 63 x w /\
        exists t, Provable p i (.fork s (.fork (.fork a (taggedCode 3 x)) t)) := by
  unfold Scalar.Signed
  unpackRequest
  <;> simp [taggedCode, tagCode]

end Gnosis.Libraries.Requests
