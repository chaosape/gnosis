import Libraries.Memory.Trace

namespace Gnosis.Libraries.Memory

namespace Output

open Api Object Allocator
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 pack3 pack4 triple)

abbrev components := Allocator.slots ++ Services.relations
abbrev relations : Api.Slots := [U] :: components
def joined := Allocator.theory.link Services.program
def liftSlot : Labels components relations := fun i => .there i
def sendSlot : Slot relations [U] := .here

/-- An output request carries an address and length. A single hidden
sequence v0 must answer the memory query and supply the stream event.
The same memory table occurs on both sides of the read. -/
def sendBody : Body relations [U] := hide 8
  (.both (.equal v8 (pack4 v7 v6 v5 (pack4 v4 v3 v2 v1)))
    (.both
      (.call (liftSlot (Slots.left Services.relations Allocator.stepSlot))
        (pack4 v7 v6 (Services.event 4 (.fork v5 v4)) (.fork v6 (Services.event 1 v0))))
      (.call (liftSlot (Slots.right Allocator.slots Services.writeStepSlot))
        (pack3 v3 (Services.event 9 (.fork v0 v2)) v1))))

def theory : Api.Program relations where
  body := fun {G} i => match G, i with
    | _, .here => sendBody
    | _, .there j => (joined.body j).map liftSlot

theorem includesComponents : Api.Preserves joined theory liftSlot := fun _ => rfl

def packet (limit h p n s ret t : Data) := args limit h p (args n s ret t)

private theorem send_rule (limit h p n s ret t : Data) :
    Api.Provable theory sendSlot (packet limit h p n s ret t) <->
      exists bs,
        Api.Provable Allocator.theory Allocator.stepSlot
          (args limit h (taggedCode 4 (.fork p n)) (.fork h (taggedCode 1 bs))) /\
        Api.Provable Services.program Services.writeStepSlot
          (triple s (taggedCode 9 (.fork bs ret)) t) := by
  have mem (d : Data) :
      Holds theory (liftSlot (Slots.left Services.relations Allocator.stepSlot)) d <->
        Api.Provable Allocator.theory Allocator.stepSlot d := by
    rw [<- adequate, transport includesComponents]
    exact linkLeft _ _ _ _
  have svc (d : Data) :
      Holds theory (liftSlot (Slots.right Allocator.slots Services.writeStepSlot)) d <->
        Api.Provable Services.program Services.writeStepSlot d := by
    rw [<- adequate, transport includesComponents]
    exact linkRight _ _ _ _
  rw [adequate]
  change Run theory (single _) sendBody <-> _
  simp [sendBody, packet, hide, Run.test, Run.pair, Run.invoke, Run.existsValue, Expr.getLit,
    Expr.get, v0, v1, v2, v3, v4, v5, v6, v7, v8, single, Api.bind, pack3, pack4,
    Services.pair, Services.fork, Services.triple, args, Services.event, Services.tagTerm,
    Services.quote, taggedCode, and_assoc, mem]
  exact exists_congr (fun _ => and_congr_right (fun _ => svc _))

variable (limit : Nat) (h : Heap) (p : Address) (n : Nat) (s ret t : Data)

def Send := Api.Provable theory sendSlot
  (packet (natCode limit) (heap h) (address p) (natCode n) s ret t)

/-- No caller-supplied byte list. Recover the bytes from storage even
when only a prefix was accepted by the output interface. -/
theorem send_iff :
    Send limit h p n s ret t <->
      exists bs, Memory.read h p n = some bs /\
        Api.Provable Services.program Services.writeStepSlot
          (triple s (taggedCode 9 (.fork (payload bs) ret)) t) := by
  rw [Send, send_rule]
  constructor
  . intro ok
    let .intro data (.intro fetch write) := ok
    rw [adequate] at fetch
    let .intro u (.intro r (.intro run eq)) :=
      (step_exact limit h (.fork (heap h) (taggedCode 1 data)) (.read p n)).mp fetch
    let .intro bs (.intro found same) := Option.map_eq_some_iff.mp run
    cases same
    have value : data = payload bs := (Data.fork.inj (Data.fork.inj eq).2).2
    subst data
    exact .intro bs (.intro found write)
  . intro ok
    let .intro bs (.intro found write) := ok
    refine .intro (payload bs) (.intro ?_ write)
    apply (step_iff limit h (.read p n) h (.bytes bs)).mpr
    simp [perform, found]

end Output

end Gnosis.Libraries.Memory
