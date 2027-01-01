import Libraries.Arguments

/-! An ordered SL service for payload acknowledgments and diagnostics.
A successful offer commits all bytes. A failed offer commits any proper
prefix. Labels are opaque and must survive in the same order. -/
namespace Gnosis.Libraries.Output
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Arguments (word byte)
open Services (vector)

abbrev slots : Slots := [[U], [U]]
def traceSlot : Slot slots [U] := .here
def strictSlot : Slot slots [U] := .there .here

private def strictBody : Body slots [U] :=
  .either (ruleFor q with b bs => .equal q (.fork (.fork b bs) .leaf))
    (ruleFor q with b bs rest =>
      .both (.equal q (.fork (.fork b bs) (.fork b rest)))
        (.call strictSlot (.fork bs rest)))

private def traceBody : Body slots [U] :=
  .either (.equal (.var .here) (.fork .leaf .leaf))
    (.either (ruleFor q with i qs es =>
      .both (.equal q (.fork (.fork (.fork .leaf i) qs) (.fork (.fork .leaf i) es)))
        (.call traceSlot (.fork qs es)))
    (ruleFor q with fd r bs qs out es =>
      .both (.equal q (.fork (.fork (.fork (.fork fd r) bs) qs)
          (.fork (.fork (.fork fd .leaf) out) es)))
        (.both (.either
          (.both (.equal r (.lit (Scalar.signedCode 0))) (.equal bs out))
          (.both (.equal r (.lit (Scalar.signedCode (-1)))) (.call strictSlot (.fork bs out))))
          (.call traceSlot (.fork qs es)))))

def theory : Program slots where
  body := fun i => match i with
    | .here => traceBody
    | .there .here => strictBody
    | .there (.there j) => nomatch j

def Strict (bs out : Data) := Holds theory strictSlot (.fork bs out)
def Trace (qs es : Data) := Holds theory traceSlot (.fork qs es)

def report (i : Data) := Data.fork .leaf i
def offer (fd r bs : Data) := Data.fork (.fork fd r) bs
def accepted (fd bs : Data) := Data.fork (.fork fd .leaf) bs

local macro "peelOutput" : tactic => `(tactic|
  simp only [Run.choice, Run.test, Run.pair, Run.existsValue, Run.invoke,
    Expr.get, Expr.getLit, single, Api.bind, Data.fork.injEq, and_assoc, exists_and_left,
    exists_eq_left, exists_eq_left', true_and, and_true, false_and, and_false, false_or,
    or_false, true_or, or_true])

theorem strict_nil (d : Data) : Strict .leaf d <-> False := by
  change Run _ (single _) strictBody <-> _
  unfold strictBody
  peelOutput <;> simp

theorem strict_cons (b bs d : Data) : Strict (.fork b bs) d <->
    d = .leaf \/ exists rest, d = .fork b rest /\ Strict bs rest := by
  change Run _ (single _) strictBody <-> _
  unfold strictBody
  peelOutput <;> simp [Strict]

theorem empty (d : Data) : Trace .leaf d <-> d = .leaf := by
  change Run _ (single _) traceBody <-> _
  unfold traceBody
  peelOutput <;> simp

theorem diagnostic (i qs d : Data) : Trace (.fork (report i) qs) d <->
    exists es, d = .fork (report i) es /\ Trace qs es := by
  change Run _ (single _) traceBody <-> _
  unfold traceBody report
  peelOutput <;> simp [Trace]

theorem put (fd r bs qs d : Data) : Trace (.fork (offer fd r bs) qs) d <->
    exists out es, d = .fork (accepted fd out) es /\
    ((r = Scalar.signedCode 0 /\ bs = out) \/ (r = Scalar.signedCode (-1) /\ Strict bs out)) /\
    Trace qs es := by
  change Run _ (single _) traceBody <-> _
  unfold traceBody offer accepted
  peelOutput <;> simp [Strict, Trace]

theorem strict (bs : List UInt8) (d : Data) : Strict (word bs) d <->
    exists pre tail, bs = pre ++ tail /\ Not (tail = []) /\ d = word pre := by
  induction bs generalizing d with
  | nil => simp [word, vector, strict_nil]
  | cons b bs ih =>
    change Strict (.fork (byte b) (word bs)) d <-> _
    rw [strict_cons]
    constructor
    . intro h
      rcases h with stop | more
      . exact .intro [] (.intro _ (.intro rfl (.intro (by simp) stop)))
      let .intro rest (.intro eq hit) := more
      let .intro pre (.intro tail (.intro split (.intro ne same))) := (ih rest).mp hit
      exact .intro (b :: pre) (.intro tail (.intro (by rw [split]; rfl)
        (.intro ne (by rw [eq, same]; rfl))))
    . intro h
      let .intro pre (.intro tail (.intro split (.intro ne same))) := h
      cases pre with
      | nil => exact .inl same
      | cons a pre =>
        simp only [List.cons_append, List.cons.injEq] at split
        rw [same, split.1]
        exact .inr (.intro (word pre) (.intro rfl ((ih _).mpr
          (.intro pre (.intro tail (.intro split.2 (.intro ne rfl)))))))

end Gnosis.Libraries.Output
