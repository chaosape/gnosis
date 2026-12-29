import Libraries.Memory.Step

namespace Gnosis.Libraries.Memory

namespace Allocator

open Api Object
open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 pack3 pack4 vector)

private theorem trace_rule (limit h es out : Data) :
    Holds theory traceSlot (args limit h es out) <->
      (es = .leaf /\ out = h) \/
      exists op r rest middle, es = .fork (.fork op r) rest /\
        Holds theory stepSlot (args limit h op (.fork middle r)) /\
        Holds theory traceSlot (args limit middle rest out) := by
  change Run theory (single _) traceBody <-> _
  simp [traceBody, hide, Run.test, Run.choice, Run.pair, Run.invoke, Run.existsValue,
    Expr.get, v0, v1, v2, v3, v4, v5, v6, v7, single, Api.bind,
    pack4, Services.pair, Services.fork, args, and_assoc]

variable (limit : Nat) (h : Heap) (es : List Record)

theorem trace_exact (out : Data) :
    Holds theory traceSlot (args (natCode limit) (heap h) (vector record es) out) <->
      exists t, replay limit h es = some t /\ out = heap t := by
  induction es generalizing h with
  | nil => rw [trace_rule]; simp [vector, replay]
  | cons head es ih =>
    cases head with
    | mk op r =>
      rw [trace_rule]
      simp [vector, record, and_assoc, replay_cons]
      constructor
      . intro ok
        let .intro middle (.intro first rest) := ok
        let .intro u (.intro s (.intro ran eq)) :=
          (step_exact limit h (.fork middle (reply r)) op).mp first
        let .intro state replyEq := Data.fork.inj eq
        have same := reply_inj replyEq
        subst middle s
        let .intro t (.intro more result) := (ih u).mp rest
        exact .intro t (.intro (.intro u (.intro ran more)) result)
      . intro ok
        let .intro t (.intro (.intro u (.intro ran more)) result) := ok
        exact .intro (heap u) (.intro
          ((step_exact limit h _ op).mpr (.intro u (.intro r (.intro ran rfl))))
          ((ih u).mpr (.intro t (.intro more result))))

def TraceQuery (t : Heap) :=
  Api.Provable theory traceSlot (args (natCode limit) (heap h) (vector record es) (heap t))

theorem trace_iff (t : Heap) :
    TraceQuery limit h es t <-> replay limit h es = some t := by
  rw [TraceQuery, adequate, trace_exact]
  constructor
  . intro ok
    let .intro u (.intro done eq) := ok
    rw [heap_inj eq]
    exact done
  . intro ok
    exact .intro _ (.intro ok rfl)

variable {limit h es} {t u : Heap} {p : Address}

theorem trace_preserves (ok : TraceQuery limit h es t) : Preserves h t :=
  (historyChanges ((trace_iff ..).mp ok)).preserves

theorem after_free (gone : StepQuery limit h (.free p) t .done)
    (steps : TraceQuery limit t es u) : lookup u p.id = none := by
  have ok := (step_iff ..).mp gone
  simp [perform] at ok
  exact stale_after ok (historyChanges ((trace_iff ..).mp steps))

theorem no_overrun {old : Bytes} {bs : List UInt8} (live : lookup h p.id = some old)
    (over : old.length < p.offset + bs.length) (steps : TraceQuery limit h es t) :
    forall out, Not (raw limit t (.write p bs) out) := by
  apply (rejected ..).mp
  rw [perform, outside_after live over (historyChanges ((trace_iff ..).mp steps))]
  rfl

end Allocator

end Gnosis.Libraries.Memory
