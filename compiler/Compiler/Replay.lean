import Compiler.Machine

namespace Gnosis.Compiler.Machine

/-- Exactly the consumed part of the event list. The suffix belongs to
the continuation. No constructor accepts faults or fuel exhaustion. -/
inductive Plays {A : Type} : Trace A -> List Event -> A -> List Event -> Prop where
  | done {x cs} : Plays (.done x) cs x cs
  | ask {sym args k w cs x rest} : Plays (k w) cs x rest ->
      Plays (.ask sym args k) (.mk sym args w :: cs) x rest

variable {A B : Type} {t : Trace A} {cs mid rest : List Event} {x : A} {y : B}

theorem Plays.bind {k : A -> Trace B} (h : Plays t cs x mid) (next : Plays (k x) mid y rest) :
    Plays (t >>= k) cs y rest := by
  change Plays (Trace.bind t k) cs y rest
  induction h with
  | done => exact next
  | ask _ ih =>
    rw [Trace.bind]
    exact .ask (ih next)

theorem Plays.full (h : Plays t cs x []) : Trace.follow t cs = some (.done x) := by
  generalize he : ([] : List Event) = tail at h
  induction h with
  | done => rw [<- he, Trace.follow]
  | ask _ ih => simp only [Trace.follow, decide_true, Bool.and_self, ite_true, ih he]

theorem Trace.follow_append (t : Trace A) (a b : List Event) :
    t.follow (a ++ b) = (t.follow a).bind (fun u => u.follow b) := by
  induction a generalizing t with
  | nil => simp [follow]
  | cons a as ih =>
    cases t <;> simp only [List.cons_append, follow] <;> try rfl
    split
    . exact ih _
    . rfl

/-- Every nonterminal prefix points at the next request. The reply
is not needed to predict either the symbol or the argument words. -/
theorem Trace.next {e : Event} (h : t.follow (cs ++ e :: rest) = some (.done x)) :
    exists k, t.follow cs = some (.ask e.symbol e.args k) := by
  rw [follow_append] at h
  cases h1 : t.follow cs with
  | none => simp [h1] at h
  | some u =>
    cases u <;> simp [h1, follow] at h
    rw [h.1.1, h.1.2]
    exact .intro _ rfl

end Gnosis.Compiler.Machine
