import Verifier.StreamEnvironment

/-! The number of completed calls is bounded by a potential for
remaining files plus twice the input volume. This counts replies,
not time spent waiting for the environment. -/
namespace Gnosis.Verifier.Stream.Copy.Environment

def volume : Effect -> Nat
  | .read bs => bs.length
  | _ => 0

def bytes : List Event -> Nat
  | [] => 0
  | e :: es => volume e.effect + bytes es

def remaining : InputRef -> Nat
  | .stdin => 0
  | .file _ n _ => n

def rank : State -> Nat
  | .start n => 6 * (n+1) + 1
  | .opening _ n => 6 * n + 6
  | .reading src => 6 * remaining src + 5
  | .writing src _ _ bs => 6 * remaining src + 6 + bs.length
  | .closing _ n _ => 6 * n + 3
  | .diagnostic _ s => rank s + 1
  | .freeing => 1
  | .done => 0

variable {cap : Nat} {s t : State} {e : Event} {es : List Event}

private theorem fileRank (i n : Nat) : rank (files i n) <= 6*n + 1 := by
  cases n <;> simp [files, rank] <;> omega

private theorem endRank (src : InputRef) (stop : Bool) :
    rank (finish src stop) <= 6 * remaining src + 3 := by
  cases src <;> cases stop <;> simp [finish, rank, remaining]

private theorem flushRank (src : InputRef) (off : Nat) (bs : Data) :
    rank (flush src off bs) = 6 * remaining src + 5 + bs.length := by
  cases bs <;> simp [rank, flush] <;> omega

theorem Step.decreases (h : Step cap s e t) : rank t < rank s + 2 * volume e.effect := by
  cases h with
  | @closed i n _ | @missing i n | @closeError i n _ =>
    have := fileRank (i+1) n
    simp [rank, volume]
    omega
  | @eof src | @error src =>
    have := endRank src false
    simp [rank, volume]
    omega
  | @blocked src _ _ _ _ _ =>
    have := endRank src true
    simp [rank, volume]
    omega
  | sent pos le =>
    rw [flushRank, List.length_drop]
    simp [rank, volume]
    omega
  | _ => simp [rank, volume, remaining] <;> omega

theorem Run.bound (h : Run cap s es t) :
    es.length + rank t <= rank s + 2 * bytes es := by
  induction h with
  | nil => simp [bytes]
  | cons head _ ih =>
    have := head.decreases
    rw [List.length_cons, bytes]
    omega

/-- Every nonterminal state admits at least one response that adds
no input. This is a possibility, not a fairness assumption. -/
theorem available (cap : Nat) (s : State) :
    s = .done \/ exists e t, Step cap s e t /\ volume e.effect = 0 := by
  cases s with
  | done => exact .inl rfl
  | start => exact .inr (.intro _ (.intro _ (.intro .failed rfl)))
  | opening => exact .inr (.intro _ (.intro _ (.intro .missing rfl)))
  | reading => exact .inr (.intro _ (.intro _ (.intro .eof rfl)))
  | writing => exact .inr (.intro _ (.intro _ (.intro (.blocked (r := 0) (by decide)) rfl)))
  | closing => exact .inr (.intro _ (.intro _ (.intro .closed rfl)))
  | diagnostic => exact .inr (.intro _ (.intro _ (.intro .report rfl)))
  | freeing => exact .inr (.intro _ (.intro _ (.intro .free rfl)))

theorem extend (cap : Nat) (s : State) : exists rest, Run cap s rest .done /\ bytes rest = 0 := by
  induction s using WellFounded.induction (measure rank).wf with
  | h s ih =>
    rcases available cap s with done | next
    . subst s; exact .intro [] (.intro .nil rfl)
    let .intro e (.intro u (.intro step zero)) := next
    have lt := step.decreases
    rw [zero, Nat.mul_zero, Nat.add_zero] at lt
    let .intro rest (.intro run empty) := ih u lt
    exact .intro (e :: rest) (.intro (.cons step run) (by rw [bytes, zero, empty]))

/-- An unbounded sequence of completed calls requires unbounded input.
Stalling inside a call is outside this assertion. -/
theorem noInfiniteBoundedInput (cap : Nat) (s : State) (limit : Nat) :
    Not (forall n : Nat, exists es t, Run cap s es t /\ es.length >= n /\ bytes es <= limit) := by
  intro h
  let .intro _ (.intro _ (.intro run (.intro long small))) := h (rank s + 2*limit + 1)
  have := run.bound
  omega

/-- Total correctness under a remaining input budget. Every internal
node must offer a response. Every admissible response must lead to
another finite proof. Only a terminal node may use the postcondition.
An environment that withholds a reply is outside this relation. -/
inductive Finishes (cap : Nat) (post : List Event -> Prop) :
    List Event -> State -> Nat -> Prop where
  | done {es budget} : post es -> Finishes cap post es .done budget
  | next {es s budget} :
      (exists e t, Step cap s e t /\ volume e.effect <= budget) ->
      (forall e t, Step cap s e t -> volume e.effect <= budget ->
        Finishes cap post (es ++ [e]) t (budget - volume e.effect)) ->
      Finishes cap post es s budget

theorem Run.finishes {start : State} {post : List Event -> Prop}
    (terminal : forall xs, Run cap start xs .done -> post xs)
    (h : Run cap start es s) (budget : Nat) : Finishes cap post es s budget := by
  suffices forall k : Nat, rank s + 2 * budget = k -> Finishes cap post es s budget from
    this _ rfl
  intro k
  induction k using Nat.strongRecOn generalizing es s budget with
  | ind k ih =>
    intro eq
    rcases available cap s with done | offer
    . subst s; exact .done (terminal es h)
    let .intro e (.intro t (.intro step zero)) := offer
    refine .next (.intro e (.intro t (.intro step (by omega)))) ?_
    intro a u one limit
    have lt := one.decreases
    exact ih (rank u + 2 * (budget - volume a.effect)) (by omega)
      (h.append (.cons one .nil)) _ rfl

end Gnosis.Verifier.Stream.Copy.Environment
