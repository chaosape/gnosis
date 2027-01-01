import Verifier.FiniteStatement

/-! Reify sets of possible states and return pairs as R formulas.
A proof of the return formula exposes the exact result and service
state, even when there are several permitted outcomes. -/
namespace Gnosis.Verifier.Stream.Statement.Finite
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher
open Horn (encode dataTy)
open ApiEmbedding (bits Proved)

variable {S : Type} {state : S -> Data} {s : S} {env : EvalEnv} {v : Value}

def invariant (state : S -> Data) : List S -> Request.Invariant
  | [] => .bot
  | t :: ts => .disj (.eq (.var (.head dataTy)) (encode (bits (state t)))) (invariant state ts)

theorem invariant_of {ts : List S} (inList : List.Mem s ts) :
    Request.valid state (invariant state ts) s := by
  induction inList with
  | head =>
    unfold Request.valid Request.holds
    simp only [invariant, Formula.openAt, Formula.sub, Horn.image_encode]
    exact .inl _ _ (.same _ _)
  | tail _ _ ih => exact .inr _ _ ih

theorem invariant_iff (inj : Function.Injective state) {ts : List S} :
    Request.valid state (invariant state ts) s <-> List.Mem s ts := by
  refine .intro ?_ invariant_of
  intro ok
  have proof := ok.soundness trivialModel () Subst.empty (by intro _ j; cases j)
  clear ok
  induction ts with
  | nil => exact False.elim proof
  | cons t ts ih =>
    unfold Request.holds at proof
    simp only [invariant, Formula.openAt, Formula.sub, Horn.image_encode] at proof
    rcases proof with hit | more
    . rw [inj (Prefix.encoded_equal hit)]
      exact .head _
    . exact .tail _ (ih more)

def start (state : S -> Data) : Option S -> Request.Post
  | none => .bot
  | some t => Control.stateIs (state t)

theorem start_iff (inj : Function.Injective state) {atState : Option S} :
    Control.accepts state (start state atState) env s <-> atState = some s := by
  cases atState with
  | none =>
    constructor
    . intro bad
      have h : Proved .bot := bad
      exact False.elim (h.soundness trivialModel () Subst.empty (by intro _ j; cases j))
    . intro h; cases h
  | some t =>
    rw [start, Control.stateIs_iff]
    exact .intro (fun h => by rw [inj h]) (fun h => by cases h; rfl)

abbrev Results (S : Type) := List (Prod Value S)

def pair (state : S -> Data) (r : Prod Value S) : Request.Post :=
  .conj (.eq Request.reply (encode (bits (valueCode r.1)))) (Control.stateIs (state r.2))

def outcomes (state : S -> Data) : Results S -> Request.Post
  | [] => .bot
  | [r] => pair state r
  | r :: y :: ys => .disj (pair state r) (outcomes state (y :: ys))

private theorem pair_of (state : S -> Data) (s : S) (v : Value) :
    Request.ensures state (pair state (v,s)) v s := by
  unfold Request.ensures Request.atReply pair Control.stateIs
  simp only [Formula.openAt, Formula.sub, Horn.image_encode, Request.reply, Request.underReply]
  exact .pair _ _ (.same _ _) (.same _ _)

private theorem pair_exact (inj : Function.Injective state) {r : Prod Value S}
    (ok : Forces trivialModel () Subst.empty (Request.atReply (pair state r) v (state s))) :
    (v,s) = r := by
  unfold Request.atReply pair Control.stateIs at ok
  simp only [Formula.openAt, Formula.sub, Horn.image_encode, Request.reply, Request.underReply] at ok
  exact Prod.ext (value_injective (Prefix.encoded_equal ok.1)) (inj (Prefix.encoded_equal ok.2))

theorem outcomes_iff (inj : Function.Injective state) {rs : Results S} :
    Request.ensures state (outcomes state rs) v s <-> List.Mem (v,s) rs := by
  constructor
  . intro h
    have proof := h.soundness trivialModel () Subst.empty (by intro _ j; cases j)
    clear h
    induction rs with
    | nil => exact False.elim proof
    | cons r tail ih =>
      cases tail with
      | nil =>
        have same := pair_exact (s := s) (v := v) (r := r) inj proof
        rw [same]; exact .head _
      | cons y ys =>
        rcases proof with hit | rest
        . rw [pair_exact (s := s) (v := v) (r := r) inj hit]; exact .head _
        . exact .tail _ (ih rest)
  . intro h
    induction h with
    | head tail =>
      cases tail with
      | nil => exact pair_of state s v
      | cons => exact .inl _ _ (pair_of state s v)
    | @tail r tail hit ih =>
      cases tail with
      | nil => cases hit
      | cons => exact .inr _ _ ih

end Gnosis.Verifier.Stream.Statement.Finite
