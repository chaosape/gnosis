import Verifier.EntryAgreement
import Verifier.Scripted

/-! Truncating the stream of replies of a successful interpreter run
either leaves the cut in the unconsumed suffix or stops at the first
missing operation. The latter is an interpreter diagnostic, not an
operating system error or an observation of elapsed time. -/
namespace Gnosis.Verifier.Stream.ReplyPrefix
open Gnosis.Language Primitive

def missing (c : StreamCall) := s!"missing stream evidence for {c.op.signature.name}"

def Stable {A : Type} (m : Eval A) : Prop :=
  forall (cs : Calls) c tail v t,
    Success m {remainingCalls := cs ++ c :: tail} v t ->
    (exists rest, t = {remainingCalls := rest ++ c :: tail} /\
      Success m {remainingCalls := cs} v {remainingCalls := rest}) \/
    m.run {remainingCalls := cs} = (.error (missing c), {})

variable {A B : Type} {p : Program} {env : EvalEnv}

private theorem pureValue (x : A) : Stable (pure x) := by
  intro cs c tail v t h
  let .intro eq fin := (pure_iff ..).mp h
  subst v
  exact .inl (.intro cs (.intro fin rfl))

private theorem fail (msg : String) : Stable (failEval (alpha := A) msg) :=
  fun _ _ _ _ _ h => ((fail_iff ..).mp h).elim

private theorem bind {m : Eval A} {f : A -> Eval B}
    (left : Stable m) (right : forall v, Stable (f v)) : Stable (m >>= f) := by
  intro cs c tail v t ok
  let .intro a (.intro mid (.intro one two)) := (bind_iff ..).mp ok
  rcases left cs c tail _ _ one with before | stopped
  . let .intro rest (.intro eq step) := before
    subst mid
    rcases right a rest c tail _ _ two with done | stopped
    . let .intro last (.intro endState result) := done
      exact .inl (.intro last (.intro endState ((bind_iff ..).mpr (.intro a (.intro _ (.intro step result))))))
    . unfold Success at step
      exact .inr (by rw [runBind, step]; exact stopped)
  . exact .inr (by rw [runBind, stopped])

private theorem response (op : StreamOp) (args : List Value) : Stable (Language.receive op args) := by
  intro cs c tail v t run
  let .intro ty (.intro rest (.intro input eq)) := (receive_iff ..).mp run
  have same : cs ++ c :: tail = StreamCall.mk op args v :: rest := (take_iff ..).mp input
  cases cs with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at same
    rw [same.1]
    exact .inr rfl
  | cons head cs =>
    simp only [List.cons_append, List.cons.injEq] at same
    rw [<- same.2] at eq
    exact .inl (.intro cs (.intro eq ((receive_iff ..).mpr
      (.intro ty (.intro cs (.intro ((take_iff ..).mpr (by rw [same.1])) rfl))))))

theorem stable {m : Eval A} (h : Scripted m) : Stable m := by
  induction h with
  | pureValue x => exact pureValue x
  | fail msg => exact fail msg
  | response op args => exact response op args
  | bind _ _ left right => exact bind left right

theorem expressions (p : Program) (env : EvalEnv) (fuel : Nat) :
    (forall e, StreamOnly e -> Stable (evalExpr {} p env fuel e)) /\
    (forall es, StreamArgs es -> Stable (evalExprList {} p env fuel es)) :=
  .intro (fun e scope => stable ((Scripted.expressions p env fuel).1 e scope))
    (fun es scope => stable ((Scripted.expressions p env fuel).2 es scope))

theorem statements (p : Program) (fuel : Nat) :
    forall {tail : Bool} (s : Stmt) (env : EvalEnv), Fragment tail s ->
      Stable (evalStmt {} p .i32 env fuel s) :=
  fun s env scope => stable (Scripted.statements p fuel s env scope.supported)

open Copy

theorem truncate {n fuel : Nat} {cs rest : Calls} {c : StreamCall} {code : Int32}
    (scope : SupportedEntry p)
    (ok : executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel (cs ++ c :: rest) =
      (.returned (.i32 code), {})) :
    executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel cs = (.failed (missing c), {}) := by
  let .intro body (.intro entry fragment) := scope
  have full := (entrySuccess entry ..).mp ok
  rcases statements p fuel body (initial n) fragment cs c rest _ _ full with ends | truncated
  . let .intro xs (.intro eq _) := ends
    have impossible := congrArg RuntimeState.remainingCalls eq
    change [] = xs ++ c :: rest at impossible
    simp at impossible
  . unfold executeWithFuel
    unfold initial at truncated
    simp only [entry, List.length_cons, List.length_nil, bne_self_eq_false,
      Bool.false_eq_true, ite_false, runBind, List.zip, List.zipWith, List.map, truncated]

end Gnosis.Verifier.Stream.ReplyPrefix
