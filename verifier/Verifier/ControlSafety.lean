import Verifier.RequestContract

/-! Replay R proof obligations at control-flow joins. Each block and
guard still needs an independent safety proof for its own contract.
Only continuation edges carry a store. Returns carry a result instead. -/
namespace Gnosis.Verifier.Stream.Statement.Control
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher
open Horn (encode dataTy)
open ApiEmbedding (bits Proved)
open Request (Post Invariant valid ensures every)

-- The outer argument denotes the current locals, the inner one the
-- current service state. Both change when control passes to a successor.
def atStore (q : Post) (env : EvalEnv) (s : Data) : Formula [] :=
  Formula.openAt (encode (bits s)) (q.sub (Subst.lift dataTy
    (Subst.inst (encode (bits (store env))))))

variable {S : Type} {step : S -> StreamCall -> S -> Prop} {state : S -> Data}
  {inv : Invariant} {p : Program} {ty : Gnosis.Language.Ty} {env : EvalEnv} {s : S}
  {pre next ret : Post}

def accepts (state : S -> Data) (a : Post) (env : EvalEnv) (s : S) :=
  Proved (atStore a env (state s))

def stateIs (d : Data) : Post := .eq (.var (.head dataTy)) (encode (bits d))

theorem stateIs_iff {d : Data} : accepts state (stateIs d) env s <-> state s = d := by
  unfold accepts stateIs atStore
  simp only [Formula.openAt, Formula.sub, Horn.image_encode]
  constructor
  . intro proof
    exact Prefix.encoded_equal (proof.soundness trivialModel () Subst.empty (by intro _ j; cases j))
  . intro eq
    subst d
    exact .same _ _

def exitsTo (state : S -> Data) (next ret : Post) : EvalResult -> S -> Prop
  | .continued env => accepts state next env
  | .returned v => ensures state ret v

def guardPost (state : S -> Data) (env : EvalEnv) (yes no : Post) : Value -> S -> Prop
  | .bool true => accepts state yes env
  | .bool false => accepts state no env
  | _ => fun _ => False

theorem transfer (proof : Proved (every pre next)) (start : accepts state pre env s) :
    accepts state next env s :=
  .applyImp _ _ (.allE _ _ (encode (bits (state s)))
    (.allE _ _ (encode (bits (store env))) proof)) start

inductive Plan where
  | block (a : Stmt) (pre next ret : Post)
  | seq (first second : Plan)
  | branch (guard : Expr) (pre yes no : Post) (left right : Plan)
  | loop (guard : Expr) (invariant yes no : Post) (body after : Plan)

namespace Plan

def code : Plan -> Stmt
  | .block a .. => a
  | .seq x y => .seq x.code y.code
  | .branch e _ _ _ x y => .ite e x.code y.code
  | .loop e _ _ _ x y => .whileDo e x.code y.code

def requires : Plan -> Post
  | .block _ a .. | .branch _ a .. | .loop _ a .. => a
  | .seq x _ => x.requires

/-- The exit obligations are supplied by the enclosing statement.
A return bypasses every pending continuation, including a loop back edge. -/
def goal (next ret : Post) : Plan -> Formula []
  | .block _ _ out result => .conj (every out next) (every result ret)
  | .seq x y => .conj (goal y.requires ret x) (goal next ret y)
  | .branch _ _ yes no x y =>
    .conj (.conj (every yes x.requires) (every no y.requires))
      (.conj (goal next ret x) (goal next ret y))
  | .loop _ a yes no x y =>
    .conj (.conj (every yes x.requires) (every no y.requires))
      (.conj (goal a ret x) (goal next ret y))

def SupportedBy (step : S -> StreamCall -> S -> Prop) (state : S -> Data) (inv : Invariant)
    (p : Program) (ty : Gnosis.Language.Ty) : Plan -> Prop
  | .block a start out result =>
    forall env s, valid state inv s -> accepts state start env s ->
      SafeStmt step (valid state inv) p ty env s a (exitsTo state out result)
  | .seq x y => SupportedBy step state inv p ty x /\ SupportedBy step state inv p ty y
  | .branch e start yes no x y | .loop e start yes no x y =>
    (forall env s, valid state inv s -> accepts state start env s ->
      SafeExpr step (valid state inv) p env s e (guardPost state env yes no)) /\
    SupportedBy step state inv p ty x /\ SupportedBy step state inv p ty y

theorem sound {plan : Plan} (localProofs : plan.SupportedBy step state inv p ty)
    (proof : Proved (plan.goal next ret))
    (before : valid state inv s) (start : accepts state plan.requires env s) :
    SafeStmt step (valid state inv) p ty env s plan.code (exitsTo state next ret) := by
  induction plan generalizing env s next with
  | block a input out result =>
    apply (localProofs env s before start).consequence
    intro z t _ got
    cases z with
    | continued env => exact transfer (.first _ _ proof) got
    | returned v => exact Request.specialize (.second _ _ proof) v (state t) got
  | seq x y first second =>
    apply SafeStmt.seq (mid := accepts state y.requires)
    . apply (first localProofs.1 (.first _ _ proof) before start).consequence
      intro z t _ got
      cases z <;> exact got
    . intro out t stable ready
      exact second localProofs.2 (.second _ _ proof) stable ready
  | branch e input yes no x y left right =>
    apply SafeStmt.branch (localProofs.1 env s before start)
    intro v t stable got
    cases v <;> try contradiction
    rename_i b
    cases b
    . exact right localProofs.2.2 (.second _ _ (.second _ _ proof)) stable
        (transfer (.second _ _ (.first _ _ proof)) got)
    . exact left localProofs.2.1 (.first _ _ (.second _ _ proof)) stable
        (transfer (.first _ _ (.first _ _ proof)) got)
  | loop e a yes no x y body after =>
    apply SafeStmt.loop (invariant := accepts state a)
      (test := fun g => guardPost state g yes no) before start localProofs.1
    intro g v t stable got
    cases v <;> try contradiction
    rename_i b
    cases b
    . exact after localProofs.2.2 (.second _ _ (.second _ _ proof)) stable
        (transfer (.second _ _ (.first _ _ proof)) got)
    . apply (body (next := a) localProofs.2.1 (.first _ _ (.second _ _ proof)) stable
        (transfer (.first _ _ (.first _ _ proof)) got)).consequence
      intro z t _ done
      cases z <;> exact done

def check (stmt : Stmt) (next ret : Post) (plan : Plan) (raw : Wire.Raw) : Bool :=
  decide (plan.code = stmt) && Wire.replay (.mk .free [] [] (plan.goal next ret)) raw

theorem check_iff (stmt : Stmt) (next ret : Post) (plan : Plan) :
    (exists raw, check stmt next ret plan raw = true) <->
      plan.code = stmt /\ Proved (plan.goal next ret) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, exists_and_left]
  exact and_congr_right fun _ => Wire.replay_iff _

theorem checked {plan : Plan} {stmt : Stmt} {raw : Wire.Raw}
    (localProofs : plan.SupportedBy step state inv p ty)
    (evidence : check stmt next ret plan raw = true)
    (before : valid state inv s) (start : accepts state plan.requires env s) :
    SafeStmt step (valid state inv) p ty env s stmt (exitsTo state next ret) := by
  have ok := (check_iff ..).mp (.intro raw evidence)
  rw [<- ok.1]
  exact sound localProofs ok.2 before start

/-- A checked entry cannot fall through. The binding fixes the function,
arguments and return condition before checking the outline. -/
def entry {plan : Plan} {f : Function} {args : List Value} {raw : Wire.Raw}
    (types : checkProgram p = .ok ()) (lookup : lookupFunction p p.entry = some f)
    (matchArgs : entryMatches p args = true) (scope : Supported f.body)
    (localProofs : plan.SupportedBy step state inv p f.result)
    (evidence : check f.body .bot ret plan raw = true)
    (before : valid state inv s) (start : accepts state plan.requires (parameters f args) s) :
    Request.Entry step state inv p args s ret where
  fn := f
  checked := types
  entry := lookup
  arguments := matchArgs
  scope := scope
  body := by
    apply (checked localProofs evidence before start).consequence
    intro z t _ got
    cases z with
    | returned => exact got
    | continued =>
      have h : Proved .bot := got
      exact h.soundness trivialModel () Subst.empty (by intro _ j; cases j)

end Plan
end Gnosis.Verifier.Stream.Statement.Control
