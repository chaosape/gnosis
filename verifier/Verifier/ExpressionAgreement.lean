import Verifier.ExpressionCode

/-! Adequacy at each depth, including intermediate values. Inversion
starts with arbitrary SL trees for the result and remaining calls. -/
namespace Gnosis.Verifier.Stream.Embedded
open Gnosis.Language Gnosis.Language.ProgramLogic
open Gnosis.Libraries Gnosis.Libraries.Object

variable {env : EvalEnv} {rows : List Data}

theorem decode (ok : Checked env rows) (n : Nat) :
    (forall e (s : RuntimeState) v t,
      Evaluation.Eval rows n (code e) (calls s.remainingCalls) v t ->
      exists a, exists u : RuntimeState, v = valueCode a /\ t = calls u.remainingCalls /\
        Expression noService env n e s a u) /\
    (forall es (s : RuntimeState) v t,
      Evaluation.Args rows n (codes es) (calls s.remainingCalls) v t ->
      exists vs, exists u : RuntimeState, v = values vs /\ t = calls u.remainingCalls /\
        Arguments noService env n es s vs u) := by
  induction n with
  | zero =>
    constructor
    . intro _ _ _ _ h; exact (Evaluation.eval_zero h).elim
    . intro es s v t h
      rw [Evaluation.args_zero] at h
      cases es with
      | nil => exact .intro [] (.intro s (.intro h.2.1 (.intro h.2.2 (.intro rfl rfl))))
      | cons => cases h.1
  | succ n ih =>
    constructor
    . intro e s v t h
      cases e <;> rw [code] at h
      case var x =>
        have pair := Evaluation.read.mp h
        let .intro a (.intro eq read) := validRead.mp (ok _ pair.2)
        exact .intro a (.intro s (.intro eq (.intro pair.1 (.intro read rfl))))
      case builtin => exact (Evaluation.invalid h).elim
      case unary op x =>
        let .intro a (.intro child use) := Evaluation.oneArg.mp h
        let .intro b (.intro u (.intro val (.intro rest arg))) := ih.1 x s _ _ child
        rw [val] at use
        let .intro result (.intro out step) := validUnary.mp (ok _ use)
        exact .intro result (.intro u (.intro out (.intro rest
          (.intro b (.intro u (.intro arg (.intro step rfl)))))))
      case binary op x y =>
        let .intro a (.intro m (.intro b (.intro left (.intro right use)))) :=
          Evaluation.twoArgs.mp h
        let .intro l (.intro u (.intro av (.intro mid first))) := ih.1 x s _ _ left
        rw [mid] at right
        let .intro r (.intro w (.intro bv (.intro rest second))) := ih.1 y u _ _ right
        rw [av, bv] at use
        let .intro result (.intro out step) := validBinary.mp (ok _ use)
        exact .intro result (.intro w (.intro out (.intro rest
          (.intro l (.intro u (.intro first (.intro r (.intro w (.intro second (.intro step rfl))))))))))
      case stream op xs =>
        let .intro args (.intro d (.intro eq child)) := Evaluation.stream.mp h
        let .intro vs (.intro u (.intro vals (.intro rest supplied))) := ih.2 xs s _ _ child
        rw [vals, <- eq] at rest
        let .intro a (.intro w (.intro out (.intro last step))) :=
          (reply_iff op vs u v t).mp (.intro (.intro d eq) rest.symm)
        exact .intro a (.intro w (.intro out (.intro last
          (.intro vs (.intro u (.intro supplied step))))))
      all_goals
        have pair := Evaluation.literal.mp h
        exact .intro _ (.intro s (.intro pair.1 (.intro pair.2 (.intro rfl rfl))))
    . intro es s v t h
      cases es with
      | nil =>
        have pair := Evaluation.nil.mp h
        exact .intro [] (.intro s (.intro pair.1 (.intro pair.2 (.intro rfl rfl))))
      | cons e es =>
        let .intro a (.intro m (.intro b (.intro eq (.intro one more)))) := Evaluation.cons.mp h
        let .intro val (.intro u (.intro av (.intro mid head))) := ih.1 e s _ _ one
        rw [mid] at more
        let .intro vs (.intro w (.intro bv (.intro rest tail))) := ih.2 es u _ _ more
        rw [av, bv] at eq
        exact .intro (val :: vs) (.intro w (.intro eq (.intro rest
          (.intro val (.intro u (.intro head (.intro vs (.intro w (.intro tail (.intro rfl rfl))))))))))

/-- Finite support for primitive results. Each branch chooses only what
it uses. A common table can be formed by taking their union. -/
def Supported (env : EvalEnv) (claim : List Data -> Prop) :=
  exists xs, Checked env xs /\ forall ys, List.Subset xs ys -> claim ys

namespace Supported
variable {p q r : List Data -> Prop}

theorem empty (h : forall xs, p xs) : Supported env p :=
  .intro [] (.intro (fun _ bad => nomatch bad) (fun xs _ => h xs))

theorem row {d : Data} (h : Valid env d) :
    Supported env (fun xs => Membership.mem xs d) := by
  refine .intro [d] (.intro ?_ (fun _ sub => sub (.head _)))
  intro x eq
  have same : x = d := List.mem_singleton.mp eq
  rw [same]; exact h

theorem map (a : Supported env p) (go : forall xs, p xs -> q xs) : Supported env q := by
  let .intro xs (.intro ok all) := a
  exact .intro xs (.intro ok (fun ys h => go ys (all ys h)))

theorem join (a : Supported env p) (b : Supported env q)
    (go : forall xs, p xs -> q xs -> r xs) : Supported env r := by
  let .intro xs (.intro l left) := a
  let .intro ys (.intro rgt right) := b
  refine .intro (xs ++ ys) (.intro ?_ ?_)
  . intro d h
    exact (List.mem_append.mp h).elim (l _) (rgt _)
  . intro zs sub
    exact go zs (left zs (fun _ h => sub (List.mem_append_left _ h)))
      (right zs (fun _ h => sub (List.mem_append_right _ h)))

theorem witness (a : Supported env p) : exists xs, Checked env xs /\ p xs := by
  let .intro xs (.intro ok all) := a
  exact .intro xs (.intro ok (all xs (fun _ h => h)))

end Supported

theorem encode (env : EvalEnv) (n : Nat) :
    (forall e s v t, Expression noService env n e s v t ->
      Supported env (fun rows => Evaluation.Eval rows n (code e) (calls s.remainingCalls)
        (valueCode v) (calls t.remainingCalls))) /\
    (forall es s vs t, Arguments noService env n es s vs t ->
      Supported env (fun rows => Evaluation.Args rows n (codes es) (calls s.remainingCalls)
        (values vs) (calls t.remainingCalls))) := by
  induction n with
  | zero =>
    constructor
    . intro _ _ _ _ bad; cases bad
    . intro es s vs t h
      cases es with
      | nil =>
        rw [Arguments] at h
        rw [h.1, h.2]
        exact .empty (fun _ => Evaluation.nil.mpr (.intro rfl rfl))
      | cons => cases h
  | succ n ih =>
    constructor
    . intro e s v t h
      cases e <;> rw [Expression] at h <;> simp only [code]
      case var x =>
        rw [h.2]
        exact (Supported.row (validRead.mpr (.intro v (.intro rfl h.1)))).map
          (fun _ mem => Evaluation.read.mpr (.intro rfl mem))
      case builtin =>
        let .intro _ (.intro _ (.intro _ bad)) := h
        cases bad
      case unary op x =>
        let .intro a (.intro u (.intro child (.intro step last))) := h
        rw [last]
        exact (ih.1 _ _ _ _ child).join (Supported.row (validUnary.mpr (.intro v (.intro rfl step))))
          (fun _ hx mem => Evaluation.oneArg.mpr (.intro _ (.intro hx mem)))
      case binary op x y =>
        let .intro a (.intro u (.intro left (.intro b (.intro w (.intro right (.intro step last)))))) := h
        rw [last]
        have children := (ih.1 _ _ _ _ left).join (ih.1 _ _ _ _ right)
          (r := fun rows => Evaluation.Eval rows n (code x) (calls s.remainingCalls)
            (valueCode a) (calls u.remainingCalls) /\ Evaluation.Eval rows n (code y)
            (calls u.remainingCalls) (valueCode b) (calls w.remainingCalls))
          (fun _ => And.intro)
        exact children.join (Supported.row (validBinary.mpr (.intro v (.intro rfl step))))
          (fun _ pair mem => Evaluation.twoArgs.mpr
            (.intro _ (.intro _ (.intro _ (.intro pair.1 (.intro pair.2 mem))))))
      case stream op xs =>
        let .intro vs (.intro u (.intro args step)) := h
        let .intro (.intro d tag) head := (reply_iff op vs u (valueCode v) (calls t.remainingCalls)).mpr
          (.intro v (.intro t (.intro rfl (.intro rfl step))))
        apply (ih.2 _ _ _ _ args).map
        intro rows got
        apply Evaluation.stream.mpr
        refine .intro (values vs) (.intro d (.intro tag ?_))
        rw [<- tag, <- head]
        exact got
      all_goals
        rw [h.1, h.2]
        exact .empty (fun _ => Evaluation.literal.mpr (.intro rfl rfl))
    . intro es s vs t h
      cases es with
      | nil =>
        rw [Arguments] at h
        rw [h.1, h.2]
        exact .empty (fun _ => Evaluation.nil.mpr (.intro rfl rfl))
      | cons e es =>
        let .intro a (.intro u (.intro head (.intro tail (.intro w (.intro more (.intro vals last)))))) := h
        rw [vals, last]
        exact (ih.1 _ _ _ _ head).join (ih.2 _ _ _ _ more)
          (fun _ first later => Evaluation.cons.mpr
            (.intro _ (.intro _ (.intro _ (.intro rfl (.intro first later))))))

/-- A successful expression can consume a prefix of the reply sequence.
All other state, including the allocation counters and API history, is fixed. -/
structure Consumes (s t : RuntimeState) : Prop where
  frame : t = {s with remainingCalls := t.remainingCalls}
  suffix : exists used, s.remainingCalls = used ++ t.remainingCalls

theorem Consumes.same (s : RuntimeState) : Consumes s s := .mk rfl (.intro [] rfl)

theorem Consumes.trans {s m t : RuntimeState} (a : Consumes s m) (b : Consumes m t) :
    Consumes s t := by
  let .intro pre first := a.suffix
  let .intro post last := b.suffix
  refine .mk ?_ (.intro (pre ++ post) ?_)
  . rw [b.frame, a.frame]
  . rw [first, last, List.append_assoc]

theorem consumes (env : EvalEnv) (n : Nat) :
    (forall e s v t, Expression noService env n e s v t -> Consumes s t) /\
    (forall es s vs t, Arguments noService env n es s vs t -> Consumes s t) := by
  induction n with
  | zero =>
    constructor
    . intro _ _ _ _ bad; cases bad
    . intro es s vs t h
      cases es with
      | nil => rw [Arguments] at h; rw [h.2]; exact .same _
      | cons => cases h
  | succ n ih =>
    constructor
    . intro e s v t h
      cases e <;> rw [Expression] at h
      case unary =>
        let .intro a (.intro u (.intro child (.intro _ last))) := h
        rw [last]; exact ih.1 _ _ _ _ child
      case binary =>
        let .intro a (.intro u (.intro l (.intro b (.intro w (.intro r (.intro _ last)))))) := h
        rw [last]; exact (ih.1 _ _ _ _ l).trans (ih.1 _ _ _ _ r)
      case stream op es =>
        let .intro vs (.intro u (.intro args (.intro _ (.intro rest (.intro hit eq))))) := h
        rw [eq]
        exact (ih.2 _ _ _ _ args).trans
          (.mk rfl (.intro [.mk op vs v] ((Primitive.take_iff ..).mp hit)))
      case builtin =>
        let .intro _ (.intro _ (.intro _ bad)) := h
        cases bad
      all_goals rw [h.2]; exact .same _
    . intro es s vs t h
      cases es with
      | nil => rw [Arguments] at h; rw [h.2]; exact .same _
      | cons e es =>
        let .intro a (.intro u (.intro head (.intro tail (.intro w (.intro more (.intro _ last)))))) := h
        rw [last]; exact (ih.1 _ _ _ _ head).trans (ih.2 _ _ _ _ more)

def Eval (env : EvalEnv) (n : Nat) (e : Expr) (cs : Calls) (v : Value) (rest : Calls) :=
  exists rows, Checked env rows /\ ApiEmbedding.quoted Evaluation.theory Evaluation.evalSlot
    (Evaluation.query rows n (code e) (calls cs) (valueCode v) (calls rest))

def Args (env : EvalEnv) (n : Nat) (es : List Expr) (cs : Calls) (vs : List Value) (rest : Calls) :=
  exists rows, Checked env rows /\ ApiEmbedding.quoted Evaluation.theory Evaluation.argsSlot
    (Evaluation.query rows n (codes es) (calls cs) (values vs) (calls rest))

private theorem finish {s t : RuntimeState} {rest : Calls}
    (frame : Consumes s t) (last : calls rest = calls t.remainingCalls) :
    {s with remainingCalls := rest} = t := by
  have same := ApiCode.list_injective Primitive.call_injective last
  rw [same]; exact frame.frame.symm

theorem eval_iff (env : EvalEnv) (n : Nat) (e : Expr) (s : RuntimeState) (v : Value) (rest : Calls) :
    Eval env n e s.remainingCalls v rest <->
      Expression noService env n e s v {s with remainingCalls := rest} := by
  simp only [Eval, ApiEmbedding.quoted_iff, Api.adequate]
  constructor
  . intro h
    let .intro xs (.intro ok proof) := h
    let .intro a (.intro u (.intro val (.intro last run))) := (decode ok n).1 e s _ _ proof
    rw [value_injective val, finish ((consumes env n).1 _ _ _ _ run) last]
    exact run
  . intro run
    exact ((encode env n).1 _ _ _ _ run).witness

theorem args_iff (env : EvalEnv) (n : Nat) (es : List Expr) (s : RuntimeState)
    (vs : List Value) (rest : Calls) :
    Args env n es s.remainingCalls vs rest <->
      Arguments noService env n es s vs {s with remainingCalls := rest} := by
  simp only [Args, ApiEmbedding.quoted_iff, Api.adequate]
  constructor
  . intro h
    let .intro xs (.intro ok proof) := h
    let .intro a (.intro u (.intro val (.intro last run))) := (decode ok n).2 es s _ _ proof
    rw [ApiCode.list_injective value_injective val, finish ((consumes env n).2 _ _ _ _ run) last]
    exact run
  . intro run
    exact ((encode env n).2 _ _ _ _ run).witness

end Gnosis.Verifier.Stream.Embedded
