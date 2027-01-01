import Libraries.Requests
import Verifier.StatementSafety
import Verifier.OperatorAgreement
import Logic.Reasoning.Higher.Replay

/-! A service proof has two independent parts. The first exhibits a
typed reply in SL. The second proves an R postcondition for every
reply and every successor allowed by that same SL service. -/
namespace Gnosis.Verifier.Stream.Statement.Request
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher
open Horn (Code dataTy encode)
open ApiEmbedding (bits Proved Label)

variable {R : Api.Slots} {S : Type} {p : Api.Program R} {i : Label R}
  {state : S -> Data} {step : S -> StreamCall -> S -> Prop} {s : S}
  {op : StreamOp} {args : List Value}

-- Unsupported return types have no rule in Requests.theory.
def tag : Gnosis.Language.Ty -> Nat
  | .unit => 0
  | .i32 => 2
  | .i64 => 3
  | _ => 1

def possible (p : Api.Program R) (i : Label R) (s : Data) (op : StreamOp) (args : List Value) :=
  ApiEmbedding.sequent (Requests.theory p i) Requests.enabled
    (Requests.query (tag op.signature.result) s (Primitive.request op args))

def TypedEnabled (step : S -> StreamCall -> S -> Prop) (s : S) (op : StreamOp)
    (args : List Value) :=
  exists v, valueOfType op.signature.result v = true /\ exists t, step s (.mk op args v) t

private theorem next (service : Agreement p i state step) (s : S) (op : StreamOp)
    (args : List Value) (v : Value) :
    (exists d, Api.Provable p i (Effects.packet (state s)
      (Primitive.call (.mk op args v)) d)) <-> exists t, step s (.mk op args v) t := by
  simp only [service.transition]
  rw [exists_comm]
  simp

theorem possible_iff (service : Agreement p i state step) (s : S) (op : StreamOp)
    (args : List Value) :
    Proved (possible p i (state s) op args) <-> TypedEnabled step s op args := by
  rw [possible, ApiEmbedding.sequent_iff, TypedEnabled]
  have choices : op.signature.result = .unit \/ op.signature.result = .i32 \/
      op.signature.result = .i64 := by cases op <;> decide
  rcases choices with unit | small | wide
  . rw [unit, tag, Requests.unit]
    refine (next service s op args .unit).trans ?_
    constructor
    . exact fun h => .intro .unit (.intro rfl h)
    . intro h
      let .intro v (.intro ok hit) := h
      cases v <;> first | contradiction | exact hit
  . rw [small, tag, Requests.i32]
    have signed (P : Data -> Data -> Prop) := withInt32 P
    simp only [Operators.Has] at signed
    rw [signed]
    constructor
    . intro h
      let .intro x hit := h
      exact .intro (.i32 x) (.intro rfl ((next service s op args (.i32 x)).mp hit))
    . intro h
      let .intro v (.intro ok hit) := h
      cases v <;> try contradiction
      rename_i x
      exact .intro x ((next service s op args (.i32 x)).mpr hit)
  . rw [wide, tag, Requests.i64]
    have signed (P : Data -> Data -> Prop) := withInt64 P
    simp only [Operators.Has] at signed
    rw [signed]
    constructor
    . intro h
      let .intro x hit := h
      exact .intro (.i64 x) (.intro rfl ((next service s op args (.i64 x)).mp hit))
    . intro h
      let .intro v (.intro ok hit) := h
      cases v <;> try contradiction
      rename_i x
      exact .intro x ((next service s op args (.i64 x)).mpr hit)

abbrev Post := Formula [dataTy,dataTy]

def transition (p : Api.Program R) (i : Label R) (s : Data) (op : StreamOp)
    (args : List Value) : Post :=
  let v : Code [dataTy,dataTy] := .var (.tail _ (.head _))
  let t : Code [dataTy,dataTy] := .var (.head _)
  ApiEmbedding.query p i (Horn.Algebra.pair (encode (bits s)) (Horn.Algebra.pair
    (Horn.Algebra.pair (encode (bits (Primitive.request op args))) v) t))

def atReply (q : Post) (v : Value) (t : Data) : Formula [] :=
  Formula.openAt (encode (bits t)) (q.sub (Subst.lift dataTy
    (Subst.inst (encode (bits (valueCode v))))))
private theorem imagePair {V W} (f : Subst V W) (x y : Code V) :
    Subst.image f (Horn.Algebra.pair x y) =
      Horn.Algebra.pair (Subst.image f x) (Subst.image f y) := rfl

theorem underReply (v t : Code []) :
    Subst.image (Subst.inst t) (Subst.image (Subst.lift dataTy (Subst.inst v))
      (.var (.tail dataTy (.head dataTy)))) = v := by
  change Subst.image (Subst.inst t) (v.rename (Logic.Reasoning.Ren.weaken dataTy)) = v
  rw [<- Subst.image_wk, Subst.image_comp]
  exact Subst.image_id v

theorem transition_iff (service : Agreement p i state step) (s : S) (op : StreamOp)
    (args : List Value) (v : Value) (t : S) :
    Proved (atReply (transition p i (state s) op args) v (state t)) <->
      step s (.mk op args v) t := by
  have eq : atReply (transition p i (state s) op args) v (state t) =
      ApiEmbedding.sequent p i (Effects.packet (state s)
        (Primitive.call (.mk op args v)) (state t)) := by
    simp only [atReply, transition, Formula.openAt, Formula.sub, ApiEmbedding.query,
      ApiEmbedding.tag, ApiEmbedding.sequent, Effects.packet, Primitive.call, bits, Horn.encode, imagePair,
      Horn.image_encode, underReply]
    rfl
  rw [eq, ApiEmbedding.sequent_iff, service.transition]
  exact .intro (fun h => by
    let .intro u (.intro same hit) := h
    rw [service.injective same]
    exact hit) (fun h => .intro _ (.intro rfl h))

def every (a q : Post) : Formula [] := .all dataTy (.all dataTy (.imp a q))

def goal (p : Api.Program R) (i : Label R) (s : Data) (op : StreamOp)
    (args : List Value) (q : Post) : Formula [] :=
  .conj (possible p i s op args) (every (transition p i s op args) q)

variable {a b q : Post}

/-- Combine two proofs under the same pair of eigenvariables. -/
theorem compose (ab : Logic.Reasoning.Higher.Derives .free [a] b) (bq : Logic.Reasoning.Higher.Derives .free [b] q) :
    Proved (every a q) := by
  exact .allI _ _ (.allI _ _ (.introImp _ _ (.applyImp b q
    (Inclusion.transport (.introImp b q bq) (fun h => nomatch h)) ab)))

theorem specialize (h : Proved (every a q)) (v : Value) (t : Data)
    (e : Proved (atReply a v t)) : Proved (atReply q v t) := by
  have first := Derives.allE _ _ (encode (bits (valueCode v))) h
  have second := Derives.allE _ _ (encode (bits t)) first
  exact .applyImp _ _ second e

theorem strongest (service : Agreement p i state step) :
    Proved (goal p i (state s) op args (transition p i (state s) op args)) <->
      TypedEnabled step s op args := by
  rw [<- possible_iff service]
  exact .intro (fun h => .first _ _ h)
    (fun h => .pair _ _ h (.allI _ _ (.allI _ _ (.introImp _ _ (.hyp _ (.head _))))))

def check (p : Api.Program R) (i : Label R) (s : Data) (op : StreamOp)
    (args : List Value) (q : Post) (evidence : Wire.Raw) :=
  Wire.replay (.mk .free [] [] (goal p i s op args q)) evidence

theorem check_iff {d : Data} :
    (exists raw, check p i d op args q raw = true) <-> Proved (goal p i d op args q) :=
  Wire.replay_iff _

variable {inv : S -> Prop} {post : Value -> S -> Prop}

/-- This bridge is a client obligation. It has no service transition
hypothesis. All facts about the reply must follow from the R post. -/
def Realizes (state : S -> Data) (op : StreamOp) (inv : S -> Prop)
    (post : Value -> S -> Prop) (q : Post) :=
  forall v t, Proved (atReply q v (state t)) ->
    valueOfType op.signature.result v = true /\ inv t /\ post v t

theorem outcomes (service : Agreement p i state step)
    (cert : Proved (goal p i (state s) op args q)) (conclude : Realizes state op inv post q) :
    Enabled step s op args /\
    forall v t, step s (.mk op args v) t ->
      valueOfType op.signature.result v = true /\ inv t /\ post v t := by
  let .intro v (.intro _ (.intro t hit)) := (possible_iff service ..).mp (.first _ _ cert)
  refine .intro (.intro v (.intro t hit)) ?_
  intro w u h
  exact conclude w u (specialize (.second _ _ cert) w _
    ((transition_iff service ..).mpr h))

theorem checked {raw : Wire.Raw} (service : Agreement p i state step) (before : inv s)
    (accept : check p i (state s) op args q raw = true)
    (conclude : Realizes state op inv post q) :
    Safe step inv post s (receive op args) := by
  have ok := outcomes service (Wire.replay_sound accept) conclude
  exact Safe.service before ok.1 ok.2

theorem stream {env : EvalEnv} {prog : Program} {es : List Expr}
    {r : List Value -> S -> Prop} (service : Agreement p i state step)
    (values : SafeArgs step inv prog env s es r)
    (requests : forall xs t, inv t -> r xs t ->
      exists pred, Proved (goal p i (state t) op xs pred) /\ Realizes state op inv post pred) :
    SafeExpr step inv prog env s (.stream op es) post := by
  apply SafeExpr.stream values
  . intro xs t before input
    let .intro _ (.intro cert conclude) := requests xs t before input
    exact (outcomes service cert conclude).1
  . intro xs t v u before input
    let .intro _ (.intro cert conclude) := requests xs t before input
    exact (outcomes service cert conclude).2 v u

end Gnosis.Verifier.Stream.Statement.Request
