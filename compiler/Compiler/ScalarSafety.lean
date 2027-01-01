import Compiler.NamedExecution

/-! Active memory and registers always contain words matching their
declared widths. A well-behaved service may choose any answer of the
declared result type. Timeout is allowed. Fault is not. -/
namespace Gnosis.Compiler.Machine.Scalar
open Gnosis.Language

def Has (t : Ty) (w : Word) : Prop := (t = .unit /\ w = .void) \/ Fits t w

def Signature : List Ty -> List Word -> Prop
  | [], [] => True
  | t :: ts, w :: ws => Has t w /\ Signature ts ws
  | _, _ => False

inductive Safe (result : Ty) : Trace Word -> Prop where
  | timeout : Safe result .timeout
  | done {w} : Has result w -> Safe result (.done w)
  | ask (op : StreamOp) {ws k} : Signature op.signature.args ws ->
      (forall w, Has op.signature.result w -> Safe result (k w)) ->
      Safe result (.ask op.signature.symbol ws k)

def Filled (ds : Definitions) (b : Bank) :=
  forall k t, List.Mem (k,t) ds -> exists w, b k = some w /\ Has t w

variable {m : Store} {slots : List Local} {mem : Memory} {ds : Definitions} {b : Bank}
  {result : Ty} {x : Ref} {id : Key} {w : Word} {t : Ty} {e : RHS}

theorem Has.fits (h : Has t w) (nonvoid : Not (t = .unit)) : Fits t w :=
  h.resolve_left (fun v => nonvoid v.1)

theorem Filled.more (h : Filled ds b) (fresh : forall ty, Not (List.Mem (id,ty) ds))
    (v : Has t w) : Filled ((id,t) :: ds) (write b id w) := by
  intro k ty hit
  cases hit with
  | head => exact .intro w (.intro (by simp [write]) v)
  | tail _ mem =>
    have ne : Not (k = id) := by intro eq; subst k; exact fresh _ mem
    simpa [write,ne] using h k ty mem

theorem Filled.read (h : Filled ds b) (ok : Known ds x) :
    exists v, x.read b = some v /\ Has x.ty v := by
  cases x with
  | reg ty k => exact h _ _ ok
  | lit ty v =>
    refine .intro v (.intro rfl ?_)
    cases ty <;> cases v <;> first | contradiction | exact .inr trivial | exact .inl (.intro rfl rfl)
    all_goals simp [Known,literal] at ok

theorem Filled.args (h : Filled ds b) (xs : List Ref)
    (ok : forall x, List.Mem x xs -> Known ds x) :
    exists vs, readArgs b xs = some vs /\ Signature (xs.map Ref.ty) vs := by
  induction xs with
  | nil => exact .intro [] (.intro rfl trivial)
  | cons x xs ih =>
    let .intro v (.intro hx val) := h.read (ok x (.head _))
    let .intro vs (.intro tail rest) := ih (fun _ hit => ok _ (.tail _ hit))
    exact .intro (v :: vs) (.intro (by simp [readArgs,hx,tail]) (.intro val rest))

private theorem unarySafe (op : UnOp) (v : Has op.argType w) :
    exists z, (unary op w (.w32 0) (.w64 0) (.ptr 0) (.bit 1)).eval = some z /\
      Has op.resultType z := by
  cases op <;> cases w <;> simp [Has,Fits,UnOp.argType] at v
  all_goals exact .intro _ (.intro rfl (.inr trivial))

private theorem binarySafe (op : BinOp) {u : Word}
    (x : Has op.argType u) (y : Has op.secondType w) :
    exists z, (binary op u w).eval = some z /\ Has op.resultType z := by
  cases op <;> cases u <;> simp [Has,Fits,BinOp.argType] at x
  all_goals cases w <;> simp [Has,Fits,BinOp.secondType,BinOp.argType] at y
  all_goals exact .intro _ (.intro rfl (.inr trivial))

theorem instruction (ready : Ready slots m mem) (h : Filled ds b)
    (ok : Legal slots ds e) {k : Word -> Trace Word}
    (next : forall v, Has e.ty v -> Safe result (k v)) :
    Safe result (e.eval mem b >>= k) := by
  cases e with
  | load c =>
    let .intro i hit := List.mem_iff_getElem?.mp ok.1
    let .intro v (.intro eq hv) := ready.load hit
    rw [RHS.eval,eq]
    exact next v (.inr hv)
  | un op x =>
    let .intro v (.intro eq fits) := h.read ok.1
    let .intro z (.intro val valid) := unarySafe (w := v) op (by rw [<- ok.2]; exact fits)
    simp only [RHS.eval,eq,bind,Option.bind,val]
    exact next z valid
  | bin op x y =>
    let .intro a (.intro ea left) := h.read ok.1
    let .intro u (.intro eb right) := h.read ok.2.1
    let .intro z (.intro val valid) := binarySafe (u := a) (w := u) op (by rw [<- ok.2.2.1]; exact left) (by rw [<- ok.2.2.2]; exact right)
    simp only [RHS.eval,ea,eb,bind,Option.bind,val]
    exact next z valid
  | call op xs =>
    let .intro vs (.intro eq sig) := h.args xs ok.1
    rw [RHS.eval,eq]
    exact .ask op (by rw [<- ok.2]; exact sig) next

theorem sequence (ready : Ready slots m mem) {n finish : Nat}
    {code : List Line} {final : Definitions} (order : Ordered slots n ds code finish final)
    (full : Filled ds b) {k : Bank -> Trace Word}
    (next : forall regs, Filled final regs -> Safe result (k regs)) :
    Safe result (run mem code b k) := by
  induction order generalizing b with
  | done => exact next b full
  | more legal fresh _ _ ih =>
    rw [run]
    exact instruction ready full legal (fun _ h => ih (full.more fresh h) next)

theorem expressionSafe (ready : Ready slots m mem) {term : Term} {out : Output}
    (selected : Named.Selected slots term out) {k : Named.Return}
    (next : forall w, Has out.result.ty w -> Safe result (k w)) :
    Safe result (Named.eval mem out k) := by
  let .intro _ compiled := selected
  let .intro final (.intro code ref) := ordered compiled
  refine sequence ready code (fun _ _ hit => nomatch hit) ?_
  intro regs full
  let .intro v (.intro eq ok) := full.read ref
  rw [eq]
  exact next v ok

end Gnosis.Compiler.Machine.Scalar
