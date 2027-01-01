import Compiler.Fuel

/-! Straight-line expressions for the block machine. Each instruction
defines one local temporary, numbered by its position within its block.
Right operands and later arguments may use fresh registers only. -/
namespace Gnosis.Compiler.Machine.Blocks
open Gnosis.Language

inductive Op where
  | lit (ty : Ty) (v : Word)
  | load (slot : Nat)
  | un (op : UnOp) (src : Nat)
  | bin (op : BinOp) (left right : Nat)
  | call (op : StreamOp) (args : List Nat)
  | trap

def fetch (r : Store) : List Nat -> Option (List Word)
  | [] => some []
  | i :: is => do return (<- r i) :: (<- fetch r is)

def Op.step (m r : Store) : Op -> Trace Word
  | .lit _ v => .done v
  | .load i => .read (m i)
  | .un op src => .read (do
      let v <- r src
      (unary op v (.w32 0) (.w64 0) (.ptr 0) (.bit 1)).eval)
  | .bin op a b => .read (do (binary op (<- r a) (<- r b)).eval)
  | .call sym args => match fetch r args with
    | none => .fault
    | some vs => .ask sym.signature.symbol vs Trace.done
  | .trap => .fault

variable {A : Type}

def steps (m : Store) : List Op -> Nat -> Store -> (Store -> Trace A) -> Trace A
  | [], _, r, k => k r
  | op :: ops, i, r, k => do
    let w <- op.step m r
    steps m ops (i+1) (store r i w) k

/-- The final instruction always defines the expression's result. -/
structure Chunk where
  pre : List Op
  final : Op

def Chunk.ops (a : Chunk) := a.pre ++ [a.final]
def Chunk.dst (a : Chunk) (i : Nat) := i + a.pre.length

mutual
def emit (i : Nat) : Term -> Chunk
  | .lit ty v => .mk [] (.lit ty v)
  | .load s => .mk [] (.load s)
  | .un op x =>
    let a := emit i x
    .mk a.ops (.un op (a.dst i))
  | .bin op x y =>
    let a := emit i x
    let j := i + a.ops.length
    let b := emit j y
    .mk (a.ops ++ b.ops) (.bin op (a.dst i) (b.dst j))
  | .call op args =>
    let (ops, refs) := emitArgs i args
    .mk ops (.call op refs)
  | .trap => .mk [] .trap

def emitArgs (i : Nat) : List Term -> Prod (List Op) (List Nat)
  | [] => ([],[])
  | x :: xs =>
    let a := emit i x
    let (ops,refs) := emitArgs (i + a.ops.length) xs
    (a.ops ++ ops, a.dst i :: refs)
end

theorem assoc {B C : Type} (t : Trace A) (f : A -> Trace B) (g : B -> Trace C) :
    ((t >>= f) >>= g) = (t >>= fun x => f x >>= g) := by
  change Trace.bind (Trace.bind t f) g = Trace.bind t _
  induction t with
  | ask _ _ _ ih =>
    simp only [Trace.bind, Bind.bind] at *
    exact congrArg _ (funext ih)
  | _ => rfl

theorem steps_append (m : Store) (xs ys : List Op) (i : Nat) (r : Store) (k : Store -> Trace A) :
    steps m (xs ++ ys) i r k =
      steps m xs i r (fun s => steps m ys (i + xs.length) s k) := by
  induction xs generalizing i r with
  | nil => simp [steps]
  | cons x xs ih =>
    simp only [List.cons_append, steps, List.length_cons]
    congr 1
    funext w
    rw [ih]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

def Keeps (i : Nat) (r s : Store) := forall j, j < i -> s j = r j

theorem Chunk.before (a : Chunk) (i : Nat) : a.dst i < i + a.ops.length := by
  simp [Chunk.dst, Chunk.ops]

private theorem finish (m r s : Store) (a : Chunk) (i : Nat) (k : Store -> Trace A)
    (q : Word -> Trace A) (old : Keeps i r s)
    (ok : forall t v, Keeps i r t -> t (a.dst i) = some v -> k t = q v) :
    steps m [a.final] (a.dst i) s k = (a.final.step m s >>= q) := by
  rw [steps]
  congr 1
  funext v
  apply ok
  . intro j lt
    have ne : Not (j = a.dst i) := by unfold Chunk.dst; omega
    simp [store, ne, old j lt]
  . simp [store]

mutual
/-- Equality of complete interaction trees, including bad loads, invalid
operand types, and every possible response to an external request. -/
theorem expression (m r : Store) (i : Nat) (e : Term)
    (k : Store -> Trace A) (q : Word -> Trace A)
    (ok : forall s v, Keeps i r s -> s ((emit i e).dst i) = some v -> k s = q v) :
    steps m (emit i e).ops i r k = (eval m e >>= q) := by
  unfold Chunk.ops
  rw [steps_append]
  cases e with
  | lit | load | trap =>
    rw [emit, steps, eval]
    exact finish m r r _ i k q (fun _ _ => rfl) ok
  | un op x =>
    rw [emit, eval]
    simp only [assoc]
    apply expression m r i x _ (fun v => (Trace.read
      (unary op v (.w32 0) (.w64 0) (.ptr 0) (.bit 1)).eval >>= q))
    intro s v old val
    rw [emit] at ok
    refine (finish m r s _ i k q old ok).trans ?_
    simp [Op.step, val]
  | bin op x y =>
    rw [emit, eval]
    simp only [assoc]
    simp only [steps_append]
    apply expression m r i x _ (fun v => eval m y >>= fun w =>
      Trace.read (binary op v w).eval >>= q)
    intro s v old left
    apply expression m s (i + (emit i x).ops.length) y _ (fun w =>
      Trace.read (binary op v w).eval >>= q)
    intro t w prior right
    rw [emit] at ok
    have keep : Keeps i r t := fun j h => (prior j (by omega)).trans (old j h)
    have first := (prior _ ((emit i x).before i)).trans left
    refine (finish m r t _ i k q keep ok).trans ?_
    simp [Op.step, first, right]
  | call op args =>
    rw [emit, eval]
    simp only [assoc]
    apply operands m r i args _ (fun vs => Trace.ask op.signature.symbol vs Trace.done >>= q)
    intro s vs old vals
    rw [emit] at ok
    refine (finish m r s _ i k q old ok).trans ?_
    simp [Op.step, vals]

theorem operands (m r : Store) (i : Nat) (es : List Term)
    (k : Store -> Trace A) (q : List Word -> Trace A)
    (ok : forall s vs, Keeps i r s -> fetch s (emitArgs i es).2 = some vs -> k s = q vs) :
    steps m (emitArgs i es).1 i r k = (arguments m es >>= q) := by
  cases es with
  | nil =>
    rw [emitArgs, steps, arguments]
    exact ok r [] (fun _ _ => rfl) rfl
  | cons e es =>
    rw [emitArgs, arguments]
    simp only [assoc, show forall vs : List Word, (Trace.done vs >>= q) = q vs from fun _ => rfl]
    simp only [steps_append]
    apply expression m r i e _ (fun v => arguments m es >>= fun vs => q (v :: vs))
    intro s v old val
    apply operands m s (i + (emit i e).ops.length) es _ (fun vs => q (v :: vs))
    intro t vs prior vals
    apply ok
    . exact fun j h => (prior j (by omega)).trans (old j h)
    . have first := (prior _ ((emit i e).before i)).trans val
      simp [emitArgs, fetch, first, vals]
end

end Gnosis.Compiler.Machine.Blocks
