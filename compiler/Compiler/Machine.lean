import Compiler.Words
import Compiler.Dispatch

/-! Executable structured target. Slots are numbered from the bottom of
each frame. Scope exit costs no instructions. Each external request fixes
the symbol and all argument words before the reply is supplied. -/
namespace Gnosis.Compiler.Machine
open Gnosis.Language

structure Event where
  symbol : String
  args : List Word
  answer : Word
  deriving DecidableEq, Repr

def event (c : StreamCall) : Event :=
  .mk c.op.signature.symbol (c.args.map Word.encode) (Word.encode c.result)

def events (cs : List StreamCall) := cs.map event

inductive Trace (A : Type) where
  | done (x : A)
  | timeout
  | fault
  | ask (symbol : String) (args : List Word) (k : Word -> Trace A)

namespace Trace
variable {A B : Type}

def bind (t : Trace A) (k : A -> Trace B) : Trace B :=
  match t with
  | .done x => k x
  | .timeout => .timeout
  | .fault => .fault
  | .ask sym args next => .ask sym args (fun w => bind (next w) k)

instance : Pure Trace := .mk Trace.done
instance : Bind Trace := .mk bind

def read : Option A -> Trace A
  | some x => .done x
  | none => .fault

def follow (t : Trace A) : List Event -> Option (Trace A)
  | [] => some t
  | e :: es => match t with
    | .ask sym args k =>
      if sym = e.symbol && args = e.args then follow (k e.answer) es else none
    | _ => none

end Trace

abbrev Store := Nat -> Option Word

def store (m : Store) (i : Nat) (v : Word) : Store :=
  fun j => if j = i then some v else m j

def frame : List Word -> Store
  | [] => fun _ => none
  | w :: ws => store (frame ws) ws.length w

inductive Term where
  | lit (type : Ty) (w : Word)
  | load (i : Nat)
  | un (op : UnOp) (a : Term)
  | bin (op : BinOp) (a b : Term)
  | call (op : StreamOp) (args : List Term)
  | trap

mutual
def eval (m : Store) : Term -> Trace Word
  | .lit _ w => .done w
  | .load i => .read (m i)
  | .un op a => do
    let v <- eval m a
    .read (unary op v (.w32 0) (.w64 0) (.ptr 0) (.bit 1)).eval
  | .bin op a b => do
    let x <- eval m a
    let y <- eval m b
    .read (binary op x y).eval
  | .call op args => do
    let vs <- arguments m args
    .ask op.signature.symbol vs Trace.done
  | .trap => .fault

def arguments (m : Store) : List Term -> Trace (List Word)
  | [] => .done []
  | a :: rest => do
    let x <- eval m a
    let xs <- arguments m rest
    .done (x :: xs)
end

/-- Preserve arity when erasing formal names. Frame slots count from
the end of the parameter list, so the unit slot must be omitted. -/
structure Callee where
  name : String
  binary : Bool

def Callee.args (c : Callee) (x y : Word) :=
  if c.binary then [x,y] else [x]

inductive Cmd where
  | set (i : Nat) (rhs : Term) (k : Cmd)
  | put (i : Nat) (rhs : Term)
  | discard (e : Term)
  | effect (e : Term) (k : Cmd)
  | ret (e : Term)
  | cond (test : Term) (yes no : Cmd)
  | loop (test : Term) (body after : Cmd)
  | seq (a b : Cmd)
  | invoke (symbol : Callee) (a b : Term) (dst : Nat) (k : Cmd)
  | trap

structure Proc where
  name : String
  params : List (Prod String Ty)
  result : Ty
  body : Cmd

structure Code where
  entry : String
  table : List Proc

def find (p : Code) (name : String) := p.table.find? (fun f => f.name == name)

inductive Exit where
  | next (m : Store)
  | ret (v : Word)

def branch (w : Word) (yes no : Unit -> Trace Exit) : Trace Exit :=
  match w with
  | .bit b => if b == 1 then yes () else no ()
  | _ => .fault

def run (p : Code) : Nat -> Store -> Cmd -> Trace Exit
  | 0, _, _ => .timeout
  | f+1, m, c =>
    match c with
    | .set i e k => do
      let v <- eval m e
      run p f (store m i v) k
    | .put i e => do
      let v <- eval m e
      .done (.next (store m i v))
    | .discard e => do
      let _ <- eval m e
      .done (.next m)
    | .effect e k => do
      let _ <- eval m e
      run p f m k
    | .ret e => do
      let v <- eval m e
      .done (.ret v)
    | .cond test yes no => do
      let v <- eval m test
      branch v (fun _ => run p f m yes) (fun _ => run p f m no)
    | .loop test body after =>
      let rec repeatWhile (n : Nat) (st : Store) : Trace Exit :=
        match n with
        | 0 => .timeout
        | n+1 => do
          let v <- eval st test
          branch v (fun _ => do
            let out <- run p f st body
            match out with
            | .ret w => .done (.ret w)
            | .next st' => repeatWhile n st') (fun _ => run p f st after)
      repeatWhile f m
    | .seq a b => do
      let out <- run p f m a
      match out with
      | .ret w => .done (.ret w)
      | .next m' => run p f m' b
    | .invoke sym a b dst k => do
      let x <- eval m a
      let y <- eval m b
      match find p sym.name with
      | none => .fault
      | some callee => do
        let out <- run p f (frame (sym.args x y)) callee.body
        match out with
        | .next _ => .fault
        | .ret v => run p f (store m dst v) k
    | .trap => .fault

def execute (p : Code) (args : List Word) (fuel : Nat) : Trace Word :=
  match find p p.entry with
  | none => .fault
  | some fn => do
    let out <- run p fuel (frame args) fn.body
    match out with
    | .next _ => .fault
    | .ret v => .done v

def slot : List String -> String -> Option Nat
  | [], _ => none
  | x :: xs, y => if x == y then some xs.length else slot xs y

mutual
def term (ns : List String) : Expr -> Term
  | .var x => match slot ns x with
    | none => .trap
    | some i => .load i
  | .unit => .lit .unit .void
  | .boolLit v => .lit .bool (.bit (BitVec.ofBool v))
  | .i32Lit v => .lit .i32 (.w32 v.toBitVec)
  | .i64Lit v => .lit .i64 (.w64 v.toBitVec)
  | .u32Lit v => .lit .u32 (.w32 v.toBitVec)
  | .null => .lit .ptr (.ptr 0)
  | .unary op e => .un op (term ns e)
  | .binary op a b => .bin op (term ns a) (term ns b)
  | .stream op args => .call op (terms ns args)
  | .builtin .. => .trap

def terms (ns : List String) : List Expr -> List Term
  | [] => []
  | a :: rest => term ns a :: terms ns rest
end

def cmd (ns : List String) : Stmt -> Cmd
  | .bind x e k | .local x _ e k => .set ns.length (term ns e) (cmd (x :: ns) k)
  | .assign x e => match slot ns x with
    | none => .trap
    | some i => .put i (term ns e)
  | .discard e => .discard (term ns e)
  | .effect e k => .effect (term ns e) (cmd ns k)
  | .return e => .ret (term ns e)
  | .ite e a b => .cond (term ns e) (cmd ns a) (cmd ns b)
  | .whileDo e a b => .loop (term ns e) (cmd ns a) (cmd ns b)
  | .seq a b => .seq (cmd ns a) (cmd ns b)
  | .invoke t a b x _ k => .invoke (.mk t.name t.second.isSome) (term ns a) (term ns b) ns.length (cmd (x :: ns) k)
  | .unresolved => .trap

def proc (f : Function) : Proc :=
  .mk f.name f.params f.result (cmd (f.params.map Prod.fst) f.body)

def lower (p : Program) : Code := .mk p.entry (p.functions.map proc)

theorem lookup (p : Program) (sym : String) :
    find (lower p) sym = (lookupFunction p sym).map proc := by
  simp only [find, lower, lookupFunction, List.find?_map, Function.comp_def, proc]

theorem erase (s : Stmt) (ns : List String) : cmd ns (Dispatch.erase s) = cmd ns s := by
  induction s generalizing ns <;> simp only [Dispatch.erase, cmd, Option.isSome_map, *]

theorem dispatch (p : Program) : lower (Dispatch.lower p) = lower p := by
  simp only [lower, Dispatch.lower, List.map_map, Function.comp_def, proc, Dispatch.lowerFunction, erase]
  rfl

end Gnosis.Compiler.Machine
