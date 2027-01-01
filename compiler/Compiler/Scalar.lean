import Compiler.Temporaries
import Compiler.LLVM

/-! Select typed scalar instructions from numbered block operations.
Constants are used inline. A void service has an observable response in
the abstract interaction tree, but has no LLVM result name. -/
namespace Gnosis.Compiler.Machine.Scalar
open Gnosis.Language

inductive Key where
  | temp (n : Nat)
  | effect (position : Nat)
  deriving DecidableEq

abbrev Bank := Key -> Option Word
abbrev Memory := String -> Option Word

def distinct (slots : List Local) : Bool :=
  decide (slots.map Local.pointer).Nodup

inductive Ref where
  | lit (ty : Ty) (v : Word)
  | reg (ty : Ty) (id : Key)

def Ref.ty : Ref -> Ty
  | .lit t _ | .reg t _ => t

def Ref.read (b : Bank) : Ref -> Option Word
  | .lit _ w => some w
  | .reg _ id => b id

def literal : Ty -> Word -> Option String
  | .unit, .void => some ""
  | .bool, .bit v => some (if v == 1 then "true" else "false")
  | .i32, .w32 v => some (toString v.toInt)
  | .u32, .w32 v => some (toString v.toNat)
  | .i64, .w64 v => some (toString v.toInt)
  | .ptr, .ptr 0 => some "null"
  | _, _ => none

def Ref.text : Ref -> String
  | .lit t w => (literal t w).getD "<invalid>"
  | .reg _ (.temp n) => s!"%t{n}"
  | .reg _ (.effect _) => ""

inductive RHS where
  | load (cell : Local)
  | un (op : UnOp) (x : Ref)
  | bin (op : BinOp) (x y : Ref)
  | call (op : StreamOp) (args : List Ref)

def RHS.ty : RHS -> Ty
  | .load cell => cell.ty
  | .un op _ => op.resultType
  | .bin op _ _ => op.resultType
  | .call op _ => op.signature.result

def RHS.text : RHS -> String
  | .load cell => s!"load {llvmType cell.ty}, ptr {cell.pointer}"
  | .un op x => (unary op x.text "0" "0" "null" "true").render
  | .bin op x y => (binary op x.text y.text).render
  | .call op args =>
    let sig := op.signature
    let params := args.map (fun a => s!"{llvmType a.ty} {a.text}")
    s!"call {llvmType sig.result} @{sig.symbol}({String.intercalate ", " params})"

def readArgs (b : Bank) : List Ref -> Option (List Word)
  | [] => some []
  | x :: xs => do return (<- x.read b) :: (<- readArgs b xs)

def RHS.eval (mem : Memory) (b : Bank) : RHS -> Trace Word
  | .load cell => .read (mem cell.pointer)
  | .un op x => .read (do
      (unary op (<- x.read b) (.w32 0) (.w64 0) (.ptr 0) (.bit 1)).eval)
  | .bin op x y => .read (do (binary op (<- x.read b) (<- y.read b)).eval)
  | .call op args => match readArgs b args with
    | none => .fault
    | some ws => .ask op.signature.symbol ws Trace.done

structure Line where
  id : Key
  rhs : RHS

def Line.text (line : Line) : String :=
  match line.id with
  | .temp n => s!"  %t{n} = {line.rhs.text}"
  | .effect _ => "  " ++ line.rhs.text

def write (b : Bank) (id : Key) (w : Word) : Bank :=
  fun j => if j = id then some w else b j

def run {A : Type} (mem : Memory) : List Line -> Bank -> (Bank -> Trace A) -> Trace A
  | [], b, k => k b
  | line :: code, b, k => do
    let w <- line.rhs.eval mem b
    run mem code (write b line.id w) k

structure Layout where
  next : Nat
  loc : Nat -> Option Ref

def Layout.resolve (l : Layout) (b : Bank) : Store :=
  fun i => (l.loc i).bind (Ref.read b)

def refs (l : Layout) : List Nat -> Option (List Ref)
  | [] => some []
  | i :: is => do return (<- l.loc i) :: (<- refs l is)

inductive Action where
  | constant (t : Ty) (w : Word)
  | instruction (rhs : RHS)

def select (slots : List Local) (l : Layout) : Blocks.Op -> Option Action
  | .lit t w => if (literal t w).isSome then some (.constant t w) else none
  | .load i => do
    let c <- slots[i]?
    if c.ty == .unit then none else some (.instruction (.load c))
  | .un op i => do
    let x <- l.loc i
    if x.ty == op.argType then some (.instruction (.un op x)) else none
  | .bin op i j => do
    let x <- l.loc i
    let y <- l.loc j
    if x.ty == op.argType && y.ty == op.secondType then
      some (.instruction (.bin op x y)) else none
  | .call op args => do
    let xs <- refs l args
    if xs.map Ref.ty == op.signature.args then some (.instruction (.call op xs)) else none
  | .trap => none

def dest (l : Layout) (i : Nat) (c : RHS) : Key :=
  if c.ty = .unit then .effect i else .temp l.next

def Layout.add (l : Layout) (i : Nat) (a : Action) : Layout :=
  let put (v : Ref) := fun j => if j = i then some v else l.loc j
  match a with
  | .constant t w => .mk l.next (put (.lit t w))
  | .instruction c =>
    .mk (if c.ty = .unit then l.next else l.next+1) (put (.reg c.ty (dest l i c)))

structure Plan where
  code : List Line
  out : Layout

def lower (slots : List Local) : List Blocks.Op -> Nat -> Layout -> Option Plan
  | [], _, l => some (.mk [] l)
  | op :: ops, i, l => do
    let a <- select slots l op
    let p <- lower slots ops (i+1) (l.add i a)
    match a with
    | .constant _ _ => return p
    | .instruction c => return { p with code := .mk (dest l i c) c :: p.code }

structure Output where
  start : Nat
  code : List Line
  next : Nat
  result : Ref

def initial (start : Nat) : Layout := .mk start (fun _ => none)

def compile (slots : List Local) (start : Nat) (e : Term) : Option Output := do
  let a := Blocks.emit 0 e
  let p <- lower slots a.ops 0 (initial start)
  let r <- p.out.loc (a.dst 0)
  return .mk start p.code p.out.next r

end Gnosis.Compiler.Machine.Scalar
