import Compiler.IRValidation
import Compiler.Frames

/-! Execute the decoded instructions. Entry is a linker input. Local
storage is a private finite bank. Services may reply with arbitrary
words, including values outside their declared result widths. -/
namespace Gnosis.Compiler.Machine.IR
open Blocks.Frames (Bank view set)

abbrev Registers := Nat -> Option Word

def write (regs : Registers) (dst : Option Nat) (w : Word) : Registers :=
  match dst with
  | none => regs
  | some n => fun i => if i = n then some w else regs i

def Atom.read (r : Registers) : Atom -> Option Word
  | .imm w => some w
  | .reg i => r i

def arguments (r : Registers) : Args -> Option (List Word)
  | [] => some []
  | (_,v) :: xs => do return (<- v.read r) :: (<- arguments r xs)

def address (x : Layout) (name : String) :=
  (x.slots.zipIdx.find? (fun p => p.1.1 == name)).map Prod.snd

def evaluate (x : Layout) (b : Bank) (r : Registers) : RHS -> Trace Word
  | .op op a v => Trace.read (do op.eval (<- a.read r) (<- v.read r))
  | .load s => Trace.read ((address x s.1).bind (view b))
  | .service name _ xs =>
    match arguments r xs with
    | none => .fault
    | some ws => .ask name ws Trace.done

def seek (n : Nat) : List Line -> Option (List Line)
  | [] => none
  | l :: ls => if l.labelId = some n then some ls else seek n ls

abbrev Continue := List Line -> Trace Word
abbrev Runner := Layout -> Bank -> Continue

def jump (x : Layout) (go : Continue) (n : Nat) : Trace Word :=
  match seek n x.code with
  | none => .fault
  | some ls => go ls

def setup (x : Layout) : List Line -> Nat -> List Word -> Bank -> Option Bank
  | [], _, [], b => some b
  | .parameter s i :: ls, n, w :: ws, b => do
    guard (i == n)
    let pos <- address x s.1
    setup x ls (n+1) ws (set b pos w)
  | _, _, _, _ => none

def enter (fn : Proc) (ws : List Word) : Option Bank := do
  let x := fn.layout
  let .store s (.imm w) :: ls := x.code | none
  let pos <- address x s.1
  setup x (ls.take fn.args.length) 0 ws (set (Array.replicate x.slots.length none) pos w)

def lookup (m : Module) (name : String) := m.find? (fun f => f.name == name)

def start (run : Runner) (fn : Proc) (ws : List Word) : Trace Word :=
  match enter fn ws with
  | none => .fault
  | some bank => run fn.layout bank (fn.layout.code.drop (fn.args.length+1))

def storeResult (run : Runner) (x : Layout) (b : Bank) (r : Registers) :
    Line -> Continue
  | .store slot v, tail =>
    match address x slot.1 with
    | none => .fault
    | some i => do
      let w <- Trace.read (v.read r)
      run x (set b i w) tail
  | _, _ => .fault

def dispatch (m : Module) (run : Runner) (name : String) (ws : List Word)
    (next : Word -> Trace Word) : Trace Word :=
  match lookup m name with
  | none => .fault
  | some fn => start run fn ws >>= next

def segment (m : Module) (run : Runner) (x : Layout) (b : Bank) :
    List Line -> Registers -> Trace Word
  | .assign dst rhs :: ls, r => do
    let w <- evaluate x b r rhs
    segment m run x b ls (write r dst w)
  | .ret _ v :: _, r => Trace.read (v.read r)
  | .jump n :: _, _ => jump x (run x b) n
  | .branch a i j :: _, r => do
    let w <- Trace.read (a.read r)
    match w with
    | .bit flag => if flag == 1 then jump x (run x b) i else jump x (run x b) j
    | _ => .fault
  | .call name binary a v dst :: l :: tail, r => do
    let u <- Trace.read (a.read r)
    let w <- Trace.read (v.read r)
    dispatch m run name (if binary then [u,w] else [u])
      (fun result => storeResult run x b (write r (some dst) result) l tail)
  | l :: ls, r => storeResult run x b r l ls
  | [], _ => .fault

def executeFrom (m : Module) : Nat -> Runner
  | 0 => fun _ _ _ => .timeout
  | j+1 => fun x b ls => segment m (executeFrom m j) x b ls (fun _ => none)

def execute (m : Module) (entry : String) (ws : List Word) (fuel : Nat) : Trace Word :=
  match lookup m entry with
  | none => .fault
  | some fn => start (executeFrom m fuel) fn ws

def run (text entry : String) (ws : List Word) (fuel : Nat) : Option (Trace Word) := do
  return execute (<- decode text) entry ws fuel

end Gnosis.Compiler.Machine.IR
