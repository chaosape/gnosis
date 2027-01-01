import Compiler.ScalarFrame

/-! Execute selected instructions with a fresh private memory per call.
A scalar chunk has no live incoming virtual registers. The two
continuations distinguish falling through from returning a value. -/
namespace Gnosis.Compiler.Machine.Named
open Scalar (Output Memory put)

abbrev Next := Memory -> Trace Word
abbrev Return := Word -> Trace Word

def eval (mem : Memory) (out : Output) (ret : Return) : Trace Word :=
  Scalar.run mem out.code (fun _ => none)
    (fun b => Trace.read (out.result.read b) >>= ret)

def arguments (f : Function) (args : List Word) :=
  Scalar.install (fun _ => none) (cells f.params) args.reverse

def choose (w : Word) (yes no : Unit -> Trace Word) : Trace Word :=
  match w with
  | .bit b => if b == 1 then yes () else no ()
  | _ => .fault

def run (p : Module) : Nat -> Memory -> Body -> Next -> Return -> Trace Word
  | 0, _, _, _, _ => .timeout
  | f+1, mem, cmd, next, ret =>
    match cmd with
    | .init c e k => eval mem e fun w => run p f (put mem c w) k next ret
    | .put c e => eval mem e fun w => next (put mem c w)
    | .discard e => eval mem e fun _ => next mem
    | .effect e k => eval mem e fun _ => run p f mem k next ret
    | .ret e => eval mem e ret
    | .cond e a b => eval mem e fun w =>
      choose w (fun _ => run p f mem a next ret) (fun _ => run p f mem b next ret)
    | .loop e body after =>
      let rec repeatWhile (n : Nat) (st : Memory) : Trace Word :=
        match n with
        | 0 => .timeout
        | n+1 => eval st e fun w =>
          choose w (fun _ => run p f st body (repeatWhile n) ret)
            (fun _ => run p f st after next ret)
      repeatWhile f mem
    | .seq a b => run p f mem a (fun st => run p f st b next ret) ret
    | .invoke sym a b c k =>
      eval mem a fun x => eval mem b fun y =>
        match find p sym.name with
        | none => .fault
        | some callee =>
          run p f (arguments callee (sym.args x y)) callee.body (fun _ => .fault)
            (fun w => run p f (put mem c w) k next ret)

def execute (p : Module) (args : List Word) (fuel : Nat) : Trace Word :=
  match find p p.entry with
  | none => .fault
  | some f => run p fuel (arguments f args) f.body (fun _ => .fault) Trace.done

end Gnosis.Compiler.Machine.Named
