import Compiler.Named

/-! A separate flat representation of the selected function. It keeps
branch targets, local addresses and widths until after validation.
All stack declarations move to entry, including those under loops. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Gnosis.Language

inductive Line where
  | scalar (op : Scalar.Line)
  | store (dst : Local) (value : Scalar.Ref)
  | parameter (dst : Local) (index : Nat)
  | invoke (sym : Callee) (x y : Scalar.Ref) (result : Nat)
  | ret (result : Scalar.Ref)
  | label (id : Nat)
  | branch (test : Scalar.Ref) (yes no : Nat)
  | jump (dst : Nat)

def Line.text : Line -> String
  | .scalar op => op.text
  | .store c v => s!"  store {llvmType c.ty} {v.text}, ptr {c.pointer}"
  | .parameter c i => s!"  store {llvmType c.ty} %arg.{i}, ptr {c.pointer}"
  | .invoke sym x y n =>
    let args := if sym.binary then s!"i64 {x.text}, i64 {y.text}" else s!"i32 {x.text}"
    s!"  %t{n} = call i32 @{symbol sym.name}({args})"
  | .ret v => if v.ty == .unit then "  ret void" else s!"  ret {llvmType v.ty} {v.text}"
  | .label id => s!"L{id}:"
  | .branch x yes no => s!"  br i1 {x.text}, label %L{yes}, label %L{no}"
  | .jump dst => s!"  br label %L{dst}"

structure Fragment where
  locals : List Local
  lines : List Line
  nextLabel : Nat

def scalar (o : Scalar.Output) := o.code.map Line.scalar

def fall (b : Body) (target : Nat) : List Line :=
  if b.returns then [] else [.jump target]

def lower : Body -> Nat -> Fragment
  | .init c e k, n =>
    let t := lower k n
    .mk (c :: t.locals) (scalar e ++ .store c e.result :: t.lines) t.nextLabel
  | .put c e, n => .mk [] (scalar e ++ [.store c e.result]) n
  | .discard e, n => .mk [] (scalar e) n
  | .effect e k, n =>
    let t := lower k n
    .mk t.locals (scalar e ++ t.lines) t.nextLabel
  | .ret e, n => .mk [] (scalar e ++ [.ret e.result]) n
  | .cond e a b, n =>
    let yes := lower a (n+3)
    let no := lower b yes.nextLabel
    let join := n + 2
    let tail := if a.returns && b.returns then [] else [Line.label join]
    .mk (yes.locals ++ no.locals)
      (scalar e ++ [.branch e.result n (n+1),.label n] ++ yes.lines ++ fall a join ++
        [.label (n+1)] ++ no.lines ++ fall b join ++ tail) no.nextLabel
  | .loop e a b, n =>
    let body := lower a (n+3)
    let after := lower b body.nextLabel
    .mk (body.locals ++ after.locals)
      ([.jump n,.label n] ++ scalar e ++ [.branch e.result (n+1) (n+2),.label (n+1)] ++
        body.lines ++ fall a n ++ [.label (n+2)] ++ after.lines) after.nextLabel
  | .seq a b, n =>
    let x := lower a n
    if a.returns then x else
      let y := lower b x.nextLabel
      .mk (x.locals ++ y.locals) (x.lines ++ y.lines) y.nextLabel
  | .invoke sym a b c k, n =>
    let t := lower k n
    .mk (c :: t.locals) (scalar a ++ scalar b ++
      [.invoke sym a.result b.result b.next,.store c (.reg .i32 (.temp b.next))] ++ t.lines) t.nextLabel

def plan (f : Function) : Fragment :=
  let x := lower f.body 0
  let scratch : Local := .mk .i32 "%rng.scratch"
  let params := (cells f.params).reverse
  let setup := params.zipIdx.map fun (c,i) => Line.parameter c i
  .mk (scratch :: params ++ x.locals) (.store scratch (.lit .i32 (.w32 0)) :: setup ++ x.lines) x.nextLabel

def declaration (c : Local) := s!"  {c.pointer} = alloca {llvmType c.ty}"

def header (f : Function) :=
  let args := f.params.zipIdx.map fun (entry,i) => s!"{llvmType entry.2} %arg.{i}"
  "define " ++ llvmType f.result ++ " @" ++ symbol f.name ++
    "(" ++ String.intercalate ", " args ++ ") {"

def definition (f : Function) :=
  let x := plan f
  String.intercalate "\n" ([header f,"entry:"] ++ x.locals.map declaration ++
    x.lines.map Line.text ++ ["}",""])

def definitions (fs : List Function) := String.join (fs.map definition)

def Line.anchor : Line -> Option Nat
  | .label n => some n
  | _ => none

def Line.targets : Line -> List Nat
  | .jump n => [n]
  | .branch _ a b => [a,b]
  | _ => []

def Line.access : Line -> Option Local
  | .store c _ | .parameter c _ | .scalar (.mk _ (.load c)) => some c
  | _ => none

def Line.ends : Line -> Bool
  | .jump _ | .branch .. | .ret _ => true
  | _ => false

-- The entry label is implicit. Each terminator must be followed by
-- a label or by the end of the function, and only then may a label occur.
def blocks : Bool -> List Line -> Bool
  | closed, [] => closed
  | closed, x :: xs => (closed == x.anchor.isSome) && blocks x.ends xs

def size : Ty -> Nat
  | .bool => 1
  | .i32 | .u32 => 4
  | .i64 | .ptr => 8
  | _ => 0

def Fragment.labels (x : Fragment) := x.lines.filterMap Line.anchor

def Fragment.valid (x : Fragment) : Bool :=
  blocks false x.lines && decide x.labels.Nodup &&
  (x.lines.flatMap Line.targets).all x.labels.contains &&
  Scalar.distinct x.locals && x.locals.all (fun c => 0 < size c.ty) &&
  (x.lines.filterMap Line.access).all (fun c =>
    x.locals.any (fun slot => slot.pointer == c.pointer && slot.ty == c.ty)) &&
  decide (8 * x.locals.length <= 2^64)

def valid (f : Function) := (plan f).valid

end Gnosis.Compiler.Machine.Named.Flat
