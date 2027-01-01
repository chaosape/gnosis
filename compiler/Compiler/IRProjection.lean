import Compiler.Flat
import Compiler.IRValidation

/-! Translation validation. This side starts from selected instructions.
It uses no decimal rendering, spellings of opcodes, or text parsing. -/
namespace Gnosis.Compiler.Machine.IR
open Gnosis.Language
open Named.Flat (Fragment plan)

def width : Ty -> Ty
  | .u32 => .i32
  | t => t

def slot (c : Local) : Slot := (c.pointer,width c.ty)

def operand : Scalar.Ref -> Atom
  | .lit _ w => .imm w
  | .reg _ (.temp n) => .reg n
  | .reg _ (.effect _) => .imm .void

def argument (a : Scalar.Ref) := (width a.ty,operand a)

def operation : Instr Atom -> RHS
  | .slt32 x y => .op .slt32 x y
  | .sge32 x y => .op .sge32 x y
  | .eq32 x y => .op .eq32 x y
  | .sgt32 x y => .op .sgt32 x y
  | .sext x => .op .sext x (.imm .void)
  | .slt64 x y => .op .slt64 x y
  | .sgt64 x y => .op .sgt64 x y
  | .eqPtr x y => .op .eqPtr x y
  | .xor1 x y => .op .xor1 x y
  | .add32 x y => .op .add32 x y
  | .sub32 x y => .op .sub32 x y
  | .add64 x y => .op .add64 x y
  | .sub64 x y => .op .sub64 x y
  | .ule64 x y => .op .ule64 x y
  | .eq64 x y => .op .eq64 x y

def expression : Scalar.RHS -> RHS
  | .load c => .load (slot c)
  | .un op a => operation (unary op (operand a) (.imm (.w32 0)) (.imm (.w64 0))
      (.imm (.ptr 0)) (.imm (.bit 1)))
  | .bin op a b => operation (binary op (operand a) (operand b))
  | .call op args => .service op.signature.symbol (width op.signature.result) (args.map argument)

def dest : Scalar.Key -> Option Nat
  | .temp i => some i
  | .effect _ => none

def project : Named.Flat.Line -> Line
  | .scalar op => .assign (dest op.id) (expression op.rhs)
  | .store c a => .store (slot c) (operand a)
  | .parameter c i => .parameter (slot c) i
  | .invoke sym a b n => .call sym.name sym.binary (operand a) (operand b) n
  | .ret a => .ret (width a.ty) (operand a)
  | .branch a i j => .branch (operand a) i j
  | .label n => .label n
  | .jump n => .jump n

def lower (x : Fragment) : Layout := .mk (x.locals.map slot) (x.lines.map project)
def proc (f : Named.Function) : Proc :=
  .mk f.name (width f.result) (f.params.map fun a => width a.2) (lower (plan f))
def image (q : Named.Module) : Module := q.table.map proc

/-- A void call has no SSA result. The comparison permits arbitrary
reply words, so require no later read of such an erased result in the
non-void fragment. Internal calls always target i32 procedures. -/
def visible : Scalar.Ref -> Bool
  | .reg _ (.effect _) => false
  | _ => true

def observable : Scalar.RHS -> Bool
  | .load _ => true
  | .un _ x => visible x
  | .bin _ x y => visible x && visible y
  | .call _ xs => xs.all visible

def plain (q : Named.Module) : Named.Flat.Line -> Bool
  | .scalar op => observable op.rhs
  | .store _ a | .ret a | .branch a .. => visible a
  | .invoke sym a b _ => visible a && visible b &&
      (Named.find q sym.name).any (fun f => f.result == .i32)
  | _ => true

def supported (q : Named.Module) :=
  q.table.all (fun f => f.result == .unit || (plan f).lines.all (plain q))

def confirm (q : Named.Module) (ir : String) : Except String String :=
  if !supported q then .error "unavailable SSA value or internal call"
  else if decode ir = some (image q) then .ok ir
  else .error "decoded IR fails validation or disagrees with selected instructions"

theorem confirmed {q : Named.Module} {s ir : String} (ok : confirm q s = .ok ir) :
    s = ir /\ supported q /\ decode ir = some (image q) := by
  unfold confirm at ok
  split at ok
  . cases ok
  rename_i h
  split at ok
  . rename_i same
    have eq := Except.ok.inj ok
    subst ir
    exact .intro rfl (.intro (by simpa using h) same)
  cases ok

end Gnosis.Compiler.Machine.IR
