import Compiler.IRProjection

/-! Render the structured target using only numeric slot indices and
the shared instruction and control printers. Translation validation
compares definition text with the original typed AST compiler. -/
namespace Gnosis.Compiler.Machine
open Gnosis.Language

def Scalar.Output.emit (out : Scalar.Output) (s : GenState) : Prod Operand GenState :=
  (.mk out.result.ty out.result.text, { s with
    nextTemp := out.next
    bodyRev := (out.code.map Scalar.Line.text).reverse ++ s.bodyRev })

def renderTerm (slots : List Local) (e : Term) : Gen Operand := fun s =>
  match Scalar.compile slots s.nextTemp e with
  | none => .error "invalid scalar operation, width or frame slot"
  | some out => .ok (out.emit s)

namespace Named

private def chunk (out : Scalar.Output) : Gen Operand := fun s =>
  if s.nextTemp = out.start then .ok (out.emit s) else .error "unexpected SSA name supply"

private def init (cell : Local) (v : Operand) : Gen Unit := do
  let actual <- allocateLocal "" v.ty
  if actual.pointer != cell.pointer || actual.ty != cell.ty then throw "wrong local declaration"
  storeOperand v cell.pointer

def printBody : Body -> Gen Bool
  | .init cell e k => do
    init cell (<- chunk e)
    printBody k
  | .put cell e => do
    storeOperand (<- chunk e) cell.pointer
    return false
  | .discard e => do
    let _ <- chunk e
    return false
  | .effect e k => do
    let _ <- chunk e
    printBody k
  | .ret e => do
    let v <- chunk e
    if v.ty == .unit then emit "  ret void" else emit s!"  ret {llvmType v.ty} {v.value}"
    return true
  | .cond e a b => emitChoice (chunk e) (printBody a) (printBody b)
  | .loop e a b => emitLoop (chunk e) (printBody a) (printBody b)
  | .seq a b => do
    if <- printBody a then return true
    printBody b
  | .invoke sym a b cell k => do
    let x <- chunk a
    let y <- chunk b
    let v <- match sym.binary, x.ty, y.ty with
      | false, .i32, .unit => emitBinary s!"call i32 @{symbol sym.name}(i32 {x.value})"
      | true, .i64, .i64 => emitBinary s!"call i32 @{symbol sym.name}(i64 {x.value}, i64 {y.value})"
      | _, _, _ => throw "invalid call widths"
    init cell (.mk .i32 v)
    printBody k

def printTable : List Function -> Except String String
  | [] => .ok ""
  | f :: fs => do
    let out <- emitFunction f.name f.params f.result (fun locals => do
      let key := fun c : Local => (c.pointer,c.ty)
      if locals.map (fun row => key row.2) != (cells f.params).map key then
        throw "parameter layout mismatch"
      printBody f.body)
    return out.text ++ (<- printTable fs)

def text (m : Module) : Except String String := do
  if !valid m then throw "invalid target entry, call signature, store or return"
  let printed <- printTable m.table
  if !m.table.all Flat.valid then throw "invalid flat control or stack layout"
  if printed != Flat.definitions m.table then throw "flat target differs from LLVM definitions"
  IR.confirm m (moduleHeader ++ printed)

end Named

def render (p : Code) : Except String String := do
  Named.text (<- Named.build p).code

def compareIR (code : Code) (text : String) : Except String Unit := do
  if (<- render code) != text then throw "slot lowering disagrees with LLVM definitions"

theorem compareIR_ok {code text} (h : compareIR code text = .ok ()) : render code = .ok text := by
  cases eq : render code with
  | error => simp [compareIR, eq, bind, Except.bind] at h
  | ok s =>
    by_cases same : s = text
    . rw [same]
    . simp [compareIR, eq, bind, Except.bind, same] at h

def checked (p : Program) : Except String String := do
  let text <- compileProgram p
  compareIR (lower p) text
  return text

theorem checked_ok {p text} (h : checked p = .ok text) :
    compileProgram p = .ok text /\ render (lower p) = .ok text := by
  cases eq : compileProgram p with
  | error => simp [checked, eq, bind, Except.bind] at h
  | ok s =>
    cases agree : compareIR (lower p) s with
    | error => simp [checked, eq, agree, bind, Except.bind] at h
    | ok u =>
      simp [checked, eq, agree, bind, Except.bind, pure, Except.pure] at h
      subst text
      exact .intro rfl (compareIR_ok agree)

end Gnosis.Compiler.Machine

namespace Gnosis.Compiler.Machine.Named
theorem decoded {m : Module} {s : String} (ok : text m = .ok s) :
    IR.supported m /\ IR.decode s = some (IR.image m) := by
  cases h : printTable m.table with
  | error =>
    simp [text,h,bind,Except.bind,throw] at ok
    split at ok <;> cases ok
  | ok out =>
    simp [text,h,bind,Except.bind,throw] at ok
    repeat' first | exact (IR.confirmed ok).2 | split at ok | cases ok
end Gnosis.Compiler.Machine.Named
