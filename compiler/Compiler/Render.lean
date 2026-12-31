import Compiler.Replay

/-! Render the structured target using only numeric slot indices and
the shared instruction and control printers. Translation validation
compares definition text with the original typed AST compiler. -/
namespace Gnosis.Compiler.Machine
open Gnosis.Language

private def literal : Ty -> Word -> Gen Operand
  | .unit, .void => pure (.mk .unit "")
  | .bool, .bit v => pure (.mk .bool (if v == 1 then "true" else "false"))
  | .i32, .w32 v => pure (.mk .i32 (toString v.toInt))
  | .u32, .w32 v => pure (.mk .u32 (toString v.toNat))
  | .i64, .w64 v => pure (.mk .i64 (toString v.toInt))
  | .ptr, .ptr 0 => pure (.mk .ptr "null")
  | _, _ => throw "invalid scalar literal"

mutual
def renderTerm (slots : List Local) : Term -> Gen Operand
  | .lit ty v => literal ty v
  | .load i => do
    let some cell := slots[i]? | throw "unbound load"
    if cell.ty == .unit then return .mk .unit ""
    let v <- emitBinary s!"load {llvmType cell.ty}, ptr {cell.pointer}"
    return .mk cell.ty v
  | .un op x => do genUnary op (<- renderTerm slots x)
  | .bin op x y => do
    let a <- renderTerm slots x
    let b <- renderTerm slots y
    genBinary op a b
  | .call op args => do emitStream op (<- renderArgs slots args)
  | .trap => throw "unsupported scalar expression"

def renderArgs (slots : List Local) : List Term -> Gen (List Operand)
  | [] => pure []
  | x :: xs => do
    let v <- renderTerm slots x
    return v :: (<- renderArgs slots xs)
end

private def extend (slots : List Local) (i : Nat) (value : Operand) : Gen (List Local) := do
  if i != slots.length then throw "invalid slot extension"
  if value.ty == .unit then throw "cannot allocate void"
  let cell <- allocateLocal "" value.ty
  storeOperand value cell.pointer
  return slots ++ [cell]

def renderCmd (slots : List Local) : Cmd -> Gen Bool
  | .set i e k => do
    let more <- extend slots i (<- renderTerm slots e)
    renderCmd more k
  | .put i e => do
    let some cell := slots[i]? | throw "unbound store"
    let v <- renderTerm slots e
    if v.ty != cell.ty then throw "incorrect store width"
    storeOperand v cell.pointer
    return false
  | .discard e => do
    let _ <- renderTerm slots e
    return false
  | .effect e k => do
    let _ <- renderTerm slots e
    renderCmd slots k
  | .ret e => do
    let v <- renderTerm slots e
    if v.ty == .unit then emit "  ret void" else emit s!"  ret {llvmType v.ty} {v.value}"
    return true
  | .cond e a b => emitChoice (renderTerm slots e) (renderCmd slots a) (renderCmd slots b)
  | .loop e a b => emitLoop (renderTerm slots e) (renderCmd slots a) (renderCmd slots b)
  | .seq a b => do
    if <- renderCmd slots a then return true
    renderCmd slots b
  | .invoke sym a b i k => do
    let x <- renderTerm slots a
    let y <- renderTerm slots b
    if x.ty != .i64 || y.ty != .i64 then throw "invalid call widths"
    let v <- emitBinary s!"call i32 @{symbol sym}(i64 {x.value}, i64 {y.value})"
    let more <- extend slots i (.mk .i32 v)
    renderCmd more k
  | .trap => throw "unsupported statement"

def renderTable : List Proc -> Except String String
  | [] => .ok ""
  | f :: fs => do
    let out <- emitFunction f.name f.params f.result
      (fun locals => renderCmd (locals.map Prod.snd) f.body)
    return out.text ++ (<- renderTable fs)

def render (p : Code) : Except String String := do
  return moduleHeader ++ (<- renderTable p.table)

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
