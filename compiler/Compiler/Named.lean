import Compiler.Scalar

/-! Structured control over selected SSA instructions and named cells.
Only this target is consumed by the second LLVM printer. Selection
records the correspondence for each procedure while building it. -/
namespace Gnosis.Compiler.Machine.Named
open Gnosis.Language
open Scalar (Output distinct)

inductive Body where
  | init (cell : Local) (value : Output) (k : Body)
  | put (cell : Local) (value : Output)
  | discard (e : Output)
  | effect (e : Output) (k : Body)
  | ret (e : Output)
  | cond (test : Output) (yes no : Body)
  | loop (test : Output) (body after : Body)
  | seq (a b : Body)
  | invoke (sym : Callee) (x y : Output) (cell : Local) (k : Body)

def Body.returns : Body -> Bool
  | .init _ _ k | .effect _ k | .invoke _ _ _ _ k | .loop _ _ k => k.returns
  | .put .. | .discard .. => false
  | .ret .. => true
  | .cond _ a b => a.returns && b.returns
  | .seq a b => a.returns || b.returns

def Selected (slots : List Local) (e : Term) (out : Output) :=
  Exists fun n => Scalar.compile slots n e = some out

inductive Matches : List Local -> Cmd -> Body -> Prop where
  | init {slots c e o k rest} : Selected slots e o -> distinct (slots ++ [c]) = true ->
      Matches (slots ++ [c]) k rest ->
      Matches slots (.set slots.length e k) (.init c o rest)
  | put {slots i c e o} : slots[i]? = some c -> Selected slots e o ->
      Matches slots (.put i e) (.put c o)
  | discard {slots e o} : Selected slots e o -> Matches slots (.discard e) (.discard o)
  | effect {slots e o k rest} : Selected slots e o -> Matches slots k rest ->
      Matches slots (.effect e k) (.effect o rest)
  | ret {slots e o} : Selected slots e o -> Matches slots (.ret e) (.ret o)
  | cond {slots e o a b x y} : Selected slots e o -> Matches slots a x -> Matches slots b y ->
      Matches slots (.cond e a b) (.cond o x y)
  | loop {slots e o a b x y} : Selected slots e o -> Matches slots a x -> Matches slots b y ->
      Matches slots (.loop e a b) (.loop o x y)
  | seq {slots a b x y} : Matches slots a x -> Matches slots b y ->
      Matches slots (.seq a b) (.seq x y)
  | invoke {slots sym a b x y c k rest} :
      (exists n, Scalar.compile slots n a = some x /\ Scalar.compile slots x.next b = some y) ->
      distinct (slots ++ [c]) = true -> Matches (slots ++ [c]) k rest ->
      Matches slots (.invoke sym a b slots.length k) (.invoke sym x y c rest)

structure Plan (slots : List Local) (cmd : Cmd) where
  body : Body
  next : Nat
  valid : Matches slots cmd body

private def select (slots : List Local) (n : Nat) (e : Term) :
    Except String (Subtype (fun o => Scalar.compile slots n e = some o)) :=
  match Scalar.compile slots n e with
  | none => .error "invalid scalar operation, width or frame slot"
  | some o => .ok (.mk o rfl)

private def localAt (ty : Ty) (n : Nat) : Local := .mk ty s!"%t{n}"

def lower (slots : List Local) (n : Nat) : (cmd : Cmd) -> Except String (Plan slots cmd)
  | .set i e k => do
    let o <- select slots n e
    if o.val.result.ty == .unit then throw "cannot allocate void"
    let cell := localAt o.val.result.ty o.val.next
    if ok : i = slots.length /\ distinct (slots ++ [cell]) = true then
      let r <- lower (slots ++ [cell]) (o.val.next+1) k
      return .mk (.init cell o.val r.body) r.next (by rw [ok.1]; exact .init (.intro n o.property) ok.2 r.valid)
    throw "invalid slot extension"
  | .put i e => do
    match h : slots[i]? with
    | none => throw "unbound store"
    | some cell =>
      let o <- select slots n e
      if o.val.result.ty != cell.ty then throw "incorrect store width"
      return .mk (.put cell o.val) o.val.next (.put h (.intro n o.property))
  | .discard e => do
    let o <- select slots n e
    return .mk (.discard o.val) o.val.next (.discard (.intro n o.property))
  | .effect e k => do
    let o <- select slots n e
    let r <- lower slots o.val.next k
    return .mk (.effect o.val r.body) r.next (.effect (.intro n o.property) r.valid)
  | .ret e => do
    let o <- select slots n e
    return .mk (.ret o.val) o.val.next (.ret (.intro n o.property))
  | .cond e a b => do
    let o <- select slots n e
    if o.val.result.ty != .bool then throw "incorrect branch width"
    let x <- lower slots o.val.next a
    let y <- lower slots x.next b
    return .mk (.cond o.val x.body y.body) y.next (.cond (.intro n o.property) x.valid y.valid)
  | .loop e a b => do
    let o <- select slots n e
    if o.val.result.ty != .bool then throw "incorrect loop guard width"
    let x <- lower slots o.val.next a
    let y <- lower slots x.next b
    return .mk (.loop o.val x.body y.body) y.next (.loop (.intro n o.property) x.valid y.valid)
  | .seq a b => do
    let x <- lower slots n a
    let y <- lower slots x.next b
    return .mk (.seq x.body y.body) (if x.body.returns then x.next else y.next)
      (.seq x.valid y.valid)
  | .invoke sym a b i k => do
    let x <- select slots n a
    let y <- select slots x.val.next b
    let cell := localAt .i32 (y.val.next+1)
    if ok : i = slots.length /\ distinct (slots ++ [cell]) = true then
      let r <- lower (slots ++ [cell]) (y.val.next+2) k
      return .mk (.invoke sym x.val y.val cell r.body) r.next
        (by rw [ok.1]; exact .invoke (.intro n (.intro x.property y.property)) ok.2 r.valid)
    throw "invalid call destination"
  | .trap => .error "unsupported statement"

structure Function where
  name : String
  params : List (Prod String Ty)
  result : Ty
  body : Body

def cells (params : List (Prod String Ty)) : List Local :=
  (params.zipIdx.map (fun r => Local.mk r.1.2 s!"%p{r.2}")).reverse

structure Module where
  entry : String
  table : List Function

inductive Links : List Proc -> List Function -> Prop where
  | nil : Links [] []
  | cons {name params result cmd body fs gs} :
      distinct (cells params) = true -> Matches (cells params) cmd body -> Links fs gs ->
      Links (.mk name params result cmd :: fs) (.mk name params result body :: gs)

def table : (fs : List Proc) -> Except String (Subtype (Links fs))
  | [] => .ok (.mk [] .nil)
  | f :: fs => do
    if sep : distinct (cells f.params) then
      let r <- lower (cells f.params) 0 f.body
      let tail <- table fs
      return .mk (.mk f.name f.params f.result r.body :: tail.val) (.cons sep r.valid tail.property)
    throw "duplicate parameter cell"

structure Image (p : Code) where
  code : Module
  entry : code.entry = p.entry
  linked : Links p.table code.table

def build (p : Code) : Except String (Image p) := do
  let fs <- table p.table
  return .mk (.mk p.entry fs.val) rfl fs.property

def find (p : Module) (name : String) :=
  p.table.find? (fun f => f.name == name)

def linked (p : Module) (sym : Callee) (a b : Ty) : Bool :=
  match find p sym.name with
  | none => false
  | some callee => callee.result == .i32 &&
      if sym.binary then a == .i64 && b == .i64 && callee.params.map Prod.snd == [.i64,.i64]
      else a == .i32 && b == .unit && callee.params.map Prod.snd == [.i32]

def Body.typed (p : Module) (result : Ty) : Body -> Bool
  | .init c e k => c.ty != .unit && e.result.ty == c.ty && k.typed p result
  | .put c e => c.ty != .unit && e.result.ty == c.ty
  | .discard _ => true
  | .effect _ k => k.typed p result
  | .ret e => e.result.ty == result
  | .cond e a b | .loop e a b =>
    e.result.ty == .bool && a.typed p result && b.typed p result
  | .seq a b => a.typed p result && b.typed p result
  | .invoke sym x y c k =>
    c.ty == .i32 && linked p sym x.result.ty y.result.ty && k.typed p result

def valid (p : Module) :=
  (find p p.entry).isSome && p.table.all (fun f => f.body.typed p f.result && f.body.returns)

end Gnosis.Compiler.Machine.Named
