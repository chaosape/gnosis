import Language.MemoryAllocator
import Language.ML

/-! Straight-line ML memory functions. Each binding evaluates its operands
before making a request. An alias copies only an address. Heap changes go
through the same allocator that defines the SL trace and finite context. -/
namespace Gnosis.Language.Memory.Source
open Gnosis.Libraries.Memory Allocator Tokens

inductive Datum where
  | addr (p : Address)
  | scalar (v : Value)

abbrev Env := List (Prod String Datum)

def fetch (e : Env) (x : String) := if x == "_" then none else (e.find? (fun pair => pair.1 == x)).map Prod.snd

def pointer (e : Env) (x : String) : Option Address := do
  let some (.addr p) := fetch e x | none
  return p

inductive Operand where
  | literal (v : Value)
  | localName (x : String)

def Operand.get (e : Env) : Operand -> Option Value
  | .literal v => some v
  | .localName x => do
    let some (.scalar v) := fetch e x | none
    return v

inductive Expr where
  | malloc (n : Nat)
  | calloc (count width : Nat)
  | realloc (x : String) (n : Nat)
  | free (x : String)
  | alias (x : String) (offset : Nat)
  | store (ty : Ty) (x : String) (v : Operand)
  | load (ty : Ty) (x : String) (n : Nat)

def Expr.cost : Expr -> Nat
  | .malloc n | .realloc _ n | .load _ _ n => n
  | .calloc c w => c*w
  | _ => 0

inductive Action where
  | pure (v : Datum)
  | call (op : Request) (result : Reply -> Option Datum)

def decode : Reply -> Option Datum
  | .address p => some (.addr p)
  | .done => some (.scalar .unit)
  | .bytes _ => none

def prepare (e : Env) : Expr -> Option Action
  | .malloc n => some (.call (.malloc n) decode)
  | .calloc c w => some (.call (.calloc c w) decode)
  | .realloc x n => do return .call (.realloc (<- pointer e x) n) decode
  | .free x => do return .call (.free (<- pointer e x)) decode
  | .alias x off => do
    let p <- pointer e x
    return .pure (.addr {p with offset := p.offset + off})
  | .store ty x arg => do
    let p <- pointer e x
    let v <- fromValue ty (<- arg.get e)
    return .call (.write p (emit v)) decode
  | .load ty x n => do
    let p <- pointer e x
    return .call (.read p n) fun r => do
      let .bytes bs := r | none
      return .scalar (erase (<- parse ty bs))

abbrev Body := List (Prod String Expr)

structure Outcome where
  value : Int64
  heap : Heap
  events : List Record

private def finish (e : Env) (h : Heap) (result : String) : Option Outcome := do
  let some (.scalar (.i64 v)) := fetch e result | none
  return .mk v h []

private def execute (limit : Nat) (x : String) (expr : Expr) (e : Env) (h : Heap)
    (next : Env -> Heap -> Option Outcome) : Option Outcome := do
  let bindValue := fun v => if x == "_" then e else (x,v) :: e
  match <- prepare e expr with
  | .pure v => next (bindValue v) h
  | .call op convert =>
    let (u,r) <- perform limit h op
    let v <- convert r
    let out <- next (bindValue v) u
    return {out with events := (op,r) :: out.events}

def run (limit : Nat) (result : String) : Body -> Env -> Heap -> Option Outcome
  | [], e, h => finish e h result
  | (x,expr) :: rest, e, h => execute limit x expr e h (run limit result rest)

theorem trace {limit result body e h out} (ok : run limit result body e h = some out) :
    TraceQuery limit h out.events out.heap := by
  rw [trace_iff]
  induction body generalizing e h out with
  | nil =>
    simp only [run,finish] at ok
    split at ok <;> simp at ok
    subst out
    rfl
  | cons binding rest ih =>
    let .mk x expr := binding
    simp only [run,execute,bind,Option.bind_eq_some_iff] at ok
    let .intro a (.intro _ done) := ok
    cases a with
    | pure v => exact ih done
    | call op convert =>
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
      let .intro pair (.intro move (.intro _ (.intro _ (.intro next (.intro tail eq)))) ) := done
      cases pair with
      | mk u r =>
        subst out
        exact (replay_cons ..).mpr (.intro u (.intro move (ih tail)))

structure Function where
  name : String
  param : String
  body : Body
  result : String

def Function.eval (f : Function) (limit : Nat) (input : Int64) :=
  run limit f.result f.body [(f.param,.scalar (.i64 input))] []

def Clean (h : Heap) := h.all Option.isNone = true

theorem cleanup {h : Heap} (empty : Clean h) (i : Nat) : lookup h i = none := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [lookup]
    cases hit : h[i]? with
    | none => rfl
    | some v =>
      have gone := List.all_eq_true.mp empty v (List.mem_of_getElem? hit)
      cases v <;> simp_all

theorem execution {f : Function} {limit input out} (ok : f.eval limit input = some out)
    (clean : Clean out.heap) :
    TraceQuery limit [] out.events out.heap /\
    (forall g d, (context []).Perm g -> (context out.heap).Perm d ->
      Path limit [] g out.events out.heap d) /\
    (forall id, lookup out.heap id = none) := by
  have query := trace ok
  exact .intro query (.intro (fun _ _ pre post => (path_iff pre post).mpr query) (cleanup clean))

/- The verifier accepts a projection of the common checked ML tree.
Reconstruct it before interpreting, including every effect and literal.
Pointer operations in this fragment always act on allocator addresses. -/
abbrev CoreExpr := Gnosis.Language.Expr

private def size (e : CoreExpr) : Option Nat :=
  match e with
  | .i64Lit n => some n.toUInt64.toNat
  | _ => none

private def byte : CoreExpr -> Option UInt8
  | .i32Lit n => if n.toUInt32.toNat <= 255 then some n.toUInt32.toUInt8 else none
  | _ => none

private def operand : CoreExpr -> Option Operand
  | .var x => some (.localName x)
  | .i32Lit n => some (.literal (.i32 n))
  | .i64Lit n => some (.literal (.i64 n))
  | .builtin (.memory (.octets _)) items => do return .literal (.bytes (<- items.mapM byte))
  | _ => none

def project : CoreExpr -> Option Expr
  | .builtin (.memory op) args => do
    match op, args with
    | .malloc, [n] => return .malloc (<- size n)
    | .calloc, [c,w] => return .calloc (<- size c) (<- size w)
    | .realloc, [.var x,n] => return .realloc x (<- size n)
    | .free, [.var x] => return .free x
    | .offset, [.var x,n] => return .alias x (<- size n)
    | .store32, [.var x,v] => return .store .i32 x (<- operand v)
    | .store64, [.var x,v] => return .store .i64 x (<- operand v)
    | .writeBytes, [.var x,v] => return .store .bytes x (<- operand v)
    | .readBytes, [.var x,n] => return .load .bytes x (<- size n)
    | .load32, [.var x] => return .load .i32 x 4
    | .load64, [.var x] => return .load .i64 x 8
    | _,_ => none
  | _ => none

def bodyOf : Stmt -> Option (Prod Body String)
  | .return (.var x) => some ([],x)
  | .bind x e tail => do
    let op <- project e
    let (body,result) <- bodyOf tail
    return ((x,op) :: body, result)
  | .effect e tail => do
    let op <- project e
    let (body,result) <- bodyOf tail
    return (("_",op) :: body, result)
  | _ => none

/-- Direct interpreter on the common ML statement tree for this fragment.
The operation semantics and the handling of the wildcard are shared. -/
def interpret (limit : Nat) : Stmt -> Env -> Heap -> Option Outcome
  | .return (.var x), e, h => finish e h x
  | .bind x value tail, e, h => do
    execute limit x (<- project value) e h (interpret limit tail)
  | .effect value tail, e, h => do
    execute limit "_" (<- project value) e h (interpret limit tail)
  | _, _, _ => none

/-- Equality includes rejection and the complete ordered allocator trace.
The initial heap and local environment are arbitrary. -/
theorem agreement {s : Stmt} {body : Body} {result : String}
    (ok : bodyOf s = some (body,result)) (limit : Nat) :
    interpret limit s = run limit result body := by
  induction s generalizing body with
  | bind x value tail ih | effect value tail ih =>
    cases h : project value with
    | none => simp [bodyOf,h] at ok
    | some op =>
      cases k : bodyOf tail with
      | none => simp [bodyOf,k,h] at ok
      | some pair =>
        let .mk ops v := pair
        simp [bodyOf,h,k] at ok
        cases ok.1
        cases ok.2
        funext e heap
        simp [interpret,h,ih k,run]
  | _ =>
    first
    | solve | simp [bodyOf] at ok
    | rename_i v
      cases v <;> simp [bodyOf] at ok
      cases ok.1
      cases ok.2
      rfl

private def literal : Operand -> Option CoreExpr
  | .localName x => some (.var x)
  | .literal (.i32 n) => some (.i32Lit n)
  | .literal (.i64 n) => some (.i64Lit n)
  | .literal (.bytes bs) => some (.builtin (.memory (.octets bs.length))
      (bs.map fun b => .i32Lit (.ofNat b.toNat)))
  | _ => none

private def wordSize (n : Nat) : CoreExpr := .i64Lit (.ofNat n)

def embed : Expr -> Option CoreExpr
  | .malloc n => some (.builtin (.memory .malloc) [wordSize n])
  | .calloc c w => some (.builtin (.memory .calloc) [wordSize c, wordSize w])
  | .realloc x n => some (.builtin (.memory .realloc) [.var x,wordSize n])
  | .free x => some (.builtin (.memory .free) [.var x])
  | .alias x n => some (.builtin (.memory .offset) [.var x,wordSize n])
  | .store .i32 x v => do return .builtin (.memory .store32) [.var x, <- literal v]
  | .store .i64 x v => do return .builtin (.memory .store64) [.var x, <- literal v]
  | .store .bytes x v => do return .builtin (.memory .writeBytes) [.var x, <- literal v]
  | .load .bytes x n => some (.builtin (.memory .readBytes) [.var x,wordSize n])
  | .load .i32 x 4 => some (.builtin (.memory .load32) [.var x])
  | .load .i64 x 8 => some (.builtin (.memory .load64) [.var x])
  | _ => none

def rebuild (result : String) : Body -> Option Stmt
  | [] => some (.return (.var result))
  | (x,e) :: rest => do
    let value <- embed e
    let body <- rebuild result rest
    return if x == "_" then .effect value body else .bind x value body

structure Checked (text : String) where
  program : Program
  fn : Function
  parsed : ML.parseProgram text = .ok program
  typed : checkProgram program = .ok ()
  named : fn.name = qualify program.moduleName program.entry
  exactBody : exists s, program.functions = [.mk program.entry [(fn.param,.i64)] .i64 s] /\
    bodyOf s = some (fn.body,fn.result) /\ rebuild fn.result fn.body = some s

theorem Checked.agreement {text : String} (v : Checked text) :
    exists s, v.program.functions = [.mk v.program.entry [(v.fn.param,.i64)] .i64 s] /\
      rebuild v.fn.result v.fn.body = some s /\
      forall limit input, interpret limit s [(v.fn.param,.scalar (.i64 input))] [] =
        v.fn.eval limit input := by
  let .intro s (.intro entry (.intro ok exactBody)) := v.exactBody
  exact .intro s (.intro entry (.intro exactBody (fun n _ => by rw [Source.agreement ok n]; rfl)))

def check (text : String) : Except String (Checked text) := do
  match h : ML.parseProgram text with
  | .error msg => throw msg
  | .ok p =>
    match typed : checkProgram p with
    | .error msg => throw msg
    | .ok () =>
      match found : p.functions with
      | [.mk name [(arg,.i64)] .i64 s] =>
        if arg == "_" || p.moduleName.isEmpty then throw "expected a namespace and named parameter"
        match view : bodyOf s with
        | none => throw "expected straight-line memory calls and a local result"
        | some (body,result) =>
          if result == "_" || body.isEmpty then throw "expected memory calls and a named result"
          if same : name = p.entry /\ rebuild result body = some s then
            return .mk p (.mk (qualify p.moduleName p.entry) arg body result) h typed rfl
              (.intro s (.intro (by rw [found,same.1]) (.intro view same.2)))
          throw "cannot reconstruct memory function"
      | _ => throw "expected one memory function of type i64 -> i64"

end Gnosis.Language.Memory.Source
