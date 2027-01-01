import Verifier.FrameExchange
import Verifier.SymbolicExpression

/-! The budget bounds proof construction around a block. A certified
block can consume an unbounded trace. Only equal code and matching
preconditions license an application of its summary. -/
namespace Gnosis.Verifier.Stream.Symbolic
open Gnosis.Language

inductive Outcome where
  | done (status : Term)
  | next (g : Cells)
  deriving DecidableEq

def Outcome.result (w : World) : Outcome -> EvalResult
  | .next g => .continued (frame w g)
  | .done k => .returned (k.val w)

def Outcome.pop : Outcome -> Outcome
  | .next g => .next g.tail
  | .done k => .done k

def Outcome.openScope : Outcome -> Bool
  | .next [] => false
  | _ => true

theorem Outcome.leave {o : Outcome} (w : World) (ok : o.openScope = true) :
    o.pop.result w = (o.result w).leaveScope := by
  cases o with
  | done => rfl
  | next g => cases g <;> first | contradiction | rfl

structure Proof (p : Program) (base : Cells) (d : Summary) (g : Cells) (t : Trace) (s : Stmt) where
  out : Outcome
  rest : Trace
  sound : forall w, Assumes base w -> d.Valid p w ->
    Runs p s (frame w g) (calls w t) (out.result w) (calls w rest)

variable {p : Program} {base g : Cells} {d : Summary} {t : Trace} {s : Stmt}

def Block.arrange (b : Block) (js : List Nat) : Block :=
  {b with before := Exchange.reorder js b.before, after := Exchange.reorder js b.after}

/-- Apply a local proof in a different scope order. The caller keeps
its exact tail, and the same exchanges apply to inputs and outputs. -/
theorem Block.Valid.exchange {b : Block} {js : List Nat} {w : World} {cs : Calls}
    (h : b.Valid p w cs) (pre : Exchange.allowed js b.before)
    (post : Exchange.allowed js b.after) : (b.arrange js).Valid p w cs := by
  intro tail rest ok
  have first := Exchange.lift pre (fun v => v.val w) tail.locals
  have path := Exchange.transport (env := extend w tail b.before) (js := js) first.1 (h tail rest ok)
  have eq {xs : Cells} (good : Exchange.allowed js xs) :
      Exchange.arrange js (extend w tail xs) = extend w tail (Exchange.reorder js xs) :=
    congrArg EvalEnv.mk (Exchange.lift good (fun v => v.val w) tail.locals).2
  rw [eq pre, eq post] at path
  exact path

private def applySummary (p : Program) (base : Cells) (d : Summary) (g : Cells)
    (b : Block) (all rest : Trace) (segment : World -> Calls)
    (split : forall w, calls w all = segment w ++ calls w rest)
    (valid : forall w, d.Valid p w -> b.Valid p w (segment w)) :
    Except String (Proof p base d g all b.code) := do
  let tail := g.drop b.before.length
  let js := Exchange.plan b.before (g.take b.before.length)
  if shape : Exchange.allowed js b.before = true /\ Exchange.allowed js b.after = true /\
      g = (b.arrange js).before ++ tail then
    if ok : Meets tail b.needs then
      return .mk (.next ((b.arrange js).after ++ tail)) rest (by
        intro w _ good
        have matchBlock := (valid w good).exchange shape.1 shape.2.1
        have path := matchBlock (frame w tail) (calls w rest) (meets w ok)
        rw [<- frame_append, <- frame_append, <- shape.2.2, <- split] at path
        exact path)
    throw "block inputs do not match the live frame"
  throw "block precondition fails"

private def useBlock (p : Program) (base : Cells) (d : Summary) (g : Cells) :
    (t : Trace) -> Except String (Proof p base d g t d.code)
  | .block :: t => applySummary p base d g d.main (.block :: t) t World.segment
      (fun _ => rfl) (fun _ h => h.1)
  | _ => .error "missing block application"

private def usePart (p : Program) (base : Cells) (d : Summary) (g : Cells)
    (i : Nat) (b : Block) (hit : d.parts[i]? = some b) (t : Trace) :
    Except String (Proof p base d g (.part i :: t) b.code) :=
  applySummary p base d g b (.part i :: t) t (fun w => w.extra i)
    (fun _ => rfl) (fun _ h => h.2 i b hit)

private def repeatStep {c : Expr} {r : Trace}
    (test : forall w, Assumes base w ->
      Calculates c (frame w g) (calls w t) (.bool true) (calls w r))
    (body : Proof p base d g r s) (fuel : Nat)
    (recur : (g : Cells) -> (t : Trace) -> Except String
      (Proof p base d g t (.whileDo c s (.discard .unit)))) :
    Except String (Proof p base d g t (.whileDo c s (.discard .unit))) :=
  match body with
  | .mk (.next g') more h => do
    let .mk (.next out) rest k <- recur g' more
      | throw "unexpected return from symbolic loop"
    return .mk (.next out) rest fun w ok valid =>
      (Iterates.step (test w ok) (h w ok valid)
        (show Iterates p c s (frame w g') _ (frame w out) _ from k w ok valid)).runs
  | _ => .error s!"unexpected return in symbolic loop at depth {fuel}"

abbrev Runner (p : Program) (base : Cells) (d : Summary) :=
  (g : Cells) -> (t : Trace) -> (s : Stmt) -> Except String (Proof p base d g t s)

/-- A function sees its formals, never the caller's other bindings. It
uses the same symbolic values and consumes the same service stream. -/
def formals (fn : Target) (a b : Term) : Cells :=
  match fn.second with
  | none => [(fn.first,a)]
  | some y => [(fn.first,a),(y,b)]

private def isolated (w : World) : World := { w with base := .mk [] }

private theorem localValue (w : World) : Term.val (isolated w) = Term.val w := by
  funext t
  cases t <;> rfl

private theorem localCalls (w : World) (cs : Trace) : calls (isolated w) cs = calls w cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => cases a <;> simp only [calls, ih, localValue] <;> rfl

private theorem localValid {w : World} (ok : d.Valid p w) : d.Valid p (isolated w) := by
  unfold Summary.Valid Block.Valid Satisfies extend at *
  simp only [localValue]
  exact ok

private theorem localFrame (fn : Target) (a b : Term) (w : World) :
    frame (isolated w) (formals fn a b) = fn.frame (a.val w) (b.val w) := by
  unfold frame extend
  simp only [formals, Target.frame, localValue]
  cases fn.second <;> rfl

/-- A checked callee consumes exactly its certified prefix. The
continuation can use any remaining calls, including another invocation. -/
structure CallRule (p : Program) where
  key : String
  fn : Target
  code : Stmt
  left : Value
  right : Value
  script : Calls
  status : Int32
  valid : forall rest, Runs p code (fn.frame left right)
    (script ++ rest) (.returned (.i32 status)) rest

abbrev Book (p : Program) := List (CallRule p)

structure Invocation (p : Program) (d : Summary) (fn : Target) (f : Stmt) (a b : Term) (t : Trace) where
  result : Term
  rest : Trace
  valid : forall w, d.Valid p w -> Runs p f (fn.frame (a.val w) (b.val w))
    (calls w t) (.returned (result.val w)) (calls w rest)

private def invoke (book : Book p) (callee : Runner p [] d) (fn : Target)
    (f : Stmt) (a b : Term) (t : Trace) : Except String (Invocation p d fn f a b t) := do
  if book.any (fun r => r.fn.name == fn.name) then
    match ht : t with
    | .reuse key cs :: rest =>
      let some rule := book.find? (fun r => r.key == key) | throw s!"unknown helper case {key}"
      if ok : fn = rule.fn /\ f = rule.code /\ a = .lit rule.left /\
          b = .lit rule.right /\ cs = rule.script then
        return .mk (.lit (.i32 rule.status)) rest (by
          intro w _
          rw [ht,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2]
          exact rule.valid _)
      throw s!"helper case {key} does not match '{fn.name}', arguments or body"
    | _ => throw s!"expected a verified case for '{fn.name}'"
  let .mk (.done value) more run <- callee (formals fn a b) t f
    | throw s!"helper '{fn.name}' must return"
  return .mk value more (by
    intro w valid
    have body := run (isolated w) (fun _ h => nomatch h) (localValid valid)
    simp only [localFrame, localCalls, Outcome.result, localValue] at body
    exact body)

private def walk (p : Program) (book : Book p) (base : Cells) (d : Summary) (n : Nat)
    (step : Runner p base d) (callee : Runner p [] d) (g : Cells) (t : Trace) :
    (s : Stmt) -> Except String (Proof p base d g t s)
| .return e => do
  let u <- calculate base g t e
  if width : u.term.check .i32 then
    return .mk (.done u.term) u.rest (by
      intro w ok _
      have h := u.sound w ok
      have typed := Term.typed width w
      simp only [Outcome.result]
      cases hv : u.term.val w <;> rw [hv] at typed h <;> first | contradiction | exact Runs.ret h)
  throw "expected i32 return code"
| .invoke fn a b x f k => do
  let l <- calculate base g t a
  let r <- calculate base g l.rest b
  let .mk value more run <- invoke book callee fn f l.term r.term r.rest
  let next <- step ((x,value) :: g) more k
  if openOk : next.out.openScope then
    return .mk next.out.pop next.rest (by
      intro w ok valid
      have body := run w valid
      rw [Outcome.leave w openOk]
      exact Runs.invoke (fn := fn) (r := next.out.result w) (l.sound w ok) (r.sound w ok)
        body (next.sound w ok valid))
  throw "unbalanced caller scope"
| .discard e => do
  let u <- calculate base g t e
  return .mk (.next g) u.rest (fun w ok _ => Runs.discard (u.sound w ok))
| .assign x e => do
  let u <- calculate base g t e
  if put : (set x u.term g).isSome then
    return .mk (.next (Option.get _ put)) u.rest
      (fun w ok _ => Runs.assign (u.sound w ok) (store w (Option.some_get put).symm))
  throw s!"write outside symbolic locals '{x}'"
| .bind x e b => do
  let u <- calculate base g t e
  let k <- step ((x,u.term) :: g) u.rest b
  if ok : k.out.openScope then
    return .mk k.out.pop k.rest (by
      intro w h valid
      rw [Outcome.leave w ok]
      exact Runs.bind (r := k.out.result w) x (u.sound w h) (k.sound w h valid))
  throw "unbalanced symbolic scope"
| .local x ty e b => do
  let u <- calculate base g t e
  if typed : u.term.check ty then
    let k <- step ((x,u.term) :: g) u.rest b
    if ok : k.out.openScope then
      return .mk k.out.pop k.rest (by
        intro w h valid
        rw [Outcome.leave w ok]
        exact Runs.slot (r := k.out.result w) x (u.sound w h) (Term.typed typed w) (k.sound w h valid))
  throw s!"invalid symbolic slot '{x}'"
| .seq a b => do
  let .mk (.next mid) more h <- step g t a | throw "early return in sequence"
  let k <- step mid more b
  return .mk k.out k.rest (fun w ok valid => Runs.seq (h w ok valid) (k.sound w ok valid))
| .effect e b => do
  let u <- calculate base g t e
  let k <- step g u.rest b
  return .mk k.out k.rest (fun w ok valid =>
    Runs.seq (s := .discard e) (t := b) (Runs.discard (p := p) (u.sound w ok)) (k.sound w ok valid))
| .ite c a b => do
  let .mk (.lit (.bool flag)) more h <- calculate base g t c | throw "unknown condition"
  let k <- step g more (if flag then a else b)
  return .mk k.out k.rest (fun w ok valid => Runs.branch (s := a) (t := b) (b := flag) (h w ok) (k.sound w ok valid))
| .whileDo c a (.discard .unit) => do
  let .mk (.lit (.bool flag)) more h <- calculate base g t c | throw "unknown loop guard"
  match flag, h with
  | false, hit => return .mk (.next g) more (fun w ok _ => (Iterates.done (p := p) (s := a) (hit w ok)).runs)
  | true, hit =>
    repeatStep hit (<- step g more a) n
      (fun env cs => step env cs (.whileDo c a (.discard .unit)))
| _ => throw "unsupported symbolic statement"

def deriveUsing (p : Program) (book : Book p) (base : Cells) (d : Summary) : Nat -> Runner p base d
  | 0 => fun _ _ _ => .error "symbolic proof depth exhausted"
  | n+1 => fun g t s =>
    match t with
    | .part i :: rest =>
      match hit : d.parts[i]? with
      | some b =>
        if same : s = b.code then do
          let proof <- usePart p base d g i b hit rest
          return Eq.mpr (congrArg (Proof p base d g (.part i :: rest)) same) proof
        else walk p book base d n (deriveUsing p book base d n) (deriveUsing p book [] d n) g (.part i :: rest) s
      | none => .error "unknown block reference"
    | other =>
      if same : s = d.code then do
        let proof <- useBlock p base d g other
        return Eq.mpr (congrArg (Proof p base d g other) same) proof
      else walk p book base d n (deriveUsing p book base d n) (deriveUsing p book [] d n) g other s

def derive (p : Program) := deriveUsing p []

def Returns (p : Program) (base : Cells) (d : Summary) (s : Stmt) (t : Trace) (k : Int32) :=
  forall w, Assumes base w -> d.Valid p w ->
    Runs p s w.base (calls w t) (.returned (.i32 k)) []

def check (p : Program) (base : Cells) (d : Summary) (s : Stmt) (t : Trace) (k : Int32)
    (depth : Nat) : Except String (PLift (Returns p base d s t k)) := do
  let .mk (.done (.lit (.i32 status))) [] h <- derive p base d depth [] t s
    | throw "expected a return and no remaining effects"
  if eq : status = k then
    return .up (by subst status; exact fun w ok valid => h w ok valid)
  throw s!"expected status {k}, got {status}"

end Gnosis.Verifier.Stream.Symbolic
