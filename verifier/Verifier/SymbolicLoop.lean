import Verifier.SymbolicPaths

/-! Checked loop edges have an arbitrary continuation. A path of
edges can be as long as needed. The budget applies only to the
construction of a single edge, never to the number of iterations. -/
namespace Gnosis.Verifier.Stream.Symbolic
open Gnosis.Language

theorem append (w : World) (a b : Trace) :
    calls w (a ++ b) = calls w a ++ calls w b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [calls, ih, List.append_assoc]

namespace Silent
variable {p : Program}

def localWorld (w : World) (env : EvalEnv) (rest : Calls) : World :=
  {w with base := env, segment := [], suffix := rest}

theorem fixed (g : Cells) (w : World) (env : EvalEnv) (rest : Calls) :
    frame (localWorld w env rest) g = extend w env g := by
  have eq : g.map (fun r => (r.1, r.2.val (localWorld w env rest))) =
      g.map (fun r => (r.1, r.2.val w)) := by
    apply List.map_congr_left
    intro row _
    cases row with | mk name term => cases term <;> rfl
  unfold frame extend
  rw [eq]
  rfl

def skip : Summary := .mk (.discard (.boolLit false)) [] [] [] []

theorem empty (w : World) (env : EvalEnv) (rest : Calls) : skip.Valid p (localWorld w env rest) :=
  .intro (fun _ _ _ => .discard .bool) (by intro i b h; simp [skip] at h)

end Silent

def Change (p : Program) (d : Summary) (body : Stmt) (g h : Cells) (t : Trace) :=
  forall w, d.Valid p w -> Runs p body (frame w g) (calls w t ++ w.suffix)
    (.continued (frame w h)) w.suffix

def change (p : Program) (d : Summary) (body : Stmt) (g h : Cells) (t : Trace)
    (book : Book p := []) :
    Except String (PLift (Change p d body g h t)) := do
  let .mk (.next out) [.suffix] valid <- deriveUsing p book [] d 512 g (t ++ [.suffix]) body
    | throw "loop body must continue after consuming the specified calls"
  if same : out = h then
    return .up (by
      subst out
      intro w ok
      have run := valid w (fun _ m => nomatch m) ok
      rw [append] at run
      simpa only [calls, List.append_nil, Outcome.result] using run)
  throw s!"loop invariant mismatch, expected {repr h}, got {repr out}"

-- Arbitrary typed states and observations. The invariant may depend
-- on the remaining input as well as the accumulated results.
inductive Chain {S : Type} (step : S -> Calls -> S -> Prop) : S -> Calls -> S -> Prop where
  | done {s} : Chain step s [] s
  | more {s u v cs tail} : step s cs u -> Chain step u tail v -> Chain step s (cs ++ tail) v

theorem Chain.loop {S : Type} {step : S -> Calls -> S -> Prop}
    {p : Program} {c : Expr} {b : Stmt} (inv : S -> EvalEnv)
    (edge : forall s cs u rest, step s cs u ->
      Calculates c (inv s) (cs ++ rest) (.bool true) (cs ++ rest) /\
      Runs p b (inv s) (cs ++ rest) (.continued (inv u)) rest)
    {s u cs} (path : Chain step s cs u) {rest}
    (stop : Calculates c (inv u) rest (.bool false) rest) :
    Iterates p c b (inv s) (cs ++ rest) (inv u) rest := by
  induction path with
  | done => exact .done stop
  | @more s u v cs tail h _ ih =>
    rw [List.append_assoc]
    let .intro guard body := edge s cs u (tail ++ rest) h
    exact .step guard body (ih stop)

/-- A pure loop test must leave every possible service suffix
intact, for every valuation and every caller frame. -/
def LoopGuard (g : Cells) (c : Expr) (b : Bool) :=
  forall (w : World) (env : EvalEnv) (cs : Calls),
    Calculates c (extend w env g) cs (.bool b) cs

def checkGuard (g : Cells) (c : Expr) (b : Bool) : Except String (PLift (LoopGuard g c b)) := do
  let .mk (.lit (.bool v)) [.suffix] sound <- calculate [] g [.suffix] c
    | throw "expected a pure Boolean test determined by the invariant"
  if same : v = b then
    return .up (by
      intro w env cs
      have h := sound (Silent.localWorld w env cs) (fun _ m => nomatch m)
      rw [Silent.fixed, calls, calls, List.append_nil] at h
      subst v
      exact h)
  throw s!"test evaluates to {v}"

/-- The entry owns only loops in its own continuation. A helper's
body belongs to the helper. Selection never skips a second match. -/
structure LoopSite where
  guard : Expr
  body : Stmt

def loopSites : Stmt -> List LoopSite
  | .local _ _ _ t | .bind _ _ t | .effect _ t | .invoke _ _ _ _ _ t => loopSites t
  | .seq a b | .ite _ a b => loopSites a ++ loopSites b
  | .whileDo c b t => .mk c b :: (loopSites b ++ loopSites t)
  | _ => []

def selectLoop (key : Option String) (s : Stmt) : Except String LoopSite :=
  let found := (loopSites s).filter fun site => key.all fun k => site.guard == .var k
  match found with
  | [site] => .ok site
  | [] => .error "unknown loop guard"
  | _ => .error "ambiguous loop selection"

def findLoop (key : String) (s : Stmt) : Option Stmt :=
  (selectLoop (some key) s).toOption.map LoopSite.body

end Gnosis.Verifier.Stream.Symbolic
