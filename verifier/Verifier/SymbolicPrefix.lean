import Verifier.SymbolicLoop

/-! Replay a silent prefix with a hole for a caller-supplied continuation.
No execution or termination of the continuation is required. -/
namespace Gnosis.Verifier.Stream.Symbolic.Silent
open Gnosis.Language

inductive Pad where
  | hole
  | test (e : Expr) (yes : Stmt) (more : Pad)
  | init (x : String) (ty : Ty) (e : Expr) (more : Pad)
  | step (s : Stmt) (more : Pad)

def Pad.plug (body : Stmt) : Pad -> Stmt
  | .hole => body
  | .test e yes more => .ite e yes (more.plug body)
  | .init x ty e more => .local x ty e (more.plug body)
  | .step s more => .seq s (more.plug body)

def take : Nat -> Stmt -> Option (Prod Pad Stmt)
  | 0, body => some (.hole,body)
  | n+1, .ite e yes b => (take n b).map fun r => (.test e yes r.1,r.2)
  | n+1, .local x ty e b => (take n b).map fun r => (.init x ty e r.1,r.2)
  | n+1, .seq a b => (take n b).map fun r => (.step a r.1,r.2)
  | _, _ => none

structure Checked (p : Program) (base g : Cells) (a : Pad) where
  out : Cells
  resume : forall w, Assumes base w -> skip.Valid p w ->
    forall body v rest, Runs p body (frame w out) w.suffix (.returned v) rest ->
      Runs p (a.plug body) (frame w g) w.suffix (.returned v) rest

def replay (p : Program) (base : Cells) : (g : Cells) -> (a : Pad) ->
    Except String (Checked p base g a)
  | g, .hole => .ok (.mk g (fun _ _ _ _ _ _ run => run))
  | g, .test e yes more => do
    let .mk (.lit (.bool false)) [.suffix] compute <- calculate base g [.suffix] e
      | throw "unexpected branch before continuation"
    let next <- replay p base g more
    return .mk next.out (by
      intro w ok valid body v rest run
      have h := compute w ok
      simp only [calls,List.append_nil,Term.val] at h
      exact Runs.branch (s := yes) (t := more.plug body) (b := false) h
        (next.resume w ok valid body v rest run))
  | g, .init x ty e more => do
    let .mk u [.suffix] compute <- calculate base g [.suffix] e
      | throw "effectful initialization"
    if typed : u.check ty then
      let next <- replay p base ((x,u) :: g) more
      return .mk next.out (by
        intro w ok valid body v rest run
        have h := compute w ok
        simp only [calls,List.append_nil] at h
        exact Runs.slot (r := .returned v) x h (Term.typed typed w)
          (next.resume w ok valid body v rest run))
    throw "ill-typed initialization"
  | g, .step s more => do
    let .mk (.next mid) [.suffix] step <- derive p base skip 512 g [.suffix] s
      | throw "expected a silent step"
    let next <- replay p base mid more
    return .mk next.out (by
      intro w ok valid body v rest run
      have h := step w ok valid
      simp only [calls,List.append_nil,Outcome.result] at h
      exact Runs.seq h (next.resume w ok valid body v rest run))

theorem Checked.continue {p : Program} {base g : Cells} {a : Pad}
    (h : Checked p base g a) (w : World) (ok : Assumes base w)
    {body : Stmt} {cs rest : Calls} {v : Value}
    (run : Runs p body (frame w h.out) cs (.returned v) rest) :
    Runs p (a.plug body) (frame w g) cs (.returned v) rest := by
  have pre : Assumes base (localWorld w w.base cs) := by
    intro row hit
    have eq : row.2.val (localWorld w w.base cs) = row.2.val w := by cases row.2 <;> rfl
    rw [eq]
    exact ok _ hit
  have resume := h.resume _ pre (empty ..) body v rest
  rw [fixed,fixed] at resume
  exact resume run

end Gnosis.Verifier.Stream.Symbolic.Silent
