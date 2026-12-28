import Prover.Input

namespace Prover
open Logic.Reasoning
open Adequacy.Quantified
open Higher.Wire (emit readTokens render decode)

inductive Goal where
  | linear (e : File.Expected)
  | reasoning (c : Higher.Wire.Claim)

def Goal.level : Goal -> String
  | .linear _ => "sl"
  | .reasoning _ => "r"

def Goal.encode : Goal -> W
  | .linear e => toRaw (File.encode e)
  | .reasoning c => c.encode

def renderTree (w : W) := render (emit w [])

def Goal.text (g : Goal) := renderTree g.encode

def readClaim (level s : String) : Result Goal := do
  match level with
  | "sl" => return .linear (<- File.readExpected s)
  | "r" => return .reasoning (<- Higher.Wire.readExpected s)
  | _ => throw "use sl or r"

def Goal.envelope (g : Goal) (t : W) : W :=
  match g with
  | .linear _ => node 138 [g.encode] t
  | .reasoning _ => node 0 [num 0] t

def Goal.valid (g : Goal) (w : W) : Bool :=
  match g with
  | .linear e => File.check e (emit w [])
  | .reasoning c => Higher.Wire.verify c w

def Goal.accept (g : Goal) (t : W) : Result Unit :=
  require (g.valid (g.envelope t)) "checker rejected this step or one of its side conditions"

def Goal.readTree (g : Goal) (s : String) : Result W := do
  let w <- need (readTokens s >>= decode) "malformed evidence"
  require (g.valid w) "evidence fails against this goal"
  match g, w with
  | .linear _, .pair (.num 138) (.pair _ t) => return t
  | .reasoning _, .pair (.num 0) (.pair (.num 0) t) => return t
  | _, _ => throw "use a direct proof tree here"

structure Step where
  goals : List Goal
  assemble : List W -> Result W

def leaf (t : W) : Step := {goals := [], assemble := fun _ => pure t}
def unary (g : Goal) (f : W -> W) : Step :=
  {goals := [g], assemble := fun
    | [t] => pure (f t)
    | _ => throw "expected one subproof"}
def binary (g d : Goal) (f : W -> W -> W) : Step :=
  {goals := [g,d], assemble := fun
    | [t,u] => pure (f t u)
    | _ => throw "expected two subproofs"}

def Step.wrap (s : Step) (f : W -> W) : Step :=
  {s with assemble := fun ts => f <$> s.assemble ts}

structure Frame where
  parent : Goal
  rest : List Goal
  finished : List W
  assemble : List W -> Result W

inductive Work where
  | pending (current : Goal) (frames : List Frame)
  | complete (t : W)

def Work.goals : Work -> List Goal
  | .pending g fs => g :: fs.flatMap (fun f => f.rest)
  | .complete _ => []

-- Completed subtrees are checked immediately. A failed tactic leaves
-- the previous immutable state intact, including all earlier proofs.
def finish (g : Goal) (t : W) : List Frame -> Result Work
  | [] => do
    g.accept t
    return .complete t
  | f :: fs => do
    g.accept t
    match f.rest with
    | h :: rest => return .pending h ({f with finished := t :: f.finished, rest} :: fs)
    | [] =>
      let u <- f.assemble (t :: f.finished).reverse
      finish f.parent u fs

def Work.refine (w : Work) (s : Step) : Result Work := do
  let .pending g frames := w | throw "the proof is complete"
  match s.goals with
  | [] => finish g (<- s.assemble []) frames
  | h :: rest => return .pending h (.mk g rest [] s.assemble :: frames)

end Prover
