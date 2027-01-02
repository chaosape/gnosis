import Prover.Tactics

namespace Prover
open Logic.Reasoning

def parseGoal (line : String) : Result Goal := do
  match <- command line.trimAscii.toString with
  | [.atom "r",.atom m,.group env,.group h,c] => return .reasoning (<- R.start m env h c)
  | [.atom "sl",.atom m,.group env,.group h,c] => return .linear (<- Linear.start m env h c)
  | _ => throw "expected r or sl, mode, [scope], [assumptions], goal"

def rawView : W -> String
  | .num n => toString n
  | .pair a b => "(" ++ rawView a ++ " " ++ rawView b ++ ")"

def listView (f : W -> String) : W -> List String
  | .num 0 => []
  | .pair a b => f a :: listView f b
  | x => [rawView x]

def sortView : W -> String
  | .num 0 => "name"
  | .num 1 => "obj"
  | .num 2 => "code"
  | .pair a b => "(" ++ sortView a ++ " -> " ++ sortView b ++ ")"
  | x => rawView x

def rTerm : W -> String
  | .num i => s!"v{i}"
  | .pair (.num 0) (.num i) => s!"n{i}"
  | .pair (.num 1) (.pair a (.pair f x)) => showWord "app" [sortView a,rTerm f,rTerm x]
  | .pair (.num 2) x => showWord "lam" [rTerm x]
  | x => rawView x

def position : W -> Nat
  | .pair (.num 1) i => position i + 1
  | _ => 0

partial def typeView : W -> String
  | .num n => toString n
  | .pair (.num 0) (.pair a b) => "(" ++ typeView a ++ " -> " ++ typeView b ++ ")"
  | .pair (.num (k+1)) xs =>
    "(" ++ String.intercalate " " (s!"T{k}" :: listView typeView xs) ++ ")"
  | x => rawView x

def shapeView (a : W) := bracket (listView typeView a)

def linearTerm : W -> String
  | .pair (.num 0) i => s!"v{position i}"
  | .pair (.num 1) (.pair (.num i) ts) => showWord s!"c{i}" (listView typeView ts)
  | .pair (.num 2) (.pair _ (.pair f x)) => showWord "app" [linearTerm f,linearTerm x]
  | .pair (.num 3) (.pair a (.pair _ b)) => showWord "lam" [typeView a,linearTerm b]
  | x => rawView x

def historyView : W -> List String
  | .num 0 => []
  | .pair (.num k) (.pair _ (.pair t rest)) =>
    let decl := match k with
      | 1 => showWord "var" [typeView t]
      | 2 => showWord "fresh" [typeView t]
      | _ => showWord "pred" [shapeView t]
    decl :: historyView rest
  | x => [rawView x]

def linearView : W -> String
  | .pair (.num 0) (.num 11) => "one"
  | .pair (.num 0) (.num 12) => "top"
  | .pair (.num 0) (.num 13) => "zero"
  | .pair (.num 0) (.pair (.num 0) (.pair (.pair (.num p) _) xs)) =>
    showWord (label p) (listView linearTerm xs)
  | .pair (.num 0) (.pair (.num 1) (.pair _ (.pair x y))) =>
    showWord "=" [linearTerm x,linearTerm y]
  | .pair (.num 0) (.pair (.num 2) (.pair _ (.pair _ (.pair x y)))) =>
    showWord "fresh" [linearTerm x,linearTerm y]
  | .pair (.num 1) (.pair _ (.pair i xs)) =>
    showWord s!"P{position i}" (listView linearTerm xs)
  | .pair (.num 6) a => showWord "!" [linearView a]
  | .pair (.num 7) (.pair t b) => showWord "all" [typeView t,linearView b]
  | .pair (.num 8) (.pair t b) => showWord "ex" [typeView t,linearView b]
  | .pair (.num 9) (.pair t b) => showWord "nabla" [typeView t,linearView b]
  | .pair (.num 10) (.pair k b) => showWord "allP" [shapeView k,linearView b]
  | .pair (.num 11) (.pair k b) => showWord "exP" [shapeView k,linearView b]
  | .pair (.num n) (.pair a b) =>
    match [none,none,some "**",some "-o",some "&",some "+"][n]?.join with
    | some k => "(" ++ linearView a ++ " " ++ k ++ " " ++ linearView b ++ ")"
    | none => rawView (.pair (.num n) (.pair a b))
  | x => rawView x

def rView : W -> String
  | .num 0 => "bottom"
  | .pair (.num 1) (.pair (.num 0) (.pair (.num p) (.pair (.num 0) (.num 0)))) => label p
  | .pair (.num 1) (.pair t (.pair (.num p) x)) =>
    showWord "rel" [sortView t,toString p,rTerm x]
  | .pair (.num 2) (.pair t (.pair x y)) => showWord "eq" [sortView t,rTerm x,rTerm y]
  | .pair (.num 3) (.pair t (.pair x y)) => showWord "fresh" [sortView t,rTerm x,rTerm y]
  | .pair (.num 4) (.pair l r) => "(" ++ rView l ++ " and " ++ rView r ++ ")"
  | .pair (.num 5) (.pair l r) => "(" ++ rView l ++ " or " ++ rView r ++ ")"
  | .pair (.num 6) (.pair l r) => "(" ++ rView l ++ " -> " ++ rView r ++ ")"
  | .pair (.num 7) (.pair s r) => "(all " ++ sortView s ++ " " ++ rView r ++ ")"
  | .pair (.num 8) (.pair s r) => "(ex " ++ sortView s ++ " " ++ rView r ++ ")"
  | .pair (.num 9) b => "(nabla " ++ rView b ++ ")"
  | x => rawView x

def labels (g : Goal) : List String :=
  match g with
  | .linear e => (List.range e.claim.assumptions.length).map toString
  | .reasoning c => (List.range c.assumptions.length).map fun n => s!"h{n}"

def describe (g : Goal) (hs : List String) : String :=
  let (mode,scope,hyps,conclusion) := match g with
    | .linear e =>
      let c := e.claim
      (match c.mode with | .free => "free" | .full => "full",
       bracket (historyView (Linear.raw c.history)).reverse, c.assumptions.map (fun v => linearView (Linear.raw v)),
       linearView (Linear.raw c.goal))
    | .reasoning c =>
      (if c.mode = Logic.Reasoning.RMode.free then "free" else "full",
       bracket (c.scope.map (fun t => sortView (Higher.Wire.ty t))),
       c.assumptions.map (fun v => rView (Higher.Wire.formula v)), rView (Higher.Wire.formula c.goal))
  let names := (hs.zip hyps).map fun (x,a) => x ++ " = " ++ a
  s!"{g.level} {mode} scope {scope} {bracket names} |- {conclusion}"

structure State where
  work : Work
  names : List (List String)

def start (g : Goal) : State := .mk (.pending g []) [labels g]

def State.view (s : State) : String :=
  if s.names.isEmpty then "proof complete"
  else String.intercalate "\n" ((s.work.goals.zip s.names).zipIdx.map fun ((g,hs),i) =>
     s!"goal {i+1}  {describe g hs}")

abbrev Evidence := List (Prod String String)

def advance (s : State) (cmd : List Arg) (lib : Evidence := []) : Result State := do
  let .pending g _ := s.work | throw "proof complete"
  let hs :: more := s.names | throw "missing context"
  let (op,name) := match cmd with
    | [.atom "intro",.atom x] => ([Arg.atom "intro"],some x)
    | _ => (cmd,none)
  let step <- match op,g with
    | [.atom "use",.atom k],_ => do
      let proof <- need (lib.lookup k) s!"unknown certificate {k}"
      pure (leaf (<- g.readTree proof))
    | _,.linear e => Linear.tactic e op
    | _,.reasoning c => R.tactic c hs op
  let children <- step.goals.mapM fun child => do
    match child with
    | .linear _ =>
      require name.isNone "linear resources use occurrence indices"
      return labels child
    | .reasoning c =>
      let n := c.assumptions.length - hs.length
      if let some x := name then
        require (n == 1) "only an implication introduces a hypothesis name"
        require (!hs.contains x) s!"duplicate hypothesis {x}"
        return x :: hs
      let names := (List.range (hs.length + n)).map (fun i => s!"case{i}")
      let fresh := (names.filter (fun k => !hs.contains k)).take n
      return fresh ++ hs
  return .mk (<- s.work.refine step) (children ++ more)

structure Session where
  expected : Goal
  current : State
  library : Evidence := []
  past : List (Prod String State) := []

def session (g : Goal) (lib : Evidence := []) : Session :=
  {expected := g, current := start g, library := lib}

def Session.script (s : Session) := String.intercalate "\n" (s.past.reverse.map Prod.fst) ++ "\n"

def Session.next (s : Session) (line : String) : Result Session := do
  match <- command line.trimAscii.toString with
  | [] | [.atom "goals"] => return s
  | [.atom "undo"] =>
    let (_,prev) :: rest := s.past | throw "nothing to undo"
    return {s with current := prev, past := rest}
  | args =>
    return {s with current := <- advance s.current args s.library, past := (line,s.current) :: s.past}

def Session.replay (s : Session) (src : String) : Result Session := do
  let mut state := s
  for (line,i) in (src.splitOn "\n").zipIdx do
    state <- (state.next line).mapError fun m => s!"line {i+1}: {m}\n{state.current.view}"
  return state

def Session.evidence (s : Session) : Result String := do
  let .complete t := s.current.work | throw s!"unfinished proof\n{s.current.view}"
  s.expected.accept t
  return renderTree (s.expected.envelope t)

end Prover
