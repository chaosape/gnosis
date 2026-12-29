import Verifier.StreamEquations

/-! Bidirectional checking for the R fragment. References only see the
current hypotheses. Rewriting uses R equality and congruence. -/
namespace Gnosis.Verifier.Reason

mutual
inductive Reference where
  | name (key : String)
  | first (p : Reference)
  | second (p : Reference)
  | reverse (p : Reference)
  | mp (fn : Reference) (arg : Evidence)
  | reduce (p : Reference) (steps : Steps)
inductive Evidence where
  | exact (p : Reference)
  | refl
  | intro (key : String) (body : Evidence)
  | pair (a b : Evidence)
  | left (p : Evidence)
  | right (p : Evidence)
  | absurd (p : Reference)
  | symm (p : Evidence)
  | rewrite (steps : Steps)
inductive Steps where
  | done
  | nilAppend (next : Steps)
  | appendNil (next : Steps)
  | assoc (next : Steps)
  | use (p : Reference) (next : Steps)
end

variable {h : Context}

structure Derived (h : Context) where
  formula : Formula
  proof : Proves h formula

abbrev Rewrite (h : Context) (x : Word) := { y : Word // Proves h (.eq x y) }
abbrev Rule (h : Context) := (x : Word) -> Option (Rewrite h x)

def rewriteOnce (rule : Rule h) (x : Word) : Option (Rewrite h x) :=
  match rule x with
  | some hit => some hit
  | none =>
    match x with
    | .append a b =>
      match rewriteOnce rule a with
      | some (.mk y eq) => some (.mk (.append y b) (eq.left b))
      | none =>
        match rewriteOnce rule b with
        | some (.mk y eq) => some (.mk (.append a y) (eq.right a))
        | none => none
    | _ => none

private def nilAppend : Rule h
  | .append .nil x => some (.mk x (.law (.nilAppend x)))
  | _ => none

private def appendNil : Rule h
  | .append x .nil => some (.mk x (.law (.appendNil x)))
  | _ => none

private def assoc : Rule h
  | .append (.append a b) c => some (.mk (.append a (.append b c)) (.law (.assoc a b c)))
  | _ => none

private def byEquality {a b : Word} (eq : Proves h (.eq a b)) : Rule h :=
  fun x => if same : a = x then some (.mk b (by rw [<- same]; exact eq)) else none

private def lookup (h : Context) (key : String) : Except String (Derived h) :=
  match found : h.find? (fun e => e.1 == key) with
  | none => .error s!"unknown proof reference '{key}'"
  | some (_,f) => .ok (.mk f (.hyp (List.mem_of_find?_eq_some found)))

private def reduce (h : Context) (x : Word) :
    List (Rule h) -> Except String (Rewrite h x)
  | [] => return .mk x .refl
  | step :: tail => do
    let some (.mk y eq) := rewriteOnce step x
      | throw s!"rewrite does not apply to {repr x}"
    let .mk z later <- reduce h y tail
    return .mk z (eq.trans later)

mutual
def Reference.infer (h : Context) : Reference -> Except String (Derived h)
  | .name key => lookup h key
  | .first p => do
    let .mk (.conj a _) d <- p.infer h | throw "first requires a conjunction"
    return .mk a (d.map fun _ e => .conjElimLeft e)
  | .second p => do
    let .mk (.conj _ b) d <- p.infer h | throw "second requires a conjunction"
    return .mk b (d.map fun _ e => .conjElimRight e)
  | .reverse p => do
    let .mk (.eq a b) d <- p.infer h | throw "reverse requires equality"
    return .mk (.eq b a) d.symm
  | .mp fn arg => do
    let .mk (.imp a b) d <- fn.infer h | throw "mp requires an implication"
    let .up e <- arg.check h a
    return .mk b (d.combine e fun _ proof arg => .impElim proof arg)
  | .reduce p steps => do
    let .mk (.eq a b) d <- p.infer h | throw "rewriteIn requires equality"
    let .mk y eq <- reduce h a (<- steps.rules h)
    return .mk (.eq y b) (eq.symm.trans d)

def Evidence.check (h : Context) (target : Formula) :
    Evidence -> Except String (PLift (Proves h target))
  | .exact p => do
    let d <- p.infer h
    if same : d.formula = target then return .up (by rw [<- same]; exact d.proof)
    throw s!"expected {repr target}, found {repr d.formula}"
  | .refl =>
    match target with
    | .eq a b =>
      if same : a = b then .ok (.up (by subst b; exact .refl))
      else .error "different operands in refl"
    | _ => .error "refl requires equality"
  | .intro key body =>
    match target with
    | .imp a b => do
      if h.any (fun e => e.1 == key) then throw s!"shadowed hypothesis '{key}'"
      let .up d <- body.check ((key,a) :: h) b
      return .up d.introImp
    | _ => .error "intro requires an implication"
  | .pair a b =>
    match target with
    | .conj x y => do
      let .up l <- a.check h x
      let .up r <- b.check h y
      return .up (l.combine r fun _ p q => .conjIntro p q)
    | _ => .error "pair requires a conjunction"
  | .left p =>
    match target with
    | .disj a _ => do
      let .up d <- p.check h a
      return .up (d.map fun _ e => .disjIntroLeft e)
    | _ => .error "left requires a disjunction"
  | .right p =>
    match target with
    | .disj _ b => do
      let .up d <- p.check h b
      return .up (d.map fun _ e => .disjIntroRight e)
    | _ => .error "right requires a disjunction"
  | .absurd p => do
    let .mk .bot d <- p.infer h | throw "absurd requires a proof of false"
    return .up (d.map fun _ e => .falseElim e)
  | .symm p =>
    match target with
    | .eq a b => do
      let .up d <- p.check h (.eq b a)
      return .up d.symm
    | _ => .error "symm requires equality"
  | .rewrite steps =>
    match target with
    | .eq a b => do
      let .mk y eq <- reduce h a (<- steps.rules h)
      if done : y = b then return .up (by subst b; exact eq)
      throw s!"equation unfinished at {repr y}, expected {repr b}"
    | _ => .error "rewrite requires equality"

def Steps.rules (h : Context) : Steps -> Except String (List (Rule h))
  | .done => return []
  | .assoc next => return assoc :: (<- next.rules h)
  | .appendNil next => return appendNil :: (<- next.rules h)
  | .nilAppend next => return nilAppend :: (<- next.rules h)
  | .use p next => do
    let .mk (.eq _ _) d <- p.infer h | throw "rewrite requires an equality"
    return byEquality d :: (<- next.rules h)
end

end Gnosis.Verifier.Reason
