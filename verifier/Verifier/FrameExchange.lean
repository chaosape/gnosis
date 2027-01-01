import Verifier.StreamControl

/-! Exchange two adjacent, differently named local bindings. The depth
counts bindings above the pair. A callee gets its own unchanged frame. -/
namespace Gnosis.Verifier.Stream.Exchange
open Gnosis.Language
open Gnosis.Libraries.Control (Script)

abbrev Slots (a : Type) := List (Prod String a)

def turn {a} : Nat -> Slots a -> Slots a
  | 0, x :: y :: xs => y :: x :: xs
  | n+1, x :: xs => x :: turn n xs
  | _, xs => xs

def legal {a} : Nat -> Slots a -> Bool
  | 0, x :: y :: _ => x.1 != y.1
  | n+1, _ :: xs => legal n xs
  | _, _ => false

def atEnv (n : Nat) (env : EvalEnv) : EvalEnv := .mk (turn n env.locals)

private theorem read (n : Nat) (xs : Slots Value) (ok : legal n xs) (x : String) :
    (atEnv n (.mk xs)).lookup? x = (EvalEnv.mk xs).lookup? x := by
  unfold EvalEnv.lookup? atEnv
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => contradiction
    | (a,_) :: (b,_) :: _ =>
      simp only [legal, bne_iff_ne] at ok
      by_cases ha : a = x
      . subst x
        simp [turn, List.find?, Ne.symm ok]
      . simp [turn, List.find?, beq_eq_false_iff_ne.mpr ha]
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      by_cases h : y.1 = x
      . simp [turn, List.find?, h]
      . simpa [turn, List.find?, beq_eq_false_iff_ne.mpr h] using ih ys ok

private theorem write (n : Nat) (xs : Slots Value) (ok : legal n xs) (x : String) (v : Value) :
    (EvalEnv.assign.go x v (turn n xs) = (EvalEnv.assign.go x v xs).map (turn n)) /\
    (forall ys, EvalEnv.assign.go x v xs = some ys -> legal n ys) := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => contradiction
    | (a,u) :: (b,w) :: rest =>
      simp only [legal, bne_iff_ne] at ok
      by_cases ha : a = x
      . subst x
        simp [turn, EvalEnv.assign.go, Ne.symm ok, legal, ok]
      . by_cases hb : b = x
        . subst x
          simp [turn, EvalEnv.assign.go, ha, legal]
        . cases h : EvalEnv.assign.go x v rest <;>
            simp [turn, EvalEnv.assign.go, ha, hb, h, legal, ok]
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have step := ih ys ok
      by_cases h : y.1 = x
      . simp [turn, EvalEnv.assign.go, h, legal, show legal n ys from ok]
      . cases e : EvalEnv.assign.go x v ys with
        | none => simp [turn, EvalEnv.assign.go, h, step.1, e]
        | some zs => simp [turn, EvalEnv.assign.go, h, step.1, e, legal, step.2 zs e]

private theorem update {env out : EvalEnv} {x v n}
    (ok : legal n env.locals) (w : Local.Write env x v out) :
    Local.Write (atEnv n env) x v (atEnv n out) /\ legal n out.locals := by
  rw [Local.write_iff] at w
  rw [Local.write_iff]
  have h := write n _ ok x v
  unfold EvalEnv.assign at w
  cases e : EvalEnv.assign.go x v env.locals with
  | none => simp [e] at w
  | some ys =>
    simp [e] at w
    subst out
    exact .intro (by simp [EvalEnv.assign, atEnv, h.1, e]) (h.2 _ e)

private theorem expr (n : Nat) (env : EvalEnv) (ok : legal n env.locals) (k : Nat) :
    (forall e s v t, Expression noService (atEnv n env) k e s v t <->
      Expression noService env k e s v t) /\
    (forall es s vs t, Arguments noService (atEnv n env) k es s vs t <->
      Arguments noService env k es s vs t) := by
  have same : forall x, (atEnv n env).lookup? x = env.lookup? x := read n env.locals ok
  induction k with
  | zero =>
    constructor
    . intros; rfl
    . intro es; cases es <;> intros <;> rfl
  | succ k ih =>
    constructor
    . intro e s v t
      cases e <;> simp only [Expression, Local.read_iff, same, ih.1, ih.2]
    . intro es s vs t
      cases es <;> simp only [Arguments, ih.1, ih.2]

private theorem quoted {n env e cs v rest} (ok : legal n (EvalEnv.locals env))
    (h : QuotedExpression e env cs v rest) : QuotedExpression e (atEnv n env) cs v rest := by
  let .intro k he := (quotedExpression_iff ..).mp h
  exact Calculates.quoted (.intro k (((expr n env ok k).1 ..).mpr he))

def point (n : Nat) (x : Point) : Point :=
  (match x.1 with
  | .continued env => .continued (atEnv n env)
  | .saved env inner => .saved (atEnv n env) inner
  | .returned v => .returned v, x.2)

def ready (n : Nat) (x : Point) : Prop :=
  match x.1 with
  | .continued env | .saved env _ => legal n env.locals
  | .returned _ => True

private def depth (n : Nat) : Instruction -> Nat
  | .bind .. | .slot .. | .resume .. => n+1
  | .leave => n-1
  | _ => n

variable {p : Program} {n m k : Nat} {i : Instruction} {x y : Point}

private theorem step (guard : i = .leave -> n > 0) (ok : ready n x) (h : Step p i x y) :
    Step p i (point n x) (point (depth n i) y) /\ ready (depth n i) y := by
  cases h with
  | bind e => exact .intro (.bind (quoted ok e)) ok
  | slot e t => exact .intro (.slot (quoted ok e) t) ok
  | @leave r =>
    cases r with
    | returned v => exact .intro (.leave (r := .returned v)) trivial
    | continued env =>
      cases n with
      | zero => exact False.elim ((Nat.lt_irrefl 0) (guard rfl))
      | succ n =>
        cases env with
        | mk xs =>
          cases xs with
          | nil => exact False.elim (Bool.false_ne_true ok)
          | cons a xs => exact .intro (.leave (r := .continued (.mk (a :: turn n xs)))) ok
  | assign e w =>
    have up := update (n := n) ok w
    exact .intro (.assign (quoted ok e) up.1) up.2
  | discard e => exact .intro (.discard (quoted ok e)) ok
  | ret e => exact .intro (.ret (quoted ok e)) trivial
  | branch e => exact .intro (.branch (quoted ok e)) ok
  | again e => exact .intro (.again (quoted ok e)) ok
  | exit e => exact .intro (.exit (quoted ok e)) ok
  | enter a b => exact .intro (.enter (quoted ok a) (quoted ok b)) ok
  | inside h => exact .intro (.inside h) ok
  | resume => exact .intro .resume ok

private def Preserves (p : Program) (n m : Nat) (s : Script Instruction) :=
  forall (x y), ready n x -> Flow.Run (Step p) s x y ->
    Flow.Run (Step p) s (point n x) (point m y) /\ ready m y

variable {a b : Script Instruction}

private theorem atom (guard : i = .leave -> n > 0 := by intro h; cases h) :
    Preserves p n (depth n i) (.atom i) := by
  intro x y ok run
  have h := step guard ok (Flow.atom.mp run)
  exact .intro (Flow.atom.mpr h.1) h.2

private theorem seq (l : Preserves p n m a) (r : Preserves p m k b) :
    Preserves p n k (.seq a b) := by
  intro x y ok run
  let .intro z (.intro head tail) := Flow.seq.mp run
  have first := l _ _ ok head
  have last := r _ _ first.2 tail
  exact .intro (Flow.seq.mpr (.intro _ (.intro first.1 last.1))) last.2

private theorem alt (l : Preserves p n m a) (r : Preserves p n m b) :
    Preserves p n m (.alt a b) := by
  intro x y ok run
  rcases Flow.alt.mp run with left | right
  . exact .intro (Flow.alt.mpr (.inl (l _ _ ok left).1)) (l _ _ ok left).2
  . exact .intro (Flow.alt.mpr (.inr (r _ _ ok right).1)) (r _ _ ok right).2

private theorem loop (h : Preserves p n n a) : Preserves p n n (.loop a) := by
  intro x y ok run
  refine Flow.loopInduction (fun u v => ready n u ->
    Flow.Run (Step p) (.loop a) (point n u) (point n v) /\ ready n v)
    (fun _ good => .intro Flow.done good) ?_ run ok
  intro u v w first tail good
  have one := h _ _ good first
  have more := tail one.2
  exact .intro (Flow.more one.1 more.1) more.2

private theorem inside (a : Script Instruction) : Preserves p n n (nested a) := by
  induction a with
  | atom i => exact atom (i := .inside i)
  | seq _ _ l r => exact seq l r
  | alt _ _ l r => exact alt l r
  | loop _ ih => exact loop ih

private theorem balanced (s : Stmt) (n : Nat) : Preserves p n n (script s) := by
  have pop (n : Nat) : Preserves p (n+1) n (.atom .leave) :=
    atom (n := n+1) (i := .leave) (fun _ => Nat.succ_pos _)
  induction s generalizing n <;> rw [script]
  . rename_i x e _ ih
    exact seq (atom (i := .bind x e)) (seq (ih _) (pop n))
  . rename_i x t e _ ih
    exact seq (atom (i := .slot x t e)) (seq (ih _) (pop n))
  . rename_i x e
    exact atom (i := .assign x e)
  . rename_i e _ ih
    exact seq (atom (i := .discard e)) (ih n)
  . rename_i e
    exact atom (i := .discard e)
  . rename_i e
    exact atom (i := .ret e)
  . rename_i c _ _ l r
    exact alt (seq (atom (i := .branch c true)) (l n))
      (seq (atom (i := .branch c false)) (r n))
  . rename_i c _ t ih _
    exact seq (loop (seq (atom (i := .repeatWhile c)) (ih n)))
      (atom (i := .exit c t))
  . rename_i l r
    exact seq (l n) (r n)
  . rename_i fn l r x f _ _ ih
    exact seq (atom (i := .enter fn l r f)) (seq (inside (script f))
      (seq (atom (i := .resume x)) (seq (ih _) (pop n))))
  . exact atom (i := .missing)

theorem run {s : Stmt} {env out : EvalEnv} {cs rest : Calls} (ok : legal n env.locals)
    (h : Runs p s env cs (.continued out) rest) :
    Runs p s (atEnv n env) cs (.continued (atEnv n out)) rest /\ legal n out.locals :=
  balanced (p := p) s n (x := (.continued env,cs)) (y := (.continued out,rest)) ok h


def reorder {a : Type} : List Nat -> Slots a -> Slots a
  | [], xs => xs
  | j :: js, xs => reorder js (turn j xs)

def allowed {a : Type} : List Nat -> Slots a -> Bool
  | [], _ => true
  | j :: js, xs => legal j xs && allowed js (turn j xs)

/-- Propose a sequence of adjacent swaps, selecting the first
remaining occurrence of each name. Callers check the resulting
bindings and the legality of the swaps independently. -/
def plan {a : Type} (xs ys : Slots a) : List Nat := Id.run do
  let mut current := xs
  let mut moves := []
  for (y,i) in ys.zipIdx do
    let j := (current.drop i).findIdx (fun x => x.1 == y.1)
    if j != 0 then
      let shift := (List.range' i j).reverse
      current := reorder shift current
      moves := shift.reverse ++ moves
  return moves.reverse

variable {a b : Type} {xs : Slots a} {js : List Nat}

theorem reorder_perm (js : List Nat) (xs : Slots a) : (reorder js xs).Perm xs := by
  induction js generalizing xs with
  | nil => exact .refl _
  | cons j js ih =>
    refine (ih (turn j xs)).trans ?_
    clear ih
    induction j generalizing xs with
    | zero => cases xs with
      | nil => exact .refl _
      | cons x xs => cases xs with
        | nil => exact .refl _
        | cons y ys => exact .swap _ _ _
    | succ j ih => cases xs with
      | nil => exact .refl _
      | cons x xs => exact .cons x (ih xs)

def extend (f : a -> b) (xs : Slots a) (ys : Slots b) : Slots b :=
  xs.map (fun x => (x.1, f x.2)) ++ ys

private theorem liftTurn (ok : legal n xs) (f : a -> b) (ys : Slots b) :
    legal n (extend f xs ys) /\ turn n (extend f xs ys) = extend f (turn n xs) ys := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => contradiction
    | _ :: _ :: _ => exact .intro ok rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact .intro (ih ok).1 (congrArg ((x.1, f x.2) :: .) (ih ok).2)

theorem lift (ok : allowed js xs) (f : a -> b) (ys : Slots b) :
    allowed js (extend f xs ys) /\ reorder js (extend f xs ys) = extend f (reorder js xs) ys := by
  induction js generalizing xs with
  | nil => exact .intro rfl rfl
  | cons j js ih =>
    let .intro h t := Bool.and_eq_true_iff.mp ok
    have one := liftTurn h f ys
    rw [allowed, reorder, one.2, reorder]
    exact .intro (Bool.and_eq_true_iff.mpr (.intro one.1 (ih t).1)) (ih t).2

def arrange (js : List Nat) (env : EvalEnv) : EvalEnv := .mk (reorder js env.locals)

theorem transport {s : Stmt} {env out : EvalEnv} {cs rest : Calls} (ok : allowed js env.locals)
    (h : Runs p s env cs (.continued out) rest) :
    Runs p s (arrange js env) cs (.continued (arrange js out)) rest := by
  induction js generalizing env out with
  | nil => exact h
  | cons j js ih =>
    let .intro first later := Bool.and_eq_true_iff.mp ok
    exact ih (env := atEnv j env) (out := atEnv j out) later (run first h).1

end Gnosis.Verifier.Stream.Exchange
