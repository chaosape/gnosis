import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostWeight

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}

def Pays (b : Bool) (x y : Value) := x <= y /\ (b = true -> pay unit x <= y)

theorem Pays.free {x y} (h : x <= y) : Pays false x y := .intro h (fun a => by cases a)
theorem Pays.full {b x y} (h : pay unit x <= y) : Pays b x y :=
  .intro (Value.trans (pay_lower _ _) h) (fun _ => h)

theorem through {P G} {h : History S N P G} {g c} (q : Tree .full h g c)
    (pos : 0 < g.length) (z x : Value) (e : Env) :
    pay z (eval q.shape (push x e)) <= eval q.shape (push (pay z x) e) := by
  apply gain
  cases g with
  | nil => cases pos
  | cons => exact Gain.head (fun _ _ => Value.refl _) (Value.refl _)

theorem suffix {X : Type} {g d : List X} (r : Permutation g d) (e : Env) :
    skip g.length (route r.route e) = skip g.length e := by
  induction r generalizing e with
  | nil => rfl
  | cons _ r ih =>
    funext i
    simp only [skip, List.length_cons, route, Permutation.route, Route.reverse_keep,
      Nat.add_succ, Route.pull_keep_succ]
    exact congrFun (ih (skip 1 e)) i
  | swap =>
    funext i
    simp only [skip, List.length_cons, route, Permutation.route, Route.reverse,
      Nat.add_succ, Route.pull]
  | trans r s ih jh =>
    refine (ih (route s.route e)).trans ?_
    rw [r.sound.length_eq]
    exact jh e

theorem frontTail (n) (x) (e : Env) :
    skip n (route (.front n) (push x e)) = push x (skip n e) := by
  funext i
  cases i with
  | zero => simp [skip, route_front, push]
  | succ i =>
    simp only [skip, route_front, Nat.succ_add, push]
    grind

theorem frontEval {P G} {h : History S N P G} {g a} (p : Tree .full h g a) (x) (e : Env) :
    eval p.shape (route (.front g.length) (push x e)) = eval p.shape e := by
  apply localEval
  intro i hi
  rw [route_front, ite_eq_left hi]; rfl

private theorem swapPush (x y) (e : Env) :
    route .swap (push x (push y e)) = push y (push x e) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private theorem projectLeft (x y) : project .left (pair x y) = x := by
  apply Value.ext
  . rintro _ (rfl | a)
    . exact x.base
    . exact a
  . exact fun _ a => .inr a

private theorem projectRight (x y) : project .right (pair x y) = y := by
  apply Value.ext
  . rintro _ (rfl | a)
    . exact y.base
    . exact a
  . exact fun _ a => .inr a

theorem skip_push (n) (x) (e : Env) : skip (n+1) (push x e) = skip n e := rfl
theorem skip_one (x) (e : Env) : skip 1 (push x e) = e := rfl
theorem skip_skip (n m) (e : Env) : skip n (skip m e) = skip (m+n) e := by
  funext i; simp only [skip]; congr 1; omega

private theorem tensor {P G} {h : History S N P G} {g d a b} (p : Tree .full h g a)
    (q : Tree .full h d b) (r : Skeleton) (e : Env) :
    eval (Skeleton.principal (.tensorR p.shape q.shape) (.tensorL r)) e <=
      eval (.cut (.tensorR p.shape q.shape) (.tensorL r)) e := by
  simp only [Skeleton.principal, eval, Skeleton.width, p.shape_width, q.shape_width, frontEval,
    frontTail, swapPush, skip_one, push, projectLeft, projectRight, skip_skip]
  exact pay_lower _ _

variable {P G} {h : History S N P G} {g a} {Q H} {k : History S N Q H} {d c}

set_option maxHeartbeats 1600000 in
private theorem principal (p : Tree .full h g a) (q : Tree .full k d c)
    (head : introTag p.shape = none -> p.shape = .id) (e : Env) :
    Pays (spend p.shape q.shape) (eval (Skeleton.principal p.shape q.shape) e)
      (eval (.cut p.shape q.shape) e) := by
  cases p <;> simp only [Tree.shape, introTag, reduceCtorEq] at head <;> try contradiction
  case id =>
    have he : push (e 0) (skip 1 e) = e := by funext i; cases i <;> rfl
    simp only [Tree.shape, Skeleton.principal, eval, Skeleton.width, he, spend]
    exact .free (Value.refl _)
  case promote p =>
    cases q
    case contract q => exact Pays.full (contraction p q e)
    case weaken q => exact Pays.full (weakening p q e)
    case derelict q =>
      apply Pays.free
      apply monotone q
      exact Below.cons (fun _ _ => Value.refl _) (pay_lower _ _)
    all_goals exact Pays.free (Value.refl _)
  case lolliR p =>
    cases q
    case lolliL q r => exact Pays.full (application p q r e)
    all_goals exact Pays.free (Value.refl _)
  case exPredR v p =>
    cases q
    case exPredL q =>
      apply Pays.free
      simp only [Tree.shape, Skeleton.principal, eval, unpack, push, skip_one,
        observe_pack (continuous_body _ _), Skeleton.width]
      exact pay_lower _ _
    all_goals exact Pays.free (Value.refl _)
  case tensorR p r =>
    cases q.shape
    case tensorL t => exact Pays.free (tensor p r t e)
    all_goals exact Pays.free (Value.refl _)
  case oneR =>
    cases q.shape
    case oneL t =>
      simp only [Tree.shape, Skeleton.principal, spend, eval, push, skip_one, Skeleton.width]
      exact Pays.free (pay_lower _ _)
    all_goals exact Pays.free (Value.refl _)
  all_goals cases q.shape <;> exact Pays.free (Value.refl _)

/-- Commuting a continuation into the opened existential. Each finite
    observation on the left is also available before the cut moves. -/
theorem commuteObserve (q : Tree .full k d c) (pos : 0 < d.length)
    (v : Value) (F : Value -> Value) (e : Env) :
    unpack v (fun x => eval q.shape (push (F x) e)) <=
      eval q.shape (push (unpack v F) e) := by
  apply Value.trans _ (through q pos v (observe v F) e)
  apply pay_mono (Value.refl v)
  have lift {x} (l : F x <= observe v F) :
      eval q.shape (push (F x) e) <= eval q.shape (push (observe v F) e) := by
    apply monotone q
    cases d with
    | nil => cases pos
    | cons => exact Below.cons (fun _ _ => Value.refl _) l
  rintro t (a | ex)
  . exact lift (x := empty) (fun _ a => .inl a) t a
  let .intro s (.intro hs a) := ex
  exact lift (x := sample s) (fun _ a => .inr (.intro s (.intro hs a))) t a

set_option maxHeartbeats 1600000 in
theorem produced (p : Tree .full h g a) (q : Tree .full k d c) (demand : Demand)
    (hp : Safe p.shape) (fp : p.hasCut = false) (pos : 0 < d.length) (e : Env) :
    Pays (spend p.shape q.shape) (eval (Skeleton.produce demand p.shape q.shape) e)
      (eval (.cut p.shape q.shape) e) := by
  cases p
  case id | oneR | tensorR | lolliR | promote | allR | exR | allPredR | exPredR =>
    exact principal _ q (by intro no; first | rfl | cases no) e
  all_goals first
    | exact False.elim hp
    | solve | change true = false at fp; cases fp
    | skip
  case exchange r p =>
    simp only [Tree.shape, Skeleton.produce, eval, Skeleton.width, p.shape_width, suffix, spend]
    exact .free (Value.refl _)
  case exPredL p =>
    simp only [Tree.shape, Skeleton.produce, eval, Skeleton.width, p.shape_width,
      List.length_cons, skip_push, spend]
    exact .free (commuteObserve q pos _ _ _)
  case lolliL p r =>
    simp only [Tree.shape, Skeleton.produce, eval, Skeleton.width, p.shape_width,
      r.shape_width, List.length_cons, skip_push, skip_skip, pay_assoc, spend]
    apply Pays.free
    simp only [Nat.add_assoc, Nat.add_comm 1]
    exact through q pos _ _ _
  all_goals simp only [Tree.shape, Skeleton.produce, eval, Skeleton.width,
    Tree.shape_width, List.length_cons, skip_push, skip_skip, Nat.add_sub_cancel, weakenTerm,
    Nat.add_comm 1, spend]
  all_goals first | exact Pays.free (Value.refl _) | exact Pays.free (through q pos _ _ _)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
