import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostInterpretation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}
variable {P : List (List (Ty S.arity))} {G : List (Ty S.arity)}

def Good : Context S N P G -> Assignment P -> Env -> Prop
  | [], _, _ => True
  | a :: g, w, e => (interp a w).mem (e 0) /\ Good g w (skip 1 e)

namespace Good
variable {w : Assignment P} {e : Env} {g d : Context S N P G}

theorem neutral (g : Context S N P G) (w : Assignment P) : Good g w (fun _ => empty) := by
  induction g with
  | nil => trivial
  | cons a g ih => exact .intro (interp a w).neutral ih

theorem sum (h : Good g w e) : FiniteCost (total g.length e) := by
  induction g generalizing e with
  | nil => exact Candidate.base.neutral
  | cons a g ih => exact ((interp a w).finite h.1).pay (ih h.2)

theorem split (h : Good (g ++ d) w e) : Good g w e /\ Good d w (skip g.length e) := by
  induction g generalizing e with
  | nil => exact .intro trivial h
  | cons a g ih =>
    let .intro l r := ih (e := skip 1 e) h.2
    exact .intro (.intro h.1 l) r

theorem terms (s) (h : Good g w e) : Good (weakenTerm s g) w e := by
  induction g generalizing e with
  | nil => trivial
  | cons a g ih =>
    simp only [weakenTerm, List.map_cons, Good, subst]
    exact .intro h.1 (ih h.2)

theorem predicates (k) (x) (h : Good g w e) :
    Good (weakenPredicate k g) (extend k x w) e := by
  induction g generalizing e with
  | nil => trivial
  | cons a g ih =>
    simp only [weakenPredicate, List.map_cons, Good,
      rename a (fun i => .there i) w (extend k x w) (fun _ => rfl)]
    exact .intro h.1 (ih h.2)

theorem generic {s} {ok : List.Mem s N} {b : Context S N P (s :: G)}
    (h : Good (b.map (.nabla s ok) ++ g) w e) : Good (b ++ weakenTerm s g) w e := by
  induction b generalizing e with
  | nil => exact terms s h
  | cons a b ih => exact .intro h.1 (ih h.2)

theorem exchange (r : Permutation g d) (h : Good d w e) : Good g w (route r.route e) := by
  induction r generalizing e with
  | nil => trivial
  | cons a p ih =>
    have l : route (Route.keep p.route) e 0 = e 0 := by
      simp only [route, Route.reverse_keep, Route.pull_keep_zero]
    have t : skip 1 (route (Route.keep p.route) e) = route p.route (skip 1 e) := by
      funext i
      simp only [route, skip, Route.reverse_keep, Route.pull_keep_succ]
    rw [Permutation.route, Good, l, t]
    exact .intro h.1 (ih h.2)
  | swap a b g =>
    have t : skip 1 (skip 1 (route .swap e)) = skip 1 (skip 1 e) := by funext i; rfl
    rw [Permutation.route, Good, Good, t]
    exact .intro h.2.1 (.intro h.1 h.2.2)
  | trans _ _ ih jh => exact ih (jh h)

end Good

theorem total_mem (c : Candidate) (n) (e : Env) (h : FiniteCost (total n e)) :
    c.mem (total n e) := by
  induction n generalizing e with
  | zero => exact c.neutral
  | succ n ih =>
    let .intro m hm := h
    apply c.extra (x := e 0)
    . refine .intro m (fun i hi => hm i ?_)
      exact .intro i (.intro 0 (.intro hi (.intro (Value.base _) rfl)))
    . apply ih
      refine .intro m (fun i hi => hm i ?_)
      exact .intro 0 (.intro i (.intro (Value.base _) (.intro hi (Nat.zero_add _).symm)))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
