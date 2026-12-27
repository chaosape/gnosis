import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Demand

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Focus
variable {X Y : Type} {a : X} {xs ys rest : List X}

def Split.locate : Split a xs ys rest -> Nat
  | .left f => f.index
  | .right f => xs.length + f.index

theorem split_index (xs ys : List X) (f : Focus a (xs ++ ys) rest) :
    (f.split xs ys).locate = f.index := by
  induction xs generalizing rest with
  | nil => simp only [split, Split.locate, List.length_nil, Nat.zero_add]
  | cons x xs ih =>
    cases f with
    | head => rfl
    | tail f =>
      have recEq := ih f
      rw [split.eq_def]
      simp only [List.cons_append]
      generalize f.split xs ys = choice at recEq |-
      cases choice <;> simp only [Split.locate, index, List.length_cons, Nat.succ_add] at * <;> rw [recEq]

def Mapped.locate {fn : X -> Y} {b : Y} {rs} : Mapped fn b xs rs -> Nat
  | .found f _ => f.index

theorem unmap_index {b : Y} {rs} (fn : X -> Y) (xs : List X) (f : Focus b (xs.map fn) rs) :
    (f.unmap fn xs).locate = f.index := by
  induction xs generalizing rs with
  | nil => cases f
  | cons x xs ih =>
    cases f with
    | head => rfl
    | tail f =>
      have recEq := ih f
      rw [unmap.eq_def]
      simp only
      generalize f.unmap fn xs = view at recEq |-
      cases view
      exact congrArg Nat.succ recEq

theorem index_lt (f : Focus a xs rest) : f.index < xs.length := by
  induction f with
  | head => exact Nat.zero_lt_succ _
  | tail _ ih => exact Nat.succ_lt_succ ih

variable {P G} {u : Formula S N P G} {d g : Context S N P G}

theorem erase_flags (f : Focus u d g) : (flags d).eraseIdx f.index = flags g := by
  induction f with
  | head => rfl
  | tail f ih => exact congrArg (List.cons _) ih

theorem get_flags (f : Focus u d g) : (flags d)[f.index]? = some (boxed u) := by
  induction f with
  | head => rfl
  | tail _ ih => exact ih

def reuseDemand : Option Bool -> Demand
  | some true => .mk .bang (.promote [true] (.derelict .id))
  | _ => .mk .fact .id

theorem demand_flags (f : Focus u d g) (ok : reusable d = true) :
    reuseDemand (flags d)[f.index]? = demand u := by
  rw [f.get_flags]
  have mem : List.Mem u d := by
    induction f with
    | head => exact .head _
    | tail f ih => exact .tail _ (ih (Bool.and_eq_true_iff.mp ok).2)
  cases (reusable_iff _).mp ok _ mem with
  | inl box =>
    let .intro t eq := box
    subst u
    rfl
  | inr fact =>
    let .intro t eq := fact
    subst u
    cases t <;> rfl

end Focus

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
