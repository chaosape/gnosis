import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteHead

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- The outer connective exposed by a rewrite certificate. When the outer
    connective is eliminated, the next rewrite node gets its own plan from
    its own conclusion formula. Term and equality evidence is deliberately
    absent: it controls acceptance, while this tag controls the current step. -/
inductive HeadPlan where
  | fact
  | same
  | bang
  | tensor
  | lolli
  | conj
  | plus
  | all
  | ex
  | exPred
  | nabla
  | allPred
  | other
deriving DecidableEq, Repr

/-- The amount of propositional structure visible at the head of a formula.
    Formula substitution and captured replacement preserve or explicitly
    expose this structure. -/
def formulaHeadPlan {P G} : Formula S N P G -> HeadPlan
  | .fixed (.equal _ _) | .fixed (.fresh _ _ _ _) => .fact
  | .fixed .one | .fixed .top | .fixed .zero => .same
  | .fixed _ | .pred _ _ => .other
  | .bang _ => .bang
  | .tensor _ _ => .tensor
  | .lolli _ _ => .lolli
  | .conj _ _ => .conj
  | .plus _ _ => .plus
  | .all _ _ => .all
  | .ex _ _ => .ex
  | .nabla _ _ _ => .nabla
  | .allPred _ _ => .allPred
  | .exPred _ _ => .exPred

def RewriteHead.plan {P G h fs ok a b} : RewriteHead h (S := S) (N := N) (P := P) (G := G) fs ok a b -> HeadPlan
  | .fact _ => .fact
  | .same => .same
  | .bang _ => .bang
  | .tensor _ _ => .tensor
  | .lolli _ _ => .lolli
  | .conj _ _ => .conj
  | .plus _ _ => .plus
  | .all _ => .all
  | .ex _ => .ex
  | .exPred _ => .exPred
  | .nabla _ _ => .nabla
  | .allPred _ => .allPred
  | .other => .other

theorem formulaHeadPlan_substitute {P G H} (a : Formula S N P G) (sigma : Substitution S G H) :
    formulaHeadPlan (a.substitute sigma) = formulaHeadPlan a := by
  cases a with
  | fixed a =>
    cases a <;> rfl
  | pred i args => rfl
  | tensor a b | lolli a b | conj a b | plus a b | bang a | all _ a | ex _ a
  | nabla _ _ a | allPred _ a | exPred _ a => rfl

/-- A substitution certificate exposes exactly the head of its substituted body.
    This lemma deliberately says nothing about the equality evidence. -/
theorem substitutionHead_plan {P : List (List (Ty S.arity))} {G H : List (Ty S.arity)}
    {h : History S N P G} {fs} (ok : Bool) (body : Formula S N P H)
    (sigma tau : Substitution S H G)
    (related : {s : Ty S.arity} -> (v : Var H s) -> FactTree h.terms fs (.equal (sigma v) (tau v)))
    (valid : ok = true -> forall {s} (v : Var H s), (related v).check = true) :
    (substitutionHead ok body sigma tau related valid).plan = formulaHeadPlan (body.substitute sigma) := by
  rw [formulaHeadPlan_substitute]
  cases body with
  | fixed a => cases a <;> rfl
  | pred i args => rfl
  | tensor a b | lolli a b | conj a b | plus a b | bang a | all _ a | ex _ a
  | nabla _ _ a | allPred _ a | exPred _ a => rfl

/-- The exposed structure of an instance certificate agrees with its target
    formula, independently of its finite equality evidence. -/
theorem InstanceTree.head_plan {P G h fs a b} (e : InstanceTree (S := S) (N := N)
    (P := P) (G := G) h fs a b) :
    e.head.plan = formulaHeadPlan b := by
  cases e with
  | substitute body sigma tau labels equal =>
    match body with
    | .fixed a => cases a <;> rfl
    | .pred i args =>
      let valid : allVars _ (fun v => (equal v).check) = true ->
          forall {s} (v : Var _ s), (equal v).check = true :=
        fun accepted => (allVars_iff _ _).mp accepted
      let terms := fun {s} (v : Var _ s) =>
        FactTree.termSubstitution _ sigma tau (args v) equal valid
      let combined := fun {s} (v : Var _ s) =>
        appendEquality _ (Logic.HigherOrder.Quantified.composeSubstitution args sigma)
          (Logic.HigherOrder.Quantified.composeSubstitution args tau)
          (fun v => (terms v).val) (fun accepted {_} v => (terms v).property accepted) v
      change (substitutionHead _ (labels i)
        (appendSubstitution (Logic.HigherOrder.Quantified.composeSubstitution args sigma) Term.var)
        (appendSubstitution (Logic.HigherOrder.Quantified.composeSubstitution args tau) Term.var)
        (fun v => (combined v).val)
        (fun accepted {_} v => (combined v).property accepted)).plan =
        formulaHeadPlan ((labels i).openArguments
          (Logic.HigherOrder.Quantified.composeSubstitution args tau))
      rw [substitutionHead_plan]
      simp only [Formula.openArguments, formulaHeadPlan_substitute]
    | .tensor a b | .lolli a b | .conj a b | .plus a b | .bang a
    | .all _ a | .ex _ a | .nabla _ _ a | .allPred _ a | .exPred _ a => rfl

/-- Evidence is irrelevant to the current rewrite decision: two certificates
    for the same replacement have the same exposed connective. -/
theorem InstanceTree.head_plan_eq {P G h fs a b}
    (left right : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b) :
    left.head.plan = right.head.plan := by
  rw [left.head_plan, right.head_plan]

/-- The current rewrite decision is data derived from the conclusion formula.
    This is the control data that a transport simulation must preserve; it
    never compares equality witnesses. -/
def Tree.controlHead {m P G h g c} : Tree (S := S) (N := N) (P := P) (G := G) m h g c ->
    Option HeadPlan
  | .rewrite (b := b) _ _ => some (formulaHeadPlan b)
  | _ => none

theorem Tree.controlHead_rewrite {m P G h g a b fs}
    (e : InstanceTree (S := S) (N := N) (P := P) (G := G) h fs a b)
    (p : Tree m h g a) :
    (Tree.rewrite (m := m) e p).controlHead = some e.head.plan := by
  change some (formulaHeadPlan b) = some e.head.plan
  rw [e.head_plan]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
