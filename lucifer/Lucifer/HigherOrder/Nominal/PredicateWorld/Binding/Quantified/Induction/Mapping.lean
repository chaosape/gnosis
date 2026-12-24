import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Naturality

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

/-- A checked monotonicity obligation. Reusable hypotheses may be shared
    across recursive occurrences; the represented input resource may not. -/
def Maps (h : History S N P G) (body : Operator S N P G K) : Prop :=
  forall (x y : Formula S N P (K ++ G)) (d : Context S N P G), Reusable d ->
    CutFree (Binding.History.arguments K h) ((d.map (Formula.substitute (captureArguments K G))) ++ [x]) y ->
    CutFree (Binding.History.arguments K h) ((d.map (Formula.substitute (captureArguments K G))) ++ [fill body x]) (fill body y)

theorem openProof {h : History S N P G} {d : Context S N P G} {a b : Formula S N P (K ++ G)}
    (args : Substitution S K G)
    (p : CutFree (Binding.History.arguments K h) (d.map (Formula.substitute (captureArguments K G)) ++ [a]) b) :
    CutFree h (d ++ [a.openArguments args]) (b.openArguments args) := by
  have result := p.action (Action.arguments h args)
  simp only [Action.context, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, Action.apply, Action.arguments, Formula.replaceIdentity,
    Formula.substituteComposition, captureOpen, Formula.substituteIdentity] at result
  change CutFree h (List.map id d ++ [a.openArguments args]) (b.openArguments args) at result
  rw [List.map_id] at result
  exact result

theorem composeUnder {h : History S N P G} {d : Context S N P G} (reuse : Reusable d)
    {a b c : Formula S N P G} (p : CutFree h (d ++ [a]) b) (q : CutFree h (d ++ [b]) c) :
    CutFree h (d ++ [a]) c := by
  have consumer : CutFree h (b :: d) c := .exchange List.perm_append_comm q
  have combined := cutAdmissible p consumer
  have perm : ((d ++ [a]) ++ d).Perm ((d ++ d) ++ [a]) := by
    simpa only [List.append_assoc] using (List.perm_append_comm.append_left d)
  exact Derives.contractMany reuse (.exchange perm combined)

/-- Constructor closure for a captured typed operator. The only additional
    premise is an explicit proof transformer establishing monotonicity in
    the fresh invariant world. No fixed-point or cut result is assumed. -/
theorem constructor {h : History S N P G} (body : Operator S N P G K)
    (monotone : Maps (.predicate K h) (liftOperator body)) (args : Substitution S K G) :
    CutFree h [(fill body (least body)).openArguments args] (leastAt body args) := by
  apply Derives.allPredR
  apply Derives.lolliR
  let w := History.predicate K h
  let b := liftOperator body
  let x : Formula S N (K :: P) (K ++ G) := eigenValue
  let d : Context S N (K :: P) G := [.bang (step body)]
  have elim : CutFree (Binding.History.arguments K w)
      (d.map (Formula.substitute (captureArguments K G)) ++ [least b]) x := by
    have proof := eliminateTemplateWithStep (h := w) b x
    rw [obligationEigen] at proof
    exact proof
  have mapped := monotone (least b) x d (Reusable.cons Reusable.nil) elim
  have opened := openProof args mapped
  dsimp only [x] at opened
  rw [fillEigen] at opened
  have close := closureAt (h := w) b x args
  rw [obligationEigen, fillEigen] at close
  have result := composeUnder (Reusable.cons Reusable.nil) opened close
  change CutFree w [.bang (step body),
    ((fill body (least body)).openArguments args).rename (fun i => .there i)] (.pred .here args)
  rw [Formula.renameOpen, fillRename, leastRename]
  have result' : CutFree w (d ++ [(fill b (least b)).openArguments args]) (x.openArguments args) := result
  have openedX : x.openArguments args = .pred .here args := formalOpen .here args
  rw [openedX] at result'
  exact result'

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
