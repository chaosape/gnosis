import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportResult

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Quantified (liftSubstitution weakeningSubstitution composeSubstitution identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem instantiateLiftVariable {P G s} (a : Formula S N P (s :: G)) :
    (a.substitute (liftSubstitution s (weakeningSubstitution s))).instantiateTerm (.var .here) = a := by
  rw [Formula.instantiateTerm, Formula.substituteComposition]
  have law : @Eq (Substitution S (s :: G) (s :: G))
      (composeSubstitution (liftSubstitution s (weakeningSubstitution s)) (Substitution.single (.var .here)))
      (identitySubstitution (s :: G)) := by
    funext t v
    cases v <;> rfl
  rw [law, Formula.substituteIdentity]

theorem instantiateLiftPredicate {P G K} (a : Formula S N (K :: P) G) :
    (a.rename (liftRenaming K (fun i => .there i))).instantiatePredicate
      (.pred .here (formalArguments K G)) = a := by
  rw [Formula.instantiatePredicate, Formula.renameReplace]
  unfold Replacement.precompose
  have law : @Eq (Replacement S N (K :: P) (K :: P) G)
      (fun i => Replacement.single (.pred .here (formalArguments K G)) (liftRenaming K (fun i => .there i) i))
      (Replacement.identity (K :: P) G) := by
    funext J i
    cases i <;> rfl
  rw [law, Formula.replaceIdentity]

/-- Expose one logical layer of identity without adding a cut. The children
    remain identities. Opaque leaves remain opaque; no extra object rule is
    introduced and no linear occurrence is added or removed. -/
def Tree.expandIdentity {P G} (h : History S N P G) (a : Formula S N P G) :
    TransportResult .full h [a] a true false := by
  cases a with
  | fixed a =>
    cases a with
    | one => exact .oneL .oneR
    | top => exact .topR
    | zero => exact .zeroL
    | _ => exact .id
  | pred => exact .id
  | tensor a b => exact .tensorL (.tensorR .id .id)
  | lolli a b => exact .lolliR (.exchange (Permutation.swap _ _ []) (.lolliL .id .id))
  | conj a b => exact .withR (.withL1 .id) (.withL2 .id)
  | plus a b => exact .plusL (.plusR1 .id) (.plusR2 .id)
  | bang a => exact .promote (.derelict .id)
  | nabla s allowed a => exact .blockR (bodies := [a]) (g := []) .id
  | all s a =>
    have child : TransportResult .full (.ordinary s h)
        [(Formula.all s a).substitute (weakeningSubstitution s)]
        ((a.substitute (liftSubstitution s (weakeningSubstitution s))).instantiateTerm (.var .here)) true false :=
      .allL (.var .here) .id
    exact .allR (child.reindex rfl (instantiateLiftVariable a) rfl rfl)
  | ex s a =>
    have child : TransportResult .full (.ordinary s h)
        [(a.substitute (liftSubstitution s (weakeningSubstitution s))).instantiateTerm (.var .here)]
        ((Formula.ex s a).substitute (weakeningSubstitution s)) true false :=
      .exR (.var .here) .id
    exact .exL (child.reindex (by rw [instantiateLiftVariable]; rfl) rfl rfl rfl)
  | allPred K a =>
    have child : TransportResult .full (.predicate K h)
        [(Formula.allPred K a).rename (fun i => .there i)]
        ((a.rename (liftRenaming K (fun i => .there i))).instantiatePredicate
          (.pred .here (formalArguments K G))) true false :=
      .allPredL (.pred .here (formalArguments K G)) .id
    exact .allPredR (child.reindex rfl (instantiateLiftPredicate a) rfl rfl)
  | exPred K a =>
    have child : TransportResult .full (.predicate K h)
        [(a.rename (liftRenaming K (fun i => .there i))).instantiatePredicate
          (.pred .here (formalArguments K G))]
        ((Formula.exPred K a).rename (fun i => .there i)) true false :=
      .exPredR (.pred .here (formalArguments K G)) .id
    exact .exPredL (child.reindex (by rw [instantiateLiftPredicate]; rfl) rfl rfl rfl)

theorem Tree.expandIdentityAccepted {P G} (h : History S N P G) (a : Formula S N P G) :
    (Tree.expandIdentity h a).tree.check = true := (Tree.expandIdentity h a).acceptance rfl

theorem Tree.expandIdentityCutFree {P G} (h : History S N P G) (a : Formula S N P G) :
    (Tree.expandIdentity h a).tree.hasCut = false := (Tree.expandIdentity h a).cutEq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
