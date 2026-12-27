import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedFixedCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.GenericCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationSubstitution

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

theorem closedAssignment_fresh_apply {G s} {allowed : List.Mem s N}
    (h : History S N [] G) (a : Formula S N [] (s :: G)) :
    ((closedAssignment h).fresh s allowed).apply a = a := by
  have freshEq : (closedAssignment h).fresh s allowed =
      closedAssignment (.fresh s allowed h) := by
    apply Assignment.ext
    . intro A v
      cases v <;> rfl
    . intro K i
      cases i
  rw [freshEq]
  exact closedAssignment_apply (.fresh s allowed h) a

/-- The closed formula interpretation, retyped to the original unapplied
    formula. It is definitionally the applied candidate under the identity
    closed assignment, with the redundant index cast made explicit here. -/
def closedCandidate {G} (h : History S N [] G) (a : Formula S N [] G) :
    Saturated h a :=
  Saturated.retype (closedAssignment_apply h a)
    (interpretation a (closedAssignment h))

private def retypeAssignment {P G Q H} {k : History S N Q H}
    {e f : Assignment k P G} (eq : e = f)
    {a : Formula S N P G} (x : Saturated k (e.apply a)) :
    Saturated k (f.apply a) :=
  Saturated.retype (congrArg (fun assignment => assignment.apply a) eq) x

private theorem interpretation_retypeAssignment {P G Q H} {k : History S N Q H}
    {e f : Assignment k P G} (eq : e = f) (a : Formula S N P G) :
    retypeAssignment eq (interpretation a e) = interpretation a f := by
  cases eq
  rfl

/-- The closed interpretation of a generic block is exactly the block
    candidate over the closed interpretation of its opened body. -/
theorem closedCandidate_nabla {G s} {allowed : List.Mem s N}
    (h : History S N [] G) (a : Formula S N [] (s :: G)) :
    closedCandidate h (.nabla s allowed a) =
      Candidates.block (closedCandidate (.fresh s allowed h) a) := by
  let e := closedAssignment h
  let x := interpretation a (e.fresh s allowed)
  let hf := closedAssignment_fresh_apply (allowed := allowed) h a
  let applied := e.applyNabla (s := s) allowed a
  let world := closedAssignment_apply h (.nabla s allowed a)
  unfold closedCandidate
  rw [interpretation]
  rw [Saturated.retype_trans applied.symm world]
  rw [Saturated.retype_proofIrrel (applied.symm.trans world)
    (congrArg (Formula.nabla s allowed) hf) (Candidates.block x)]
  rw [Saturated.retype_nabla hf x]
  have assignEq : (closedAssignment h).fresh s allowed =
      closedAssignment (.fresh s allowed h) := by
    apply Assignment.ext
    . intro A v
      cases v <;> rfl
    . intro K i
      cases i
  let applyEq : ((closedAssignment h).fresh s allowed).apply a =
      (closedAssignment (.fresh s allowed h)).apply a :=
    congrArg (fun assignment => assignment.apply a) assignEq
  have closeCast := interpretation_retypeAssignment assignEq a
  congr 1
  change Saturated.retype hf x =
    Saturated.retype (closedAssignment_apply (.fresh s allowed h) a)
      (interpretation a (closedAssignment (.fresh s allowed h)))
  rw [<- closeCast]
  dsimp only [retypeAssignment]
  rw [Saturated.retype_trans applyEq
    (closedAssignment_apply (.fresh s allowed h) a) x]

/-- A closed generic introduction belongs to the closed formula
    interpretation whenever its opened premise belongs to the corresponding
    closed candidate. -/
theorem closed_blockIntro {G s} {allowed : List.Mem s N}
    (h : History S N [] G) {g : Context S N [] G}
    {bodies : Context S N [] (s :: G)}
    {a : Formula S N [] (s :: G)}
    (body : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (member : (closedCandidate (.fresh s allowed h) a).predicate body) :
    (closedCandidate h (.nabla s allowed a)).predicate
      (Tree.blockR (allowed := allowed) (bodies := bodies) (g := g) body) := by
  rw [closedCandidate_nabla h a]
  exact Candidates.blockIntro (closedCandidate (.fresh s allowed h) a) body member

/-- Every one-step opened block elimination test is a test of the closed
    formula interpretation of the generic modal. -/
theorem closed_blockLeftTest {G s} {allowed : List.Mem s N}
    (h : History S N [] G) {d : Context S N [] G}
    {rest : Context S N [] (s :: G)} {a : Formula S N [] (s :: G)}
    {result : Formula S N [] G}
    (q : Tree .full (.fresh s allowed h)
      (a :: (rest ++ weakenTerm s d))
      (result.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (test : Tests (closedCandidate (.fresh s allowed h) a).predicate q) :
    Tests (closedCandidate h (.nabla s allowed a)).predicate
      (Tree.blockL (allowed := allowed) (bodies := a :: rest) (g := d) q) := by
  rw [closedCandidate_nabla h a]
  exact Candidates.blockLeftTest (closedCandidate (.fresh s allowed h) a) q test

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
