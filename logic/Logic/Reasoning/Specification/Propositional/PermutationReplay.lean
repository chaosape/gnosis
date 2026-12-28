import Logic.Reasoning.Specification.Propositional.PermutationTheory
import Logic.Reasoning.Declarations.RecursionSoundness
import Logic.Reasoning.CutElimination

/-! A finite interface for using the four permutation definitions together.
Only their constructor equations can be referenced. Each equation has a
free R12 proof for its own declaration. The consumer is ordinary R with
those displayed premises. We check all premises in the same concrete model.
This is not a general multi-definition induction calculus. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

structure Clause where
  pass : Pass
  node : grammar.ConstructorAt .witness

def Clause.statement (c : Clause) : Form sig [] :=
  (declaration c.pass).equationFormula c.node

theorem Clause.derived (c : Clause) :
    RecursiveDerives rank (declaration c.pass) (checked c.pass) .free [] c.statement := by
  have proof : RecursiveDerives rank (declaration c.pass) (checked c.pass)
      .free [] ((declaration c.pass).equationFormulaAt [] c.node) := by
    exact RecursiveDerives.equation (definition := declaration c.pass) (checked := checked c.pass)
      (V := []) c.node
  have same : (declaration c.pass).equationFormulaAt [] c.node = c.statement := by
    apply Eq.trans _ (Form.rename_identity c.statement)
    apply Form.rename_congr
    intro s v
    cases v
  rw [same] at proof
  exact proof

theorem Clause.forced (c : Clause) :
    Form.Forces intended () (Env.empty intended) c.statement := by
  unfold statement FunctionDefinition.equationFormula
  apply (FunctionDefinition.forces_quantifyEquation _ _ _).mpr
  intro future _ vals
  cases future
  exact equation_agrees c.pass c.node _

/-- A consumer has no external hypotheses other than the cited equations. -/
abbrev Consumer (mode : RMode) (cs : List Clause) (goal : Form sig []) :=
  Derives sig mode (cs.map Clause.statement) goal

variable {m : RMode} {cs : List Clause} {goal : Form sig []}

theorem consumer_sound (d : Consumer m cs goal) :
    Form.Forces intended () (Env.empty intended) goal := by
  apply d.soundness
  intro formula member
  cases List.mem_map.mp member with
  | intro c h =>
    rw [<- h.2]
    exact c.forced

theorem consumer_cut (d : Consumer .full cs goal) : Consumer .free cs goal :=
  d.eliminateCuts

theorem consumer_perm {xs ys : Expr [] ctx} (d : Consumer m cs (perm xs ys)) :
    List.Perm (Term.eval (Env.empty intended) xs) (Term.eval (Env.empty intended) ys) :=
  (perm_iff _ xs ys).mp (consumer_sound d)

theorem consumer_valid {w : Expr [] .witness} {xs ys : Expr [] ctx}
    (d : Consumer m cs (valid w xs ys)) :
    Witness.check (Term.eval (Env.empty intended) w)
      (Term.eval (Env.empty intended) xs) (Term.eval (Env.empty intended) ys) = true := by
  have forced := consumer_sound d
  exact (valid_iff_check (Env.empty intended) w xs ys).mp forced

private def base (p : Pass) : Clause where
  pass := p
  node := { val := .empty, property := rfl }

def baseClauses : List Clause :=
  [base .source, base .target, base .actual, base .expected]

private def emptyWitness : Expr [] .witness :=
  Form.constructorTerm (V := []) grammar Node.empty

private def baseResult : (p : Pass) -> Expr [] p.result
  | .source | .target => nil
  | .actual | .expected => leaf

private theorem eachOne {P : Fin 1 -> Prop} (zero : P 0) : forall i, P i
  | Fin.mk 0 _ => zero

private theorem base_left (p : Pass) :
    (declaration p).equationLeft (base p).node = call p emptyWitness := by
  unfold FunctionDefinition.equationLeft ArgumentPlan.callTerm call
  congr 1
  apply funext
  apply eachOne
  rfl

private theorem base_proof (p : Pass) :
    Consumer .free baseClauses (.eq (call p emptyWitness) (baseResult p)) := by
  have h : (base p).statement = .eq (call p emptyWitness) (baseResult p) := by
    rw [<- base_left p]
    cases p <;> rfl
  rw [<- h]
  apply Derives.hyp
  apply List.mem_map.mpr
  exact Exists.intro (base p) (And.intro (by cases p <;> simp [baseClauses]) rfl)

private theorem openedCall {V : List Kind} (p : Pass) (w : Expr V .witness) :
    Term.subst (Sub.head .witness w) (call p (.var (.head _))) = call p w := by
  unfold call
  rw [Term.subst]
  congr 1
  apply funext
  apply eachOne
  rfl

theorem perm_intro {V : List Kind} {H : List (Form sig V)} {w : Expr V .witness}
    {xs ys : Expr V ctx} (proof : Derives sig m H (valid w xs ys)) :
    Derives sig m H (perm xs ys) := by
  unfold perm
  refine Derives.exIntro _ w ?_
  have weakened (t : Expr V ctx) : Term.subst (Sub.head .witness w)
      (Term.rename (Ren.weaken .witness) t) = t := Term.open_weaken _ _ _
  simp only [Form.openBinder, valid, Form.subst, openedCall, weakened]
  exact proof

/-- All four equations are used, including the two different calls that
produce the same leaf. No permutation proof is an input to this example. -/
theorem empty_example : Consumer .free baseClauses (perm nil nil) :=
  perm_intro (w := emptyWitness)
    (.conjIntro (base_proof .source) (.conjIntro (base_proof .target)
      (Derives.equality_trans (base_proof .actual) (Derives.equality_symm (base_proof .expected)))))

end Logic.Reasoning.Specification.Propositional.PermutationTheory
