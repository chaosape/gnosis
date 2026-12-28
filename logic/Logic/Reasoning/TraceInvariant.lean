import Logic.Reasoning.Declarations.ListRecursionExamples
import Logic.Reasoning.Declarations.JointRecursion

/-! R18. A proof schema for finite traces, encoded as lists of natural
state codes with the newest state first. Each pair of supplied R formulas
produces a closed implication of R. No recursive equation is needed. -/

namespace Logic.Reasoning.ListRecursionExamples.TraceInvariant

def theory : DefinitionFamily description functionRank where
  size := 0
  definition := fun i => Fin.elim0 i
  checked := fun i => Fin.elim0 i
  disjoint := fun i => Fin.elim0 i
  distinct := by intro i; exact Fin.elim0 i

abbrev Proves {V : List Kind} := @JointDerives _ _ _ _ theory .free V
abbrev Predicate := Form signature [ValueSort.list]

/-- Ordinary generated trees give a nonempty class of models. Helper
symbols are unconstrained here. No arithmetic property is used. -/
def model : KripkeModel Kind signature where
  frame :=
    { World := Unit
      le := fun _ _ => True
      refl := fun _ => True.intro
      trans := fun _ h => h }
  Carrier := Code
  functionInterpretation := fun f args => match f with
    | .natZero => .node zeroConstructor args
    | .natSucc => .node successorConstructor args
    | .listNil => .node nilConstructor args
    | .listCons => .node consConstructor args
    | .length => zero
    | .append => nil
    | .maxCombine => zero
    | .maximum => zero
  relationInterpretation := fun r => nomatch r
  relation_monotone := by intro r; cases r

def joint : JointRealization theory model where
  data :=
    { carrierEquiv := fun _ => {
        toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      constructor_agrees := by intro c args; cases c <;> rfl }
  equation := fun i => Fin.elim0 i
  common := fun i => Fin.elim0 i

def initial (p : Predicate) : Form signature [] :=
  Form.instantiateUnder [] (Form.constructorTerm (V := []) description Constructor.listNil) p

abbrev fields := [ValueSort.number, ValueSort.list]

def prior (p : Predicate) : Form signature fields :=
  Form.instantiateUnder fields (V := [])
    (.var (.tail ValueSort.number (.head ValueSort.list))) p

def nextTrace (p : Predicate) : Form signature fields :=
  Form.instantiateUnder fields (Form.constructorTerm (V := []) description Constructor.listCons) p

/-- For every allowed extension, the old trace must be allowed too.
Preservation is required for every choice of the new state. -/
def preservation (valid inv : Predicate) : Form signature [] :=
  .all .list (.all .number (.imp (nextTrace valid)
    (.conj (prior valid) (.imp (prior inv) (nextTrace inv)))))

def law (valid inv : Predicate) : Form signature [] :=
  .imp (.imp (initial valid) (initial inv)) (.imp (preservation valid inv)
    (.all .list (.imp valid inv)))

private def motive (valid inv : Predicate) :
    (s : Kind) -> Form signature [s]
  | .number => .eq (.var (.head ValueSort.number)) (.var (.head ValueSort.number))
  | .list => .imp valid inv

private theorem specialize {s : Kind} {V : List Kind}
    {H : List (Form signature V)} {p : Form signature (s :: V)}
    (proof : Proves H (.all s p)) :
    Proves (Form.renameList (Ren.weaken s) H) p := by
  have lifted := JointDerives.rename (Ren.weaken s) proof
  have opened := JointDerives.allElim (Form.rename (Ren.lift s (Ren.weaken s)) p)
    (.var (.head s)) lifted
  unfold Form.openBinder at opened
  rw [Form.subst_rename] at opened
  rw [<- Form.subst_identity p]
  apply Eq.mp _ opened
  apply congrArg (Proves _)
  apply Form.subst_congr
  intro _ i
  cases i <;> rfl

theorem invariant (valid inv : Predicate) : Proves [] (law valid inv) := by
  apply JointDerives.impIntro
  apply JointDerives.impIntro
  refine JointDerives.induct (motive valid inv) ?_ ValueSort.list
  intro c
  cases c with
  | natZero => exact .eqRefl _
  | natSucc => exact .allIntro _ _ (.impIntro (.eqRefl _))
  | listNil => exact .hyp (.tail _ (.head _))
  | listCons =>
      let H := [preservation valid inv, Form.imp (initial valid) (initial inv)]
      have step : Proves H (preservation valid inv) := .hyp (.head _)
      have openStep := specialize (specialize step)
      apply JointDerives.allIntro ValueSort.list
      apply JointDerives.allIntro ValueSort.number
      apply JointDerives.impIntro
      apply JointDerives.impIntro
      apply JointDerives.impIntro
      have ext := JointDerives.weaken (extra := nextTrace valid)
        (JointDerives.weaken (extra := Form.imp (prior valid) (prior inv))
          (JointDerives.weaken (extra := Form.constructorHypothesis description
            (motive valid inv) Constructor.listCons (Fin.mk 0 (by decide))) openStep))
      have both := JointDerives.impElim ext (.hyp (.head _))
      exact .impElim (.conjElimRight both)
        (.impElim (.hyp (.tail _ (.head _))) (.conjElimLeft both))

theorem validInModel (valid inv : Predicate) :
    Form.Forces model () (fun s i => False.elim (Var.empty s i)) (law valid inv) :=
  (invariant valid inv).soundness model joint () _ (by intro _ h; cases h)

end Logic.Reasoning.ListRecursionExamples.TraceInvariant
