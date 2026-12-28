import Logic.FirstOrder.Certificate.CutElimination.Apply

namespace Logic.FirstOrder.Certificate.CutElimination

/-- Instantiate all term parameters in a checked proof, including beneath
    quantifiers, then eliminate its cuts. The context is substituted too. -/
def instantiateAndEliminateCuts {G H} (sigma : Substitution G H) (D : Context G)
    (A : Formula G) (t : Tree) : Option Tree :=
  if h : accepts t (.mk G D A) = true then
    some (cutElimination (substituteDerivation (reconstructAccepted t (.mk G D A) h) sigma)).toTree
  else none

theorem instantiateAndEliminateCutsCorrect {G H} {sigma : Substitution G H}
    {D : Context G} {A t result} (h : instantiateAndEliminateCuts sigma D A t = some result) :
    accepts result (.mk H (substituteContext sigma D) (substituteFormula sigma A)) = true /\
      result.hasCut = false := by
  unfold instantiateAndEliminateCuts at h
  split at h
  . cases h
    exact .intro (Proof.toTreeAccepted _) (Proof.toTreeCutFree _)
  . cases h

theorem instantiateAndEliminateCutsSucceeds_iff {G H} (sigma : Substitution G H)
    (D : Context G) (A : Formula G) (t : Tree) :
    (instantiateAndEliminateCuts sigma D A t).isSome = true <-> accepts t (.mk G D A) = true := by
  unfold instantiateAndEliminateCuts
  split <;> simp_all

/-- Use a theorem saved in a different variable scope. The consumer must pay
    for every substituted producer assumption, including repeated images. -/
def applyInstantiated {G H} (sigma : Substitution G H) (V : Context G) (A : Formula G)
    (D : Context H) (C : Formula H) (producer consumer : Tree) : Option Tree := do
  let p <- instantiateAndEliminateCuts sigma V A producer
  applyAndEliminateCuts p consumer (substituteContext sigma V) D (substituteFormula sigma A) C

theorem applyInstantiatedCorrect {G H} {sigma : Substitution G H} {V : Context G}
    {A : Formula G} {D : Context H} {C p q result}
    (h : applyInstantiated sigma V A D C p q = some result) :
    accepts result (.mk H (substituteContext sigma V ++ D) C) = true /\ result.hasCut = false := by
  unfold applyInstantiated at h
  cases input : instantiateAndEliminateCuts sigma V A p with
  | none => simp only [input] at h; cases h
  | some tree =>
    simp only [input] at h
    exact applyAndEliminateCutsCorrect h

theorem applyInstantiatedSucceeds_iff {G H} (sigma : Substitution G H)
    (V : Context G) (A : Formula G) (D : Context H) (C : Formula H) (p q : Tree) :
    (applyInstantiated sigma V A D C p q).isSome = true <->
      accepts p (.mk G V A) = true /\
      accepts q (.mk H (substituteFormula sigma A :: D) C) = true := by
  unfold applyInstantiated
  cases input : instantiateAndEliminateCuts sigma V A p with
  | none =>
    have no : Not (accepts p (.mk G V A) = true) := by
      intro yes
      have present := (instantiateAndEliminateCutsSucceeds_iff sigma V A p).mpr yes
      simp only [input] at present
      cases present
    change (false = true) <-> _
    simp only [Bool.false_eq_true, no, false_and]
  | some tree =>
    have yes := (instantiateAndEliminateCutsSucceeds_iff sigma V A p).mp (by simp only [input, Option.isSome_some])
    change (applyAndEliminateCuts tree q (substituteContext sigma V) D (substituteFormula sigma A) C).isSome = true <-> _
    simp only [applyAndEliminateCutsSucceeds_iff,
      (instantiateAndEliminateCutsCorrect input).1, yes, true_and]

end Logic.FirstOrder.Certificate.CutElimination
