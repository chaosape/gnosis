import Lucifer.Nominal.Scoped.Metatheory

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

/-- Semantic equality validates substitution in any formula template. This
    theorem does not add an inference rule to the checked calculus. -/
theorem equalityTransportValid {G s} (hist : History N G) (t u : Term G s)
    (A : Formula N (s :: G)) :
    Valid hist [.equal t u, instantiate s t A] (instantiate s u A) := by
  intro M env legal r input
  let .intro x (.intro y (.intro join (.intro eq body))) := input
  rw [interpContextSingleton] at body
  have same : interp M (instantiate s t A) env = interp M (instantiate s u A) env := by
    rw [interpInstantiate, interpInstantiate, eq.2]
  rw [same] at body
  exact interpStable M _ env join eq.1 body

/-- An impossible freshness assumption has no resource interpretation. -/
theorem selfFreshEliminationValid {G s} (hist : History N G)
    (allowed : List.Mem s N) (t : Term G s) (C : Formula N G) :
    Valid hist [.fresh s allowed t t] C := by
  intro M env legal r input
  rw [interpContextSingleton] at input
  let .intro _ (.intro a (.intro eq apart)) := input
  rw [eq, (M.domains s allowed).atomNames] at apart
  exact (apart (.head _)).elim

/-- The current test introduction/discard rules do not yet exploit impossible
    freshness assumptions. This is a checked limitation, not a model claim. -/
theorem noSelfFreshElimination {G s} (hist : History N G)
    (allowed : List.Mem s N) (t : Term G s) :
    Not (Provable hist [.fresh s allowed t t] .zero) := by
  intro proof
  have projected := forgetDerivation proof
  apply Synchronized.consistency (N := N) (G := G)
  simpa only [List.nil_append, forget] using Synchronized.cutAdmissible
    (G := []) (D := []) Synchronized.Derives.oneR (Synchronized.cutElimination projected) |>.ofCutFree .full

/-- Forgetting tests proves that general Leibniz rewriting is not derivable
    from the initial rules, even when a true equality would justify it. -/
theorem noEqualityTransport (s : Ty) :
    let x : Term [s,s] s := freshTerm s
    let y : Term [s,s] s := weaken s (freshTerm s)
    Not (Provable (N := N) (.ordinary s (.ordinary s .empty))
      [.equal x y, embed (Linear.namedToken s x)] (embed (Linear.namedToken s y))) := by
  intro x y proof
  have projected := forgetDerivation proof
  let env : Environment (Linear.bagModel (N := N)).base [s,s] :=
    extendEnvironment s (0 : Name) (extendEnvironment s (1 : Name) (fun i => nomatch i))
  have input : Linear.interpContext Linear.bagModel
      (([.equal x y, embed (Linear.namedToken s x)] : Context N [s,s]).map forget) env (Bag.single 0) := by
    refine .intro Bag.empty (.intro (Bag.single 0) (.intro ?_ (.intro rfl ?_)))
    . exact (Linear.bagModel.resources.pcm.leftId _ _).mpr rfl
    . simp only [List.map_cons, List.map_nil]
      rw [Linear.interpContextSingleton, forgetEmbed]
      rfl
  have output := Synchronized.soundness projected Linear.bagModel env (Bag.single 0) input
  rw [forgetEmbed] at output
  change Bag.single 0 = Bag.single 1 at output
  have counts := congrArg (fun r : Bag => r.count 0) output
  simp [Bag.single] at counts

/-- The test semantics is not a completeness theorem for the initial rules,
    independently of the additive-distribution separation. -/
theorem testSemanticsIncomplete (s : Ty) (allowed : List.Mem s N) :
    Not (forall {G : List Ty} (hist : History N G) (Gamma : Context N G) (C : Formula N G),
      Valid hist Gamma C -> Provable hist Gamma C) := by
  intro complete
  exact noSelfFreshElimination (.ordinary s .empty) allowed (freshTerm s)
    (complete _ _ _ (selfFreshEliminationValid _ allowed (freshTerm s) .zero))

end Lucifer.Nominal.Scoped
