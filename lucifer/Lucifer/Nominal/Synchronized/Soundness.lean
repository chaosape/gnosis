import Lucifer.Nominal.Synchronized.Derivation
import Lucifer.Nominal.Linear.Soundness

namespace Lucifer.Nominal.Synchronized
open FirstOrder
variable {N : List Ty}

/-- A common name is chosen only after fixing all splits in the context.
    The finite union of exceptional sets retains every resource occurrence. -/
theorem contextCofinite {G : List Ty} (M : Linear.Model N) (s : Ty)
    (allowed : List.Mem s N) (bodies : Linear.Context N (s :: G))
    (env : Environment M.base G) {r}
    (input : Linear.interpContext M (bodies.map (Linear.Formula.nabla s allowed)) env r) :
    Cofinite (fun a => Linear.interpContext M bodies
      (extendEnvironment s ((M.domains s allowed).atom a) env) r) := by
  induction bodies generalizing r with
  | nil => exact .intro [] (fun _ _ => input)
  | cons A bodies ih =>
    apply M.resources.pcm.starCases input
    intro x y split ha tail
    let .intro E he := ha
    let .intro F hf := ih tail
    refine .intro (E ++ F) (fun a fresh => ?_)
    have both := outsideAppend.mp fresh
    exact M.resources.pcm.starIntro split (he a both.1) (hf a both.2)

theorem blockRightSound {G : List Ty} {s : Ty} {allowed : List.Mem s N}
    {bodies : Linear.Context N (s :: G)} {Gamma : Linear.Context N G}
    {B : Linear.Formula N (s :: G)}
    (premise : Linear.Valid (bodies ++ Linear.weakenContext s Gamma) B) :
    Linear.Valid (bodies.map (Linear.Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B) := by
  intro M env r input
  rw [Linear.interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  refine .intro E (fun a fresh => ?_)
  apply premise M (extendEnvironment s ((M.domains s allowed).atom a) env) r
  rw [Linear.interpContextAppend, Linear.weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a fresh) hg

theorem blockLeftSound {G : List Ty} {s : Ty} {allowed : List.Mem s N}
    {bodies : Linear.Context N (s :: G)} {Gamma : Linear.Context N G}
    {C : Linear.Formula N G}
    (premise : Linear.Valid (bodies ++ Linear.weakenContext s Gamma) (Linear.weakenFormula s C)) :
    Linear.Valid (bodies.map (Linear.Formula.nabla s allowed) ++ Gamma) C := by
  intro M env r input
  rw [Linear.interpContextAppend] at input
  apply M.resources.pcm.starCases input
  intro x y split hb hg
  let .intro E he := contextCofinite M s allowed bodies env hb
  let .intro a fresh := existsFresh E
  have body := premise M (extendEnvironment s ((M.domains s allowed).atom a) env) r
  rw [Linear.weakenFormulaInterp] at body
  apply body
  rw [Linear.interpContextAppend, Linear.weakenContextInterp]
  exact M.resources.pcm.starIntro split (he a fresh) hg

theorem soundness {m : Mode} {G : List Ty} {Gamma : Linear.Context N G} {C : Linear.Formula N G}
    (proof : Derives m Gamma C) : Linear.Valid Gamma C := by
  induction proof with
  | id => exact Linear.identitySound
  | exchange perm _ ih => exact Linear.exchangeSound perm ih
  | oneR => exact Linear.oneRightSound
  | oneL _ ih => exact Linear.oneLeftSound ih
  | tensorR _ _ ih jh => exact Linear.tensorRightSound ih jh
  | tensorL _ ih => exact Linear.tensorLeftSound ih
  | lolliR _ ih => exact Linear.lolliRightSound ih
  | lolliL _ _ ih jh => exact Linear.lolliLeftSound ih jh
  | withR _ _ ih jh => exact Linear.withRightSound ih jh
  | withL1 _ ih => exact Linear.withLeftOneSound ih
  | withL2 _ ih => exact Linear.withLeftTwoSound ih
  | plusR1 _ ih => exact Linear.plusRightOneSound ih
  | plusR2 _ ih => exact Linear.plusRightTwoSound ih
  | plusL _ _ ih jh => exact Linear.plusLeftSound ih jh
  | topR => exact Linear.topRightSound
  | zeroL => exact Linear.zeroLeftSound
  | promote reusable _ ih => exact Linear.promoteSound reusable ih
  | derelict _ ih => exact Linear.derelictSound ih
  | weaken _ ih => exact Linear.weakenSound ih
  | contract _ ih => exact Linear.contractSound ih
  | allR _ ih => exact Linear.allRightSound ih
  | allL _ ih => exact Linear.allLeftSound ih
  | exR _ ih => exact Linear.exRightSound ih
  | exL _ ih => exact Linear.exLeftSound ih
  | nablaR _ ih => exact Linear.nablaRightSound ih
  | nablaL _ ih => exact Linear.nablaLeftSound ih
  | generic _ ih => exact Linear.genericSound ih
  | blockR _ ih => exact blockRightSound ih
  | blockL _ ih => exact blockLeftSound ih
  | cut _ _ _ ih jh => exact Linear.cutSound ih jh

end Lucifer.Nominal.Synchronized
