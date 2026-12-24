import Lucifer.HigherOrder.Nominal.Inductive.Positive.Erasure

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Lucifer.HigherOrder.Quantified (liftSubstitution weakeningSubstitution instantiateSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def embed {G} (a : Scoped.Formula S N G) : Formula S N G :=
  match a with
  | .atom p args => .atom p args
  | .equal t u => .equal t u
  | .fresh s allowed n v => .fresh s allowed n v
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor a b => .tensor (embed a) (embed b)
  | .lolli a b => .lolli (embed a) (embed b)
  | .conj a b => .conj (embed a) (embed b)
  | .plus a b => .plus (embed a) (embed b)
  | .bang a => .bang (embed a)
  | .all s a => .all s (embed a)
  | .ex s a => .ex s (embed a)
  | .nabla s allowed a => .nabla s allowed (embed a)

def embedContext {G} (g : Scoped.Context S N G) : Context S N G := g.map embed

theorem embedSubstitution {G H} (a : Scoped.Formula S N G) (sigma : Substitution S G H) :
    embed (Scoped.substituteFormula sigma a) = substituteFormula sigma (embed a) := by
  induction a generalizing H with
  | atom | equal | fresh | one | top | zero => rfl
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh =>
    simp only [Scoped.substituteFormula, embed, substituteFormula, ih, jh]
  | bang a ih => simp only [Scoped.substituteFormula, embed, substituteFormula, ih]
  | all s a ih | ex s a ih | nabla s allowed a ih =>
    simp only [Scoped.substituteFormula, embed, substituteFormula, ih]

theorem embedWeaken {G} (s : Ty S.arity) (a : Scoped.Formula S N G) :
    embed (Scoped.weakenFormula s a) = weakenFormula s (embed a) := embedSubstitution a _

theorem embedWeakenContext {G} (s : Ty S.arity) (g : Scoped.Context S N G) :
    embedContext (Scoped.weakenContext s g) = weakenContext s (embedContext g) := by
  simp only [embedContext, Scoped.weakenContext, weakenContext, List.map_map, Function.comp_def, embedWeaken]

theorem embedInstantiate {G s} (a : Scoped.Formula S N (s :: G)) (t : Term S G s) :
    embed (Scoped.instantiate s t a) = instantiate s t (embed a) := embedSubstitution a _

theorem embedTest {G} (f : Fact S N G) : embed (Equational.testFormula f) = testFormula f := by
  cases f <;> rfl

theorem embedReusable {G} {g : Scoped.Context S N G} (h : Scoped.Reusable g) : Reusable (embedContext g) := by
  intro a ha
  let .intro b (.intro hb eq) := List.mem_map.mp ha
  let .intro c hc := h b hb
  subst b
  subst a
  exact .intro (embed c) rfl

theorem embedContextAppend {G} (g d : Scoped.Context S N G) :
    embedContext (g ++ d) = embedContext g ++ embedContext d := List.map_append ..

theorem embedNablaContext {G s} (allowed : List.Mem s N) (g : Scoped.Context S N (s :: G)) :
    embedContext (g.map (.nabla s allowed)) = (embedContext g).map (.nabla s allowed) := by
  simp only [embedContext, List.map_map, Function.comp_def, embed]

theorem embedDerivation {G m} {w : World S N G} {g c} (p : Equational.Derives m w g c) :
    Derives m w (embedContext g) (embed c) := by
  induction p with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map embed) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [embedContext, List.map_append, embed] using Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [embedContext, List.map_cons, List.map_append, embed] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (embedReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR (by simpa only [embedWeakenContext] using ih)
  | allL _ ih => exact .allL (by simpa only [embedContext, List.map_cons, embedInstantiate] using ih)
  | exR _ ih => exact .exR (by simpa only [embedInstantiate] using ih)
  | exL _ ih =>
    exact .exL (by simpa only [embedContext, List.map_cons, Scoped.weakenContext, weakenContext,
      List.map_map, Function.comp_def, embedInstantiate, embedWeaken] using ih)
  | nablaR _ ih => exact .nablaR (by simpa only [embedWeakenContext] using ih)
  | nablaL _ ih =>
    exact .nablaL (by simpa only [embedContext, List.map_cons, Scoped.weakenContext, weakenContext,
      List.map_map, Function.comp_def, embedWeaken] using ih)
  | generic _ ih =>
    exact .generic (by simpa only [embedContext, List.map_cons, Scoped.weakenContext, weakenContext,
      List.map_map, Function.comp_def, embedWeaken] using ih)
  | blockR _ ih =>
    have body := ih
    rw [embedContextAppend, embedWeakenContext] at body
    simpa only [embedContext, List.map_append, List.map_map, Function.comp_def, embed] using Derives.blockR body
  | blockL _ ih =>
    rw [embedContextAppend, embedNablaContext]
    exact .blockL (by simpa only [embedContextAppend, embedWeakenContext, embedWeaken] using ih)
  | freshR fact _ ih => exact .freshR fact ih
  | equalR fact _ ih => exact .equalR fact ih
  | freshL _ ih => exact .freshL ih
  | equalL _ ih => exact .equalL ih
  | atomEq eq => exact .atomEq eq
  | testL f _ ih => simpa only [embedContext, List.map_cons, embedTest] using Derives.testL f ih
  | absurd no => exact .absurd no
  | cut eq _ _ ih jh => simpa only [embedContext, List.map_append] using Derives.cut eq ih jh

theorem eraseEmbed {G} (a : Scoped.Formula S N G) : erase (embed a) = a := by
  induction a with
  | atom | equal | fresh | one | top | zero => rfl
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => simp only [embed, erase, ih, jh]
  | bang a ih | all s a ih | ex s a ih | nabla s allowed a ih => simp only [embed, erase, ih]

theorem noMuEmbed {G} (a : Scoped.Formula S N G) : NoMu (embed a) := by
  induction a with
  | atom | equal | fresh | one | top | zero => trivial
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => exact .intro ih jh
  | bang a ih | all s a ih | ex s a ih | nabla s allowed a ih => exact ih

theorem noMuEmbedContext {G} (g : Scoped.Context S N G) : NoMuContext (embedContext g) := by
  induction g with
  | nil => trivial
  | cons a g ih => exact .intro (noMuEmbed a) ih

theorem eraseEmbedContext {G} (g : Scoped.Context S N G) : eraseContext (embedContext g) = g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [eraseContext, embedContext, List.map_cons, eraseEmbed] at ih |-
    exact congrArg (List.cons a) ih

/-- Full conservativity, including proofs that use induction internally. -/
theorem coreConservative {G} {w : World S N G} {g c} :
    Provable w (embedContext g) (embed c) <-> Equational.Provable w g c := by
  constructor
  . intro h
    have result := coreReflection h (noMuEmbedContext g) (noMuEmbed c)
    rw [eraseEmbedContext, eraseEmbed] at result
    exact result.ofCutFree .full
  . exact embedDerivation

end Lucifer.HigherOrder.Nominal.Inductive.Positive
