import Lucifer.HigherOrder.Nominal.Inductive.Positive.Derivation
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Derivation

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Strict
open Equational
open Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (liftSubstitution weakeningSubstitution instantiateSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

mutual
  def embed {G} (a : Mutual.Formula S N G) : Formula S N G :=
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
    | .mu b i args => .mu (fun j => embedBody (b j)) i args

  def embedBody {P G} (b : Mutual.Body S N P G) : Body S N P G :=
    match b with
    | .recur i args => .recur i args
    | .fixed a => .fixed (embed a)
    | .tensor a b => .tensor (embedBody a) (embedBody b)
    | .conj a b => .conj (embedBody a) (embedBody b)
    | .plus a b => .plus (embedBody a) (embedBody b)
    | .lolli a b => .lolli (.fixed (embed a)) (embedBody b)
    | .bang a => .bang (embedBody a)
    | .all s a => .all s (embedBody a)
    | .ex s a => .ex s (embedBody a)
    | .nabla s allowed a => .nabla s allowed (embedBody a)
end

def embedContext {G} (g : Mutual.Context S N G) : Context S N G := g.map embed

theorem embedSubstitution {G H} (a : Mutual.Formula S N G) (sigma : Substitution S G H) :
    embed (Mutual.substituteFormula sigma a) = substituteFormula sigma (embed a) := by
  match a with
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero | .mu _ _ _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Mutual.substituteFormula, embed, substituteFormula, embedSubstitution a sigma, embedSubstitution b sigma]
  | .bang a => simp only [Mutual.substituteFormula, embed, substituteFormula, embedSubstitution a sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Mutual.substituteFormula, embed, substituteFormula, embedSubstitution a (liftSubstitution s sigma)]
termination_by structural a

theorem embedWeaken {G} (s : Ty S.arity) (a : Mutual.Formula S N G) :
    embed (Mutual.weakenFormula s a) = weakenFormula s (embed a) := embedSubstitution a _

theorem embedWeakenContext {G} (s : Ty S.arity) (g : Mutual.Context S N G) :
    embedContext (Mutual.weakenContext s g) = weakenContext s (embedContext g) := by
  simp only [embedContext, Mutual.weakenContext, weakenContext, List.map_map, Function.comp_def, embedWeaken]

theorem embedInstantiate {G s} (a : Mutual.Formula S N (s :: G)) (t : Term S G s) :
    embed (Mutual.instantiate s t a) = instantiate s t (embed a) := embedSubstitution a _

theorem embedTest {G} (f : Fact S N G) : embed (Mutual.testFormula f) = testFormula f := by
  cases f <;> rfl

theorem embedReusable {G} {g : Mutual.Context S N G} (h : Mutual.Reusable g) : Reusable (embedContext g) := by
  intro a ha
  let .intro b (.intro hb eq) := List.mem_map.mp ha
  let .intro c hc := h b hb
  subst b
  subst a
  exact .intro (embed c) rfl

theorem embedContextAppend {G} (g d : Mutual.Context S N G) :
    embedContext (g ++ d) = embedContext g ++ embedContext d := List.map_append ..

theorem embedNablaContext {G s} (allowed : List.Mem s N) (g : Mutual.Context S N (s :: G)) :
    embedContext (g.map (.nabla s allowed)) = (embedContext g).map (.nabla s allowed) := by
  simp only [embedContext, List.map_map, Function.comp_def, embed]

theorem embedFill {P G} (b : Mutual.Body S N P G) (i : Mutual.Assignment S N P) :
    embed (b.fill i) = (embedBody b).fill (fun j => embed (i j)) := by
  match b with
  | .recur j args => exact embedSubstitution (i j) args
  | .fixed a => rfl
  | .tensor a b | .conj a b | .plus a b => simp only [Mutual.Body.fill, embed, embedBody, Pattern.fill, embedFill a i, embedFill b i]
  | .lolli a b | .bang b => simp only [Mutual.Body.fill, embed, embedBody, Pattern.fill, embedFill b i]
  | .all s a | .ex s a | .nabla s allowed a => simp only [Mutual.Body.fill, embed, embedBody, Pattern.fill, embedFill a i]
termination_by structural b

theorem embedDefinition {P} (b : Mutual.Family S N P) {K} (i : Slot P K) :
    embed (Mutual.definition b i) = definition (fun j => embedBody (b j)) i := rfl

theorem embedDerivation {G m} {w : World S N G} {g c} (p : Mutual.Derives m w g c) :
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
    exact .exL (by simpa only [embedContext, List.map_cons, Mutual.weakenContext, weakenContext,
      List.map_map, Function.comp_def, embedInstantiate, embedWeaken] using ih)
  | nablaR _ ih => exact .nablaR (by simpa only [embedWeakenContext] using ih)
  | nablaL _ ih =>
    exact .nablaL (by simpa only [embedContext, List.map_cons, Mutual.weakenContext, weakenContext,
      List.map_map, Function.comp_def, embedWeaken] using ih)
  | generic _ ih =>
    exact .generic (by simpa only [embedContext, List.map_cons, Mutual.weakenContext, weakenContext,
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
  | muR _ ih =>
    apply Derives.muR
    simpa only [embedSubstitution, embedFill, embedDefinition] using ih
  | @muL P G K w b i args args' inv gamma c step related client ih jh =>
    apply Derives.muL (I := fun j => embed (inv j)) _ related
    . simpa only [embedContext, List.map_cons, embedSubstitution] using jh
    . intro J j
      simpa only [embedContext, List.map_cons, List.map_nil, embedFill] using ih j
  | cut eq _ _ ih jh => simpa only [embedContext, List.map_append] using Derives.cut eq ih jh

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Strict
