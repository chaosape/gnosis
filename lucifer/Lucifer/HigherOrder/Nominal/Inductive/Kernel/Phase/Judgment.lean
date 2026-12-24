import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase.QuantifierOperations

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N G : List (Ty S.arity)}

theorem predicateEq {K H} {x y : Predicate S N K} (eq : @Eq (Predicate S N K) x y)
    (w : World S N H) (a : Substitution S K H) (g) : x w a g = y w a g :=
  congrArg (fun p : Predicate S N K => p w a g) eq

/-- Derivation interpretation quantifies over all legal future worlds and all
    resource realizers, not only the syntactic assumption context. -/
def Realizes (w : World S N G) (g : Context S N G) (c : Formula S N G) : Prop :=
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall r, context g v sigma r -> interpretFormula c v sigma r

theorem Realizes.identity (w : World S N G) (a : Formula S N G) : Realizes w [a] a := by
  intro H v sigma legal r h
  rwa [predicateEq (contextSingleton a)] at h

theorem Realizes.exchange {w : World S N G} {g d c} (p : g.Perm d)
    (h : Realizes w g c) : Realizes w d c := by
  intro H v sigma legal r hr
  rw [<- predicateEq (contextPerm p)] at hr
  exact h v sigma legal r hr

theorem Realizes.oneRight (w : World S N G) : Realizes w [] .one := fun _ _ _ _ h => h

theorem Realizes.oneLeft {w : World S N G} {g c} (h : Realizes w g c) : Realizes w (.one :: g) c := by
  intro H v sigma legal r hr
  change tensor unit (context g) v sigma r at hr
  rw [predicateEq (tensorUnit (contextClosed g) (contextNatural g))] at hr
  exact h v sigma legal r hr

theorem Realizes.tensorRight {w : World S N G} {g d a b}
    (h : Realizes w g a) (k : Realizes w d b) : Realizes w (g ++ d) (.tensor a b) := by
  intro H v sigma legal r hr
  rw [predicateEq (contextAppend g d)] at hr
  refine @localTensor S N G H v sigma (context g) (context d)
    (interpretFormula (.tensor a b)) (formulaCandidate _).closed ?_ r hr
  intro J u tau permitted l t hl ht
  exact @tensorIntro S N G J (interpretFormula a) (interpretFormula b)
    (formulaCandidate a).natural (formulaCandidate b).natural u _ l t
    (h u _ (legal.compose permitted) l hl) (k u _ (legal.compose permitted) t ht)

theorem Realizes.tensorLeft {w : World S N G} {g a b c}
    (h : Realizes w (a :: b :: g) c) : Realizes w (.tensor a b :: g) c := by
  intro H v sigma legal r hr
  change tensor (tensor (interpretFormula a) (interpretFormula b)) (context g) v sigma r at hr
  rw [predicateEq (tensorAssoc (formulaCandidate a).natural (formulaCandidate b).natural (contextNatural g))] at hr
  exact h v sigma legal r hr

theorem Realizes.lolliRight {w : World S N G} {g a b}
    (h : Realizes w (a :: g) b) : Realizes w g (.lolli a b) := by
  intro H v sigma legal r hr
  refine @enter S N G (arrow (interpretFormula a) (interpretFormula b)) (arrowNatural _ _) H v sigma r ?_
  intro J u tau permitted d hd
  exact h u _ (legal.compose permitted) _
    (tensorIntro (formulaCandidate a).natural (contextNatural g) hd (contextNatural g sigma tau permitted r hr))

theorem Realizes.withRight {w : World S N G} {g a b}
    (h : Realizes w g a) (k : Realizes w g b) : Realizes w g (.conj a b) :=
  fun v sigma legal r hr => .intro (h v sigma legal r hr) (k v sigma legal r hr)

theorem Realizes.withLeftOne {w : World S N G} {g a b c}
    (h : Realizes w (a :: g) c) : Realizes w (.conj a b :: g) c := by
  intro H v sigma legal r hr
  apply h v sigma legal r
  exact tensorMono (fun _ _ _ hh => hh.left) (fun _ _ _ hh => hh) v sigma r hr

theorem Realizes.withLeftTwo {w : World S N G} {g a b c}
    (h : Realizes w (b :: g) c) : Realizes w (.conj a b :: g) c := by
  intro H v sigma legal r hr
  apply h v sigma legal r
  exact tensorMono (fun _ _ _ hh => hh.right) (fun _ _ _ hh => hh) v sigma r hr

theorem Realizes.plusRightOne {w : World S N G} {g a b}
    (h : Realizes w g a) : Realizes w g (.plus a b) := by
  intro H v sigma legal r hr
  exact @enter S N G (union (interpretFormula a) (interpretFormula b))
    (unionNatural (formulaCandidate a).natural (formulaCandidate b).natural) H v sigma r (.inl (h v sigma legal r hr))

theorem Realizes.plusRightTwo {w : World S N G} {g a b}
    (h : Realizes w g b) : Realizes w g (.plus a b) := by
  intro H v sigma legal r hr
  exact @enter S N G (union (interpretFormula a) (interpretFormula b))
    (unionNatural (formulaCandidate a).natural (formulaCandidate b).natural) H v sigma r (.inr (h v sigma legal r hr))

theorem Realizes.topRight (w : World S N G) (g) : Realizes w g .top := fun _ _ _ _ _ => True.intro

theorem Realizes.zeroLeft (w : World S N G) (g) (c) : Realizes w (.zero :: g) c := by
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  refine appendLeft (formulaCandidate c).closed ?_ hd
  intro L z rho admitted f hf
  exact hf.elim

theorem Realizes.derelict {w : World S N G} {g a c} (h : Realizes w (a :: g) c) :
    Realizes w (.bang a :: g) c := by
  intro H v sigma legal r hr
  exact h v sigma legal r (tensorMono (unbox (formulaCandidate a).closed) (fun _ _ _ hh => hh) v sigma r hr)

theorem Realizes.weaken {w : World S N G} {g a c} (h : Realizes w g c) : Realizes w (.bang a :: g) c := by
  intro H v sigma legal r hr
  have value : tensor unit (context g) v sigma r := tensorMono (bangDrop (interpretFormula a)) (fun _ _ _ hh => hh) v sigma r hr
  rw [predicateEq (tensorUnit (contextClosed g) (contextNatural g))] at value
  exact h v sigma legal r value

theorem Realizes.contract {w : World S N G} {g a c} (h : Realizes w (.bang a :: .bang a :: g) c) :
    Realizes w (.bang a :: g) c := by
  intro H v sigma legal r hr
  have value : tensor (tensor (bang (interpretFormula a)) (bang (interpretFormula a))) (context g) v sigma r :=
    tensorMono (bangCopy (formulaCandidate a).natural) (fun _ _ _ hh => hh) v sigma r hr
  rw [predicateEq (tensorAssoc (x := bang (interpretFormula a)) (y := bang (interpretFormula a)) (closeNatural _) (closeNatural _) (contextNatural g))] at value
  exact h v sigma legal r value

theorem Realizes.plusLeft {w : World S N G} {g a b c}
    (h : Realizes w (a :: g) c) (k : Realizes w (b :: g) c) : Realizes w (.plus a b :: g) c := by
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  refine appendLeft (formulaCandidate c).closed ?_ hd
  intro L z rho admitted f hf
  have tail := contextNatural g _ rho admitted e he
  rw [argsAssociative] at tail hf |-
  cases hf with
  | inl ha =>
    exact h z _ (legal.compose (permitted.compose admitted)) _
      (tensorIntro (formulaCandidate a).natural (contextNatural g) ha tail)
  | inr hb =>
    exact k z _ (legal.compose (permitted.compose admitted)) _
      (tensorIntro (formulaCandidate b).natural (contextNatural g) hb tail)

theorem Realizes.lolliLeft {w : World S N G} {g d a b c}
    (h : Realizes w g a) (k : Realizes w (b :: d) c) : Realizes w (.lolli a b :: g ++ d) c := by
  intro H v sigma legal r hr
  have perm : (.lolli a b :: g ++ d).Perm (g ++ .lolli a b :: d) := List.perm_middle.symm
  rw [predicateEq (contextPerm perm), predicateEq (contextAppend g (.lolli a b :: d))] at hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted l t hl ht
  refine appendRight (formulaCandidate c).closed (formulaCandidate c).natural ?_ ht
  intro L z rho admitted f hf
  let .intro e (.intro q (.intro eq (.intro he hq))) := hf
  subst f
  have producer := h z _ (legal.compose (permitted.compose admitted)) _ (by
    simpa only [argsAssociative] using contextNatural g _ rho admitted l hl)
  have consumer : arrow (interpretFormula a) (interpretFormula b) z
      (composeSubstitution (composeSubstitution sigma tau) rho) e :=
    lolliElim (formulaCandidate a).natural (formulaCandidate b).natural (formulaCandidate b).closed z _ e he
  have body := arrowHere consumer (by simpa only [argsAssociative] using producer)
  rw [<- List.append_assoc, argsAssociative]
  apply k z _ (legal.compose (permitted.compose admitted))
  exact tensorIntro (formulaCandidate b).natural (contextNatural d)
    (by simpa only [argsAssociative] using body) (by simpa only [argsAssociative] using hq)

theorem Realizes.promote {w : World S N G} {g a} (reusable : Reusable g) (h : Realizes w g a) :
    Realizes w g (.bang a) := by
  intro H v sigma legal r hr
  have boxed : bang (context g) v sigma r := contextReusable reusable v sigma r hr
  refine @localClose S N G H v sigma (Phase.reusable (context g)) (bang (interpretFormula a))
    (closeClosed _) ?_ r boxed
  intro J u tau permitted d hd
  exact @enter S N G (Phase.reusable (interpretFormula a)) (reusableNatural (formulaCandidate a).natural)
    J u _ d (.intro hd.left (h u _ (legal.compose permitted) d hd.right))

theorem Realizes.cut {w : World S N G} {g d a c} (h : Realizes w g a) (k : Realizes w (a :: d) c) :
    Realizes w (g ++ d) c := by
  intro H v sigma legal r hr
  rw [predicateEq (contextAppend g d)] at hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted l t hl ht
  exact k u _ (legal.compose permitted) _
    (tensorIntro (formulaCandidate a).natural (contextNatural d) (h u _ (legal.compose permitted) l hl) ht)

theorem interpretDefinition {K} (b : Body S N K K) :
    @Eq (Predicate S N K) (interpretFormula (definition b)) (least (interpretBody b)) := by
  funext H w a g
  rfl

theorem Realizes.fold {K} {w : World S N G} {g} (b : Body S N K K) (args : Substitution S K G)
    (h : Realizes w g (substituteFormula args (b.fill (definition b)))) : Realizes w g (.mu b args) := by
  intro H v sigma legal r hr
  have value := h v sigma legal r hr
  rw [predicateEq (interpretFormulaSubstitution _ _)] at value
  change interpretFormula (b.fill (definition b)) v (composeSubstitution args sigma) r at value
  rw [predicateEq (interpretBodyFill _ _)] at value
  rw [interpretDefinition] at value
  exact leastFold (interpretBody b) (interpretBodyMonotone b) v _ r value

theorem Realizes.induction {K} {w : World S N G} {g c} (b : Body S N K K) (i : Formula S N K)
    (args args' : Substitution S K G)
    (step : Realizes (parameterWorld K) [b.fill i] i) (related : SubstitutionsEqual w args args')
    (consumer : Realizes w (substituteFormula args' i :: g) c) : Realizes w (.mu b args :: g) c := by
  have pre : PreFixed (interpretBody b) (interpretFormula i) := by
    intro H v a r hr
    apply step v a (.intro (instantiateWorld v a) (instantiateWorldTerms v a)) r
    rw [predicateEq (contextSingleton _), predicateEq (interpretBodyFill b i)]
    exact hr
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  have leastValue : least (interpretBody b) u (composeSubstitution args (composeSubstitution sigma tau)) d := hd
  have invariant := leastInduction (interpretBody b) (.intro i (formulaCandidate i)) pre u _ d leastValue
  have eq : SubstitutionsEqual u (composeSubstitution args (composeSubstitution sigma tau))
      (composeSubstitution args' (composeSubstitution sigma tau)) := by
    let .intro map terms := legal.compose permitted
    intro t v
    have proof := map.transport (related v)
    simpa only [Fact.substitute, <- terms] using proof
  have changed := (formulaCandidate i).respectful u _ _ eq d invariant
  apply consumer u _ (legal.compose permitted)
  refine tensorIntro (formulaCandidate (substituteFormula args' i)).natural (contextNatural g) ?_ he
  rw [predicateEq (interpretFormulaSubstitution i args')]
  exact changed

/-- A proof of this stronger interpretation yields a cut-free proof directly. -/
theorem Realizes.reflects {w : World S N G} {g c} (h : Realizes w g c) : CutFree w g c := by
  have member := contextMember g w (identitySubstitution G)
  rw [contextIdentity] at member
  have result := (formulaCandidate c).reflects w (identitySubstitution G) g
    (h w (identitySubstitution G) (Admissible.identity w) g member)
  simpa only [proof, substituteFormulaIdentity] using result

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Phase
