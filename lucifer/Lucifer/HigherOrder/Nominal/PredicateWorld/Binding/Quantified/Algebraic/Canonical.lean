import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Binders

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G}

def base (S : Signature) (N : List (Ty S.arity)) : Base S N where
  fiber := fiber
  reindex := reindex
  fixed h a := denote h (.fixed a)
  pred h i args := denote h (.pred i args)
  all := universal
  ex := existential
  allPred := predicateUniversal
  exPred := predicateExistential
  generic := generic

theorem truth {P G} (h : History S N P G) (a : Formula S N P G) : (base S N).interp h a = denote h a := by
  induction a with
  | fixed a | pred i args => rfl
  | tensor a b ia ib | lolli a b ia ib | conj a b ia ib | plus a b ia ib =>
    simp only [Base.interp, ia, ib]; rfl
  | bang a ia | all s a ia | ex s a ia | nabla s allowed a ia | allPred K a ia | exPred K a ia =>
    simp only [Base.interp, ia]; rfl

def pack {P G} : Context S N P G -> Formula S N P G
  | [] => .fixed .one
  | a :: g => .tensor a (pack g)

theorem packProof (h : History S N P G) (g : Context S N P G) : Provable h g (pack g) := by
  induction g with
  | nil => exact .oneR
  | cons a g ih => exact .tensorR (Gamma := [a]) (Delta := g) .id ih

theorem packLeft {h : History S N P G} (g : Context S N P G) {d c} (p : Provable h (g ++ d) c) :
    Provable h (pack g :: d) c := by
  induction g generalizing d with
  | nil => exact .oneL p
  | cons a g ih =>
    exact .tensorL (.exchange (.swap _ _ _) (ih (.exchange List.perm_middle.symm p)))

theorem contextTruth (h : History S N P G) (g : Context S N P G) : (base S N).context h g = denote h (pack g) := by
  induction g with
  | nil => rfl
  | cons a g ih => rw [Base.context, truth, ih]; rfl

theorem fromProof {h : History S N P G} {g c} (p : Provable h g c) : (base S N).Valid h g c := by
  unfold Base.Valid
  rw [contextTruth, truth]
  apply packLeft g (d := [])
  simpa only [List.append_nil] using p

theorem reflects {h : History S N P G} {g c} (v : (base S N).Valid h g c) : Provable h g c := by
  unfold Base.Valid at v
  rw [contextTruth, truth] at v
  exact compose (packProof h g) v

/-- The canonical mixed-history model is constructed from explicit full-mode
    proofs. No cut-elimination or completeness theorem is used to build it. -/
def model (S : Signature) (N : List (Ty S.arity)) : Model S N where
  toBase := base S N
  identity h x := Quotient.inductionOn x (fun a => congrArg (denote h) (Action.applyIdentity a))
  compose m n x := Quotient.inductionOn x (fun a => congrArg (denote _) (Action.applyComposition m n a))
  naturality m a := by rw [truth, truth]; rfl
  one _ := rfl
  top _ := rfl
  zero _ := rfl
  allAdj h s x y := by
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        change Entails (w := .ordinary s h) ((Action.ofMap (.dropOrdinary h s)).apply a) b <-> Entails (w := h) a (.all s b)
        rw [termWeakeningApply]
        exact allAdjoint h a b
  exAdj h s x y := by
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        change Entails (w := h) (.ex s a) b <-> Entails (w := .ordinary s h) a ((Action.ofMap (.dropOrdinary h s)).apply b)
        rw [termWeakeningApply]
        exact exAdjoint h a b
  allPredAdj h K x y := by
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        change Entails (w := .predicate K h) ((Action.ofMap (.dropPredicate h K)).apply a) b <-> Entails (w := h) a (.allPred K b)
        rw [predicateWeakeningApply]
        exact allPredAdjoint h a b
  exPredAdj h K x y := by
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        change Entails (w := h) (.exPred K a) b <-> Entails (w := .predicate K h) a ((Action.ofMap (.dropPredicate h K)).apply b)
        rw [predicateWeakeningApply]
        exact exPredAdjoint h a b
  allMap _ _ x := Quotient.inductionOn x (fun _ => rfl)
  exMap _ _ x := Quotient.inductionOn x (fun _ => rfl)
  allPredMap _ _ x := Quotient.inductionOn x (fun _ => rfl)
  exPredMap _ _ x := Quotient.inductionOn x (fun _ => rfl)
  genericMap _ _ _ x := Quotient.inductionOn x (fun _ => rfl)
  termSection h t x := Quotient.inductionOn x (fun a => by
    change denote h ((Action.ofMap (.assignTerm t (.identity h))).apply ((Action.ofMap (.dropOrdinary h _)).apply a)) = denote h a
    rw [termWeakeningApply, termInstanceApply, Formula.instantiateTermWeaken])
  predicateSection h v x := Quotient.inductionOn x (fun a => by
    change denote h ((Action.ofMap (.assignPredicate v (.identity h))).apply ((Action.ofMap (.dropPredicate h _)).apply a)) = denote h a
    rw [predicateWeakeningApply, predicateInstanceApply, Formula.instantiatePredicateWeaken])
  genericMono h s allowed := by
    apply Lucifer.Quotient.onTwo
    exact fun a _ p => Derives.blockR (bodies := [a]) (g := []) p
  genericUnit h s allowed := Derives.oneL (Derives.blockR (bodies := []) (g := []) Derives.oneR)
  genericMul h s allowed := by
    apply Lucifer.Quotient.onTwo
    exact fun a b => Derives.tensorL (Derives.blockR (bodies := [a,b]) (g := [])
      (Derives.tensorR (Gamma := [a]) (Delta := [b]) Derives.id Derives.id))
  genericOutside h s allowed x y := by
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        change Entails (w := h) (.tensor (.nabla s allowed a) b)
          (.nabla s allowed (.tensor a ((Action.ofMap (.dropFresh h s allowed)).apply b)))
        rw [Action.freshApply]
        exact .tensorL (.blockR (bodies := [a]) (g := [b]) (.tensorR (Gamma := [a]) (Delta := [_]) .id .id))
  /- The fresh counit does not substitute an arbitrary term for the name. -/
  genericCounit h s allowed x := Quotient.inductionOn x (fun a => by
    change Entails (w := h) (.nabla s allowed ((Action.ofMap (.dropFresh h s allowed)).apply a)) a
    rw [Action.freshApply]
    exact .blockL (bodies := [a.substitute (weakeningSubstitution s)]) (g := []) .id)
  factDrop h f := by rw [truth]; exact Derives.factL f Derives.oneR
  factBox h f := by rw [truth]; exact Derives.promote (Reusable.factCons f Reusable.nil) Derives.id
  facts h fs f p := fromProof (Derives.facts p)
  inconsistent h fs p := by
    change (base S N).Valid h (fs.map Formula.fact) (.fixed .zero)
    apply fromProof
    simpa only [List.append_nil] using (Derives.absurdFacts (m := .full) (h := h) (g := []) (c := .fixed .zero) p)
  congruence m n fs same equal x := Quotient.inductionOn x (fun a => by
    have valid := fromProof (Derives.rewrite (InstanceEquality.substitute a m.terms n.terms m.predicates equal) Derives.id)
    unfold Base.Valid at valid
    rw [Base.append, Base.singleton, truth, truth] at valid
    change le (mul ((base S N).context _ (fs.map Formula.fact)) (denote _ (m.apply a))) (denote _ (n.apply a))
    change le (mul ((base S N).context _ (fs.map Formula.fact)) (denote _ ((a.substitute m.terms).replace m.predicates)))
      (denote _ ((a.substitute n.terms).replace n.predicates))
    rw [<- same]
    exact valid)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical
