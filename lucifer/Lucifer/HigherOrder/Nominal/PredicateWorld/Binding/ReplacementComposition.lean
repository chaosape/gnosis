import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementNaturality
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldAction

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Composition in a fixed capture context. Formal arguments are retained
    while the second replacement is raised across them. -/
def Replacement.bind {P Q R G} (r : Replacement S N P Q G) (q : Replacement S N Q R G) : Replacement S N P R G :=
  fun i => (r i).replace (q.mapTerms (captureArguments _ G))

theorem Replacement.composeBind {P Q R G H} (r : Replacement S N P Q G) (sigma : Substitution S G H)
    (q : Replacement S N Q R H) :
    @Eq (Replacement S N P R H) (Replacement.compose r sigma q) (Replacement.bind (r.mapTerms sigma) q) := rfl

theorem Replacement.bindMapTerms {P Q R G H} (r : Replacement S N P Q G) (q : Replacement S N Q R G)
    (sigma : Substitution S G H) :
    @Eq (Replacement S N P R H) (Replacement.mapTerms (Replacement.bind r q) sigma)
      (Replacement.bind (r.mapTerms sigma) (q.mapTerms sigma)) := by
  funext K i
  change ((r i).replace (q.mapTerms (captureArguments K G))).substitute (underArguments K sigma) = _
  rw [Formula.replaceSubstitute, Replacement.mapTermsComposition, captureUnder]
  change _ = ((r i).substitute (underArguments K sigma)).replace (Replacement.mapTerms (q.mapTerms sigma) (captureArguments K H))
  rw [Replacement.mapTermsComposition]

theorem Replacement.bindLift {P Q R G} (K : List (Ty S.arity)) (r : Replacement S N P Q G) (q : Replacement S N Q R G) :
    @Eq (Replacement S N (K :: P) (K :: R) G) (Replacement.bind (Replacement.lift K r) (Replacement.lift K q))
      (Replacement.lift K (Replacement.bind r q)) := by
  funext J i
  cases i with
  | here =>
    change (Formula.pred .here (formalArguments K G)).replace (Replacement.mapTerms (Replacement.lift K q) (captureArguments K G)) = _
    rw [Replacement.liftMapTerms]
    exact formalOpen .here (formalArguments K G)
  | there i =>
    change ((r i).rename (fun i => .there i)).replace (Replacement.mapTerms (Replacement.lift K q) (captureArguments J G)) = _
    rw [Replacement.liftMapTerms, Formula.renameReplace]
    exact ((r i).replaceRename (q.mapTerms (captureArguments J G)) (fun i => .there i)).symm

theorem Formula.openReplace {P Q K G} (a : Formula S N P (K ++ G)) (args : Substitution S K G) (q : Replacement S N P Q G) :
    (a.openArguments args).replace q = (a.replace (q.mapTerms (captureArguments K G))).openArguments args := by
  unfold openArguments
  rw [Formula.replaceSubstitute, Replacement.mapTermsComposition, captureOpen, Replacement.mapTermsIdentity]

/-- Literal syntax equality, including arbitrary open replacements under
    term, nominal and predicate binders. No interpretations or cut theorem
    enter this proof. -/
theorem Formula.replaceComposition {P G} (a : Formula S N P G) {Q R}
    (r : Replacement S N P Q G) (q : Replacement S N Q R G) :
    (a.replace r).replace q = a.replace (Replacement.bind r q) := by
  induction a generalizing Q R with
  | fixed a => rfl
  | pred i args => exact (r i).openReplace args q
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => simp only [replace, ih, jh]
  | bang a ih => simp only [replace, ih]
  | all s a ih | ex s a ih | nabla s allowed a ih => simp only [replace, ih, Replacement.bindMapTerms]
  | allPred K a ih | exPred K a ih => simp only [replace, ih, Replacement.bindLift]

theorem Formula.actionComposition {P G H J} (a : Formula S N P G) {Q R}
    (sigma : Substitution S G H) (r : Replacement S N P Q H)
    (tau : Substitution S H J) (q : Replacement S N Q R J) :
    (((a.substitute sigma).replace r).substitute tau).replace q =
      (a.substitute (composeSubstitution sigma tau)).replace (Replacement.compose r tau q) := by
  rw [Formula.replaceSubstitute, Formula.substituteComposition, Formula.replaceComposition, Replacement.composeBind]

theorem WorldMap.applyComposition {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : WorldMap h k) (n : WorldMap k l) (a : Formula S N P G) :
    n.apply (m.apply a) = (m.compose n).apply a := a.actionComposition m.terms m.predicates n.terms n.predicates

theorem Replacement.bindAssociative {P Q R T G} (r : Replacement S N P Q G) (q : Replacement S N Q R G)
    (u : Replacement S N R T G) :
    @Eq (Replacement S N P T G) (Replacement.bind (Replacement.bind r q) u) (Replacement.bind r (Replacement.bind q u)) := by
  funext K i
  change ((r i).replace (q.mapTerms (captureArguments K G))).replace (u.mapTerms (captureArguments K G)) = _
  rw [Formula.replaceComposition, <- Replacement.bindMapTerms]
  rfl

theorem Replacement.bindRightIdentity {P Q G} (r : Replacement S N P Q G) :
    @Eq (Replacement S N P Q G) (Replacement.bind r (Replacement.identity Q G)) r := by
  funext K i
  change (r i).replace (Replacement.mapTerms (Replacement.identity Q G) (captureArguments K G)) = _
  rw [Replacement.identityMapTerms, Formula.replaceIdentity]

theorem Replacement.bindLeftIdentity {P Q G} (r : Replacement S N P Q G) :
    @Eq (Replacement S N P Q G) (Replacement.bind (Replacement.identity P G) r) r := by
  funext K i
  exact (r i).openRaised

theorem Replacement.bindCons {P Q R K G} (a : Formula S N Q (K ++ G))
    (r : Replacement S N P Q G) (q : Replacement S N Q R G) :
    @Eq (Replacement S N (K :: P) R G) (Replacement.bind (Replacement.cons a r) q)
      (Replacement.cons (a.replace (q.mapTerms (captureArguments K G))) (Replacement.bind r q)) := by
  funext J i
  cases i <;> rfl

theorem Replacement.mapTermsSingle {P K G H} (a : Formula S N P (K ++ G)) (sigma : Substitution S G H) :
    @Eq (Replacement S N (K :: P) P H) (Replacement.mapTerms (Replacement.single a) sigma)
      (Replacement.single (a.substitute (underArguments K sigma))) := by
  funext J i
  cases i with
  | here => rfl
  | there i => exact congrArg (fun r : Replacement S N P P H => r i) (Replacement.identityMapTerms sigma)

theorem Replacement.composeSingle {P Q K G H} (a : Formula S N P (K ++ G)) (sigma : Substitution S G H)
    (r : Replacement S N P Q H) :
    @Eq (Replacement S N (K :: P) Q H) (Replacement.compose (Replacement.single a) sigma r)
      (Replacement.cons ((a.substitute (underArguments K sigma)).replace (r.mapTerms (captureArguments K H))) r) := by
  rw [Replacement.composeBind, Replacement.mapTermsSingle]
  change @Eq (Replacement S N (K :: P) Q H)
    (Replacement.bind (Replacement.cons (a.substitute (underArguments K sigma)) (Replacement.identity P H)) r) _
  rw [Replacement.bindCons, Replacement.bindLeftIdentity]

theorem Replacement.bindLiftSingle {P Q K G} (r : Replacement S N P Q G) (a : Formula S N Q (K ++ G)) :
    @Eq (Replacement S N (K :: P) Q G) (Replacement.bind (Replacement.lift K r) (Replacement.single a))
      (Replacement.cons a r) := by
  funext J i
  cases i with
  | here => exact a.openRaised
  | there i =>
    change ((r i).rename (fun i => .there i)).replace (Replacement.mapTerms (Replacement.single a) (captureArguments J G)) = _
    rw [Formula.renameReplace, Replacement.precomposeMapTerms]
    change (r i).replace (Replacement.mapTerms (Replacement.identity Q G) (captureArguments J G)) = _
    rw [Replacement.identityMapTerms, Formula.replaceIdentity]
    rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
