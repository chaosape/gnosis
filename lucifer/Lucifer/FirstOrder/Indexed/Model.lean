import Lucifer.FirstOrder.Term
import Lucifer.Semantics.Algebra

namespace Lucifer.FirstOrder.Indexed

/-- Substitution preserves the linear algebra, including the exponential. -/
structure Hom (L K : AlgebraModel) where
  map : L.Carrier -> K.Carrier
  mono : forall {a b}, L.le a b -> K.le (map a) (map b)
  unit : map L.unit = K.unit
  mul : forall a b, map (L.mul a b) = K.mul (map a) (map b)
  hom : forall a b, map (L.hom a b) = K.hom (map a) (map b)
  meet : forall a b, map (L.meet a b) = K.meet (map a) (map b)
  join : forall a b, map (L.join a b) = K.join (map a) (map b)
  greatest : map L.greatest = K.greatest
  least : map L.least = K.least
  box : forall a, map (L.box a) = K.box (map a)

/-- A linear hyperdoctrine on the typed term contexts. The two adjoints to
    weakening commute with lifted substitutions (Beck-Chevalley). Atoms
    have a natural interpretation on term tuples. No law mentions proofs. -/
structure Doctrine where
  fiber : List Ty -> AlgebraModel
  reindex : {G H : List Ty} -> Substitution G H -> Hom (fiber G) (fiber H)
  identity : forall G a, (reindex (identitySubstitution G)).map a = a
  compose : forall {G H K} (f : Substitution G H) (g : Substitution H K) a,
    (reindex g).map ((reindex f).map a) = (reindex (composeSubstitution f g)).map a
  atom : {G : List Ty} -> (p : PredicateSymbol) -> ((i : Fin p.arity) -> Term G (p.domain i)) -> (fiber G).Carrier
  atomMap : forall {G H} (f : Substitution G H) p args,
    (reindex f).map (atom p args) = atom p (fun i => substitute f (args i))
  all : {G : List Ty} -> (s : Ty) -> (fiber (s :: G)).Carrier -> (fiber G).Carrier
  ex : {G : List Ty} -> (s : Ty) -> (fiber (s :: G)).Carrier -> (fiber G).Carrier
  allAdj : forall {G} s x y, (fiber (s :: G)).le ((reindex (weakeningSubstitution s)).map x) y <->
    (fiber G).le x (all s y)
  exAdj : forall {G} s x y, (fiber G).le (ex s x) y <->
    (fiber (s :: G)).le x ((reindex (weakeningSubstitution s)).map y)
  allMap : forall {G H} (f : Substitution G H) s y,
    (reindex f).map (all s y) = all s ((reindex (liftSubstitution s f)).map y)
  exMap : forall {G H} (f : Substitution G H) s y,
    (reindex f).map (ex s y) = ex s ((reindex (liftSubstitution s f)).map y)

namespace Doctrine
variable (M : Doctrine)

def interp {G} : FirstOrder.Formula G -> (M.fiber G).Carrier
  | .atom p args => M.atom p args
  | .tensor a b => (M.fiber G).mul (interp a) (interp b)
  | .lolli a b => (M.fiber G).hom (interp a) (interp b)
  | .conj a b => (M.fiber G).meet (interp a) (interp b)
  | .plus a b => (M.fiber G).join (interp a) (interp b)
  | .one => (M.fiber G).unit
  | .top => (M.fiber G).greatest
  | .zero => (M.fiber G).least
  | .bang a => (M.fiber G).box (interp a)
  | .all s body => M.all s (interp body)
  | .ex s body => M.ex s (interp body)

def context {G} : FormulaContext G -> (M.fiber G).Carrier
  | [] => (M.fiber G).unit
  | a :: d => (M.fiber G).mul (M.interp a) (context d)

def Valid {G} (d : FormulaContext G) (a : FirstOrder.Formula G) :=
  (M.fiber G).le (M.context d) (M.interp a)

theorem interpSubst {G H} (f : Substitution G H) (A : FirstOrder.Formula G) :
    M.interp (substituteFormula f A) = (M.reindex f).map (M.interp A) := by
  induction A generalizing H with
  | atom p args => exact (M.atomMap f p args).symm
  | one => exact (M.reindex f).unit.symm
  | top => exact (M.reindex f).greatest.symm
  | zero => exact (M.reindex f).least.symm
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [substituteFormula, interp, ih, jh]
    first | exact ((M.reindex f).mul _ _).symm | exact ((M.reindex f).hom _ _).symm
          | exact ((M.reindex f).meet _ _).symm | exact ((M.reindex f).join _ _).symm
  | bang _ ih => simp only [substituteFormula, interp, ih, (M.reindex f).box]
  | all s _ ih => simp only [substituteFormula, interp, ih, M.allMap]
  | ex s _ ih => simp only [substituteFormula, interp, ih, M.exMap]

theorem append {G} (V D : FormulaContext G) :
    M.context (V ++ D) = (M.fiber G).mul (M.context V) (M.context D) := by
  induction V with
  | nil => exact ((M.fiber G).leftId _).symm
  | cons _ _ ih => simp only [List.cons_append, context, ih, (M.fiber G).assoc]

theorem perm {G} {V D : FormulaContext G} (p : V.Perm D) : M.context V = M.context D := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [context, ih]
  | swap _ _ _ => simp only [context, <- (M.fiber G).assoc]; rw [(M.fiber G).comm (M.interp _) (M.interp _)]
  | trans _ _ ih jh => exact ih.trans jh

theorem reusable {G} {V : FormulaContext G} (u : Reusable V) :
    (M.fiber G).le (M.context V) ((M.fiber G).box (M.context V)) := by
  let L := M.fiber G
  induction V with
  | nil => exact L.boxUnit
  | cons a d ih =>
    let .intro b eq := u a (.head _)
    subst a
    exact L.trans (L.mono (L.dig _) (ih (fun x h => u x (.tail _ h)))) (L.boxMul _ _)

theorem contextWeaken {G} (s : Ty) (D : FormulaContext G) :
    M.context (weakenContext s D) = (M.reindex (weakeningSubstitution s)).map (M.context D) := by
  induction D with
  | nil => exact (M.reindex _).unit.symm
  | cons a d ih =>
    change (M.fiber _).mul (M.interp (substituteFormula _ a)) (M.context (weakenContext s d)) = _
    rw [M.interpSubst, ih]
    exact ((M.reindex _).mul _ _).symm

/-- Substitution of a witness retracts the weakening map. -/
theorem sectionMap {G} (s : Ty) (t : Term G s) (x : (M.fiber G).Carrier) :
    (M.reindex (instantiateSubstitution s t)).map ((M.reindex (weakeningSubstitution s)).map x) = x := by
  rw [M.compose]
  have eq : composeSubstitution (weakeningSubstitution s) (instantiateSubstitution s t) = identitySubstitution G := by
    funext ty i h
    exact instantiateSubstitutionSucc s t i h
  rw [eq, M.identity]

end Doctrine

def Valid {G} (D : FormulaContext G) (A : FirstOrder.Formula G) := forall M : Doctrine, M.Valid D A

end Lucifer.FirstOrder.Indexed
