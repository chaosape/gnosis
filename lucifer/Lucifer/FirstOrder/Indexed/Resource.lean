import Lucifer.FirstOrder.Indexed.Model
import Lucifer.Semantics.ResourceAlgebra

namespace Lucifer.FirstOrder.Indexed

/-- A product of copies of one linear algebra, ordered pointwise. -/
def power (L : AlgebraModel) (X : Type) : AlgebraModel where
  Carrier := X -> L.Carrier
  le x y := forall i, L.le (x i) (y i)
  refl x i := L.refl (x i)
  trans h k i := L.trans (h i) (k i)
  antisymm h k := funext fun i => L.antisymm (h i) (k i)
  unit := fun _ => L.unit
  mul x y i := L.mul (x i) (y i)
  hom x y i := L.hom (x i) (y i)
  leftId x := funext fun i => L.leftId (x i)
  comm x y := funext fun i => L.comm (x i) (y i)
  assoc x y z := funext fun i => L.assoc (x i) (y i) (z i)
  residual x y z := .intro (fun h i => (L.residual (x i) (y i) (z i)).mp (h i))
    (fun h i => (L.residual (x i) (y i) (z i)).mpr (h i))
  meet x y i := L.meet (x i) (y i)
  join x y i := L.join (x i) (y i)
  greatest := fun _ => L.greatest
  least := fun _ => L.least
  glb x y z := .intro (fun h => .intro (fun i => ((L.glb _ _ _).mp (h i)).1)
      (fun i => ((L.glb _ _ _).mp (h i)).2))
    (fun h i => (L.glb (x i) (y i) (z i)).mpr (.intro (h.1 i) (h.2 i)))
  lub x y z := .intro (fun h => .intro (fun i => ((L.lub _ _ _).mp (h i)).1)
      (fun i => ((L.lub _ _ _).mp (h i)).2))
    (fun h i => (L.lub (x i) (y i) (z i)).mpr (.intro (h.1 i) (h.2 i)))
  leTop x i := L.leTop (x i)
  botLe x i := L.botLe (x i)
  box x i := L.box (x i)
  boxMono h i := L.boxMono (h i)
  boxUnit _ := L.boxUnit
  boxMul x y i := L.boxMul (x i) (y i)
  unbox x i := L.unbox (x i)
  dig x i := L.dig (x i)
  drop x i := L.drop (x i)
  copy x i := L.copy (x i)
  val n _ := L.val n

namespace Resource
variable (M : FOModel)

abbrev Fiber (G : List Ty) := power M.resources.asAlgebra (Environment M.base G)

private def pull {G H} (f : Substitution G H) : Hom (Fiber M G) (Fiber M H) where
  map x e := x (substituteEnvironment f e)
  mono h e := h (substituteEnvironment f e)
  unit := rfl
  mul _ _ := rfl
  hom _ _ := rfl
  meet _ _ := rfl
  join _ _ := rfl
  greatest := rfl
  least := rfl
  box _ := rfl

private def all {G} (s : Ty) (P : (Fiber M (s :: G)).Carrier) (e : Environment M.base G) :
    M.resources.StablePred :=
  .mk (fun r => forall v, (P (extendEnvironment s v e)).val r)
    (fun j d h v => (P (extendEnvironment s v e)).property j d (h v))

private def ex {G} (s : Ty) (P : (Fiber M (s :: G)).Carrier) (e : Environment M.base G) :
    M.resources.StablePred :=
  .mk (fun r => Exists fun v => (P (extendEnvironment s v e)).val r)
    (fun j d h => h.elim (fun v hv => .intro v ((P (extendEnvironment s v e)).property j d hv)))

private theorem extendTail {G} {s} (e : Environment M.base (s :: G)) :
    extendEnvironment s (e 0) (fun i => e i.succ) = e := by
  funext i
  cases i using Fin.cases <;> rfl

def doctrine : Doctrine where
  fiber := Fiber M
  reindex := pull M
  identity _ _ := rfl
  compose f g x := by
    funext e
    apply congrArg x
    funext i
    exact (evaluateSubstitution g e (f _ i rfl)).symm
  atom p args e := .mk (M.predicate p (fun i => evaluate (args i) e)) (M.predicateStable _ _)
  atomMap f p args := by
    funext e
    apply Subtype.ext
    apply congrArg (M.predicate p)
    funext i
    exact (evaluateSubstitution f e (args i)).symm
  all := all M
  ex := ex M
  allAdj := by
    intro G s x y
    constructor
    . exact fun h e r hx v => h (extendEnvironment s v e) r hx
    . intro h e r hx
      have hy := h (fun i => e i.succ) r hx (e 0)
      simpa only [extendTail] using hy
  exAdj := by
    intro G s x y
    constructor
    . intro h e r hx
      apply h (fun i => e i.succ) r
      exact .intro (e 0) (by simpa only [extendTail] using hx)
    . exact fun h e r hv => hv.elim (fun v hx => h (extendEnvironment s v e) r hx)
  allMap := by
    intro G H f s y
    funext e
    apply Subtype.ext
    funext r
    simp only [pull, all, liftEnvironment]
  exMap := by
    intro G H f s y
    funext e
    apply Subtype.ext
    funext r
    simp only [pull, ex, liftEnvironment]

theorem interpAgrees {G} (A : FirstOrder.Formula G) (e : Environment M.base G) :
    (((doctrine M).interp A) e).val = FirstOrder.interp M A e := by
  induction A with
  | atom | zero | one | top => rfl
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [FirstOrder.interp, <- ih e, <- jh e]; rfl
  | bang _ ih => rw [FirstOrder.interp, <- ih e]; rfl
  | all _ _ ih | ex _ _ ih => simp only [FirstOrder.interp, <- ih]; rfl

theorem contextAgrees {G} (D : FormulaContext G) (e : Environment M.base G) :
    (((doctrine M).context D) e).val = interpContext M D e := by
  induction D with
  | nil => rfl
  | cons A D ih => rw [interpContext, <- interpAgrees, <- ih]; rfl

theorem validAgrees {G} (D : FormulaContext G) (A : FirstOrder.Formula G) :
    (doctrine M).Valid D A <-> forall e r, interpContext M D e r -> FirstOrder.interp M A e r := by
  simp only [<- contextAgrees, <- interpAgrees]
  rfl

end Resource
end Lucifer.FirstOrder.Indexed
