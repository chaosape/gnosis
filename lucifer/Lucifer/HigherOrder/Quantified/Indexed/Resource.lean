import Lucifer.HigherOrder.Quantified.Indexed.Model
import Lucifer.HigherOrder.Quantified.Semantics

namespace Lucifer.HigherOrder.Quantified.Indexed

variable {S : Signature} {p : Ty S.arity}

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
variable (M : ResourceInterpretation S p)

abbrev Fiber (G : List (Ty S.arity)) := power M.resources.asAlgebra (Environment M.terms G)

private def pull {G H} (f : Substitution S G H) : Hom (Fiber M G) (Fiber M H) where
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

private def all {G} (s : Ty S.arity) (P : (Fiber M (s :: G)).Carrier) (e : Environment M.terms G) :
    M.resources.StablePred :=
  .mk (fun r => forall v, (P (e.extend v)).val r)
    (fun j d h v => (P (e.extend v)).property j d (h v))

private def ex {G} (s : Ty S.arity) (P : (Fiber M (s :: G)).Carrier) (e : Environment M.terms G) :
    M.resources.StablePred :=
  .mk (fun r => Exists fun v => (P (e.extend v)).val r)
    (fun j d h => h.elim (fun v hv => .intro v ((P (e.extend v)).property j d hv)))

private theorem extendTail {G} {s} (e : Environment M.terms (s :: G)) :
    (Environment.extend (fun v => e (.there v)) (e .here) : Environment M.terms (s :: G)) =
      (e : Environment M.terms (s :: G)) := by
  funext A v
  cases v <;> rfl

def doctrine : Doctrine S p where
  fiber := Fiber M
  reindex := pull M
  identity _ _ := rfl
  compose f g x := by
    funext e
    apply congrArg x
    funext A v
    exact (evalSubst M.terms (f v) g e).symm
  conversion f g h x := by
    funext e
    apply congrArg x
    funext A v
    exact (h v).sound M.terms e
  atom a e := M.atomVal e a
  atomMap f a := by
    funext e
    exact (Linear.atomValSubstitution M f a e).symm
  all := all M
  ex := ex M
  allAdj := by
    intro G s x y
    constructor
    . exact fun h e r hx v => h (e.extend v) r hx
    . intro h e r hx
      have hy := h (fun v => e (.there v)) r hx (e .here)
      simpa only [extendTail] using hy
  exAdj := by
    intro G s x y
    constructor
    . intro h e r hx
      apply h (fun v => e (.there v)) r
      exact .intro (e .here) (by simpa only [extendTail] using hx)
    . exact fun h e r hv => hv.elim (fun v hx => h (e.extend v) r hx)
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

theorem interpAgrees {G} (A : Quantified.Formula S p G) (e : Environment M.terms G) :
    (((doctrine M).interp A) e).val = Quantified.interp M A e := by
  induction A with
  | atom | zero | one | top => rfl
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [Quantified.interp, <- ih e, <- jh e]; rfl
  | bang _ ih => rw [Quantified.interp, <- ih e]; rfl
  | all _ _ ih | ex _ _ ih => simp only [Quantified.interp, <- ih]; rfl

theorem contextAgrees {G} (D : Context S p G) (e : Environment M.terms G) :
    (((doctrine M).context D) e).val = interpContext M D e := by
  induction D with
  | nil => rfl
  | cons A D ih => rw [interpContext, <- interpAgrees, <- ih]; rfl

theorem validAgrees {G} (D : Context S p G) (A : Quantified.Formula S p G) :
    (doctrine M).Valid D A <-> forall e r, interpContext M D e r -> Quantified.interp M A e r := by
  simp only [<- contextAgrees, <- interpAgrees]
  rfl

end Resource
end Lucifer.HigherOrder.Quantified.Indexed
