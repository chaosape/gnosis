import Lucifer.Inductive.Mutual.Proof
import Lucifer.Inductive.Positive.Semantics

namespace Lucifer.Mutual
open FirstOrder (Ty FOModel Environment)
open Positive (Declaration)

/-- Ill-sorted children cannot be supplied to node. Ordinary fields retain
    their first-order types. The tree is finite even on a cycle of sorts. -/
inductive Data {G} {d : Declaration G} (f : Family d) (M : FirstOrder.Structure) : Fin f.sorts -> Type where
  | node (k : Fin d.constructors.length) (fields : Environment M d.constructors[k].fields)
      (kids : (j : Fin d.constructors[k].children) -> Data f M (f.child k j)) : Data f M (f.result k)

def Data.erase {G} {d : Declaration G} {f : Family d} {M s} :
    Data f M s -> Positive.Data d.constructors M
  | .node k rho kids => .node k rho (fun j => (kids j).erase)

/-- Leastness is tested against families on well-sorted trees alone. A
    candidate requires no interpretation on ill-sorted constructor trees. -/
theorem least {G} {d : Declaration G} {f : Family d} (M : FOModel) (env : Environment M.base G)
    (J : (s : Fin f.sorts) -> Data f M.base s -> Fin d.predicates -> M.resources.StablePred)
    (closed : forall k rho kids p, M.resources.asAlgebra.le
      ((d.clause k p).eval M.resources.asAlgebra (Positive.localValue d M env k rho)
        (fun j => J (f.child k j) (kids j))) (J _ (.node k rho kids) p))
    {s} (t : Data f M.base s) (p : Fin d.predicates) :
    M.resources.asAlgebra.le (Positive.value d M env t.erase p) (J s t p) := by
  induction t generalizing p with
  | node k rho kids ih =>
    exact M.resources.asAlgebra.trans ((d.clause k p).monotone _ _ ih) (closed k rho kids p)

theorem soundness {G} {d : Declaration G} {f : Family d} {s m D C}
    (proof : Derivation f m s D C) (M : FOModel) (env : Environment M.base G) (t : Data f M.base s) :
    (Positive.model d M env t.erase).Valid D C := by
  induction proof with
  | cut _ _ _ hp hq =>
    let L := Positive.model d M env t.erase
    change L.le (L.context (_ ++ _)) _
    rw [L.append]
    exact L.trans (L.monoLeft hp _) hq
  | @inductionFamily I F D C facts steps use =>
    have invariant {u} (tree : Data f M.base u) : (Positive.model d M env tree.erase).Valid [] (I u) := by
      induction tree with
      | node k rho kids ih =>
        exact Positive.branchSound d M env k rho (fun j => (kids j).erase)
          (slots f k (F k) I) (I (f.result k)) (facts k) (steps k) (fun j => ih j)
    let L := Positive.model d M env t.erase
    have both := L.mono (invariant t) (L.refl (L.context D))
    change L.le (L.mul L.unit (L.context D)) _ at both
    rw [L.leftId] at both
    exact L.trans both (algebraSoundness use L)

end Lucifer.Mutual
