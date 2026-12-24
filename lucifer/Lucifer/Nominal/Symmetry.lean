import Lucifer.FirstOrder.Term

namespace Lucifer.Nominal
open FirstOrder

/-- An involution of a first-order resource model. Only primitives have
    preservation fields. In particular, bang and the quantifiers are derived. -/
structure Symmetry (M : FOModel) where
  value : (s : Ty) -> M.base.Carrier s -> M.base.Carrier s
  twice : forall s v, value s (value s v) = v
  resource : M.resources.pcm.Resource -> M.resources.pcm.Resource
  resourceTwice : forall r, resource (resource r) = r
  join : forall {x y r}, M.resources.pcm.Join x y r ->
    M.resources.pcm.Join (resource x) (resource y) (resource r)
  discard : forall {r}, M.resources.discard r -> M.resources.discard (resource r)
  function : forall f args, value _ (M.base.function f args) =
    M.base.function f (fun i => value _ (args i))
  predicate : forall p args r, M.predicate p args r ->
    M.predicate p (fun i => value _ (args i)) (resource r)

namespace Symmetry
variable {M : FOModel} (S : Symmetry M)

def env {G : List Ty} (e : Environment M.base G) : Environment M.base G :=
  fun i => S.value _ (e i)

theorem envTwice {G} (e : Environment M.base G) : S.env (S.env e) = e :=
  funext fun _ => S.twice _ _

theorem envExtend {G} (e : Environment M.base G) (s : Ty) (v : M.base.Carrier s) :
    S.env (extendEnvironment s v e) = extendEnvironment s (S.value s v) (S.env e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem evaluateMap {G s} (t : Term G s) (e : Environment M.base G) :
    evaluate t (S.env e) = S.value s (evaluate t e) := by
  induction t with
  | var i h => cases h; rfl
  | apply f args ih => simp only [evaluate, ih, S.function]

private theorem mapStar {P Q U V : M.resources.pcm.Pred}
    (p : forall r, P r -> U (S.resource r)) (q : forall r, Q r -> V (S.resource r))
    {r} (h : M.resources.pcm.star P Q r) : M.resources.pcm.star U V (S.resource r) :=
  M.resources.pcm.starCases h (fun x y j hx hy => M.resources.pcm.starIntro (S.join j) (p x hx) (q y hy))

private theorem mapBang {P Q : M.resources.pcm.Pred}
    (p : forall r, P r -> Q (S.resource r)) {r} (h : M.resources.bang P r) :
    M.resources.bang Q (S.resource r) := by
  let .intro T (.intro ht (.intro sub hr)) := h
  let U : M.resources.pcm.Pred := fun s => T (S.resource s)
  have persistent : M.resources.Persistent U := by
    constructor
    . exact fun j d t => ht.stable (S.join j) (S.discard d) t
    . intro s t
      simpa only [S.resourceTwice] using S.discard (ht.drop t)
    . intro s t
      have copy := ht.copy t
      apply M.resources.pcm.starCases copy
      intro x y j hx hy
      have mapped := S.join j
      rw [S.resourceTwice] at mapped
      exact M.resources.pcm.starIntro mapped (by simpa only [U, S.resourceTwice] using hx)
        (by simpa only [U, S.resourceTwice] using hy)
  refine .intro U (.intro persistent (.intro ?_ ?_))
  . intro s t
    simpa only [S.resourceTwice] using p _ (sub _ t)
  . simpa only [U, S.resourceTwice] using hr

theorem interpMap {G} (A : FirstOrder.Formula G) (e : Environment M.base G) (r) :
    interp M A e r <-> interp M A (S.env e) (S.resource r) := by
  induction A generalizing r with
  | atom p args =>
    simp only [interp, S.evaluateMap]
    constructor
    . exact S.predicate _ _ _
    . intro h
      simpa only [S.twice, S.resourceTwice] using S.predicate _ _ _ h
  | tensor A B ih jh =>
    simp only [interp]
    constructor
    . exact S.mapStar (fun x => (ih e x).mp) (fun y => (jh e y).mp)
    . intro h
      simpa only [S.envTwice, S.resourceTwice] using
        S.mapStar (fun x => (ih (S.env e) x).mp) (fun y => (jh (S.env e) y).mp) h
  | lolli A B ih jh =>
    have forward : forall e r, interp M (.lolli A B) e r ->
        interp M (.lolli A B) (S.env e) (S.resource r) := by
      intro v s h x z join hx
      have j := S.join join
      rw [S.resourceTwice] at j
      have ha := (ih (S.env v) x).mp hx
      rw [S.envTwice] at ha
      have hb := (jh v _).mp (h _ _ j ha)
      simpa only [S.resourceTwice] using hb
    exact .intro (forward e r) (fun h => by
      simpa only [S.envTwice, S.resourceTwice] using forward _ _ h)
  | conj A B ih jh => exact and_congr (ih e r) (jh e r)
  | plus A B ih jh => exact or_congr (ih e r) (jh e r)
  | one => simp only [interp]; exact .intro S.discard (fun h => by simpa only [S.resourceTwice] using S.discard h)
  | zero | top => exact Iff.rfl
  | bang A ih =>
    simp only [interp]
    exact .intro (S.mapBang (fun s => (ih e s).mp)) (fun h => by
      simpa only [S.envTwice, S.resourceTwice] using S.mapBang (fun s => (ih (S.env e) s).mp) h)
  | all s body ih =>
    constructor
    . intro h v
      simpa only [S.envExtend, S.twice] using (ih _ r).mp (h (S.value s v))
    . intro h v
      exact (ih _ r).mpr (by rw [S.envExtend]; exact h _)
  | ex s body ih =>
    constructor
    . rintro h
      let .intro v hv := h
      exact .intro (S.value s v) (by simpa only [S.envExtend] using (ih _ r).mp hv)
    . rintro h
      let .intro v hv := h
      exact .intro (S.value s v) ((ih _ r).mpr (by rw [S.envExtend, S.twice]; exact hv))

end Symmetry
end Lucifer.Nominal
