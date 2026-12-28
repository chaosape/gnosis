import Logic.HigherOrder.Nominal.PredicateWorld.Binding.WorldLaws
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SweepShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IndexCast

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

variable {P G Q H R J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    {g : Context S N P G} {a : Formula S N P G}

def Skeleton.run : Nat -> Skeleton -> Skeleton
  | 0, p => p
  | n + 1, p => if p.active = false then p else run n p.sweep

theorem Tree.shape_reduce (p : Tree .full h g a) (n : Nat) (ok : p.check = true) :
    (p.reduce n).val.shape = p.shape.run n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Tree.reduce, Skeleton.run, p.shape_active]
    cases active : p.hasCut with
    | false => rfl
    | true =>
      change (p.sweep.val.reduce n).val.shape = p.shape.sweep.run n
      rw [ih _ (p.sweepAccepted ok), p.shape_sweep ok]

/-- The comparison of runs is heterogeneous. No casts, substitution
    equations or equality of contexts are needed to compare termination. -/
theorem Tree.sameShape_terminates_iff {d b} (p : Tree .full h g a) (q : Tree .full k d b)
    (hp : p.check = true) (hq : q.check = true) (same : p.shape = q.shape) :
    Terminates p <-> Terminates q := by
  unfold Terminates
  apply exists_congr
  intro n
  rw [<- Tree.shape_active, <- Tree.shape_active (q.reduce n).val, p.shape_reduce n hp,
    q.shape_reduce n hq, same]

/-- Equivalence on accepted inputs of a single, exact indexed sequent. -/
def Tree.Agrees (p q : Tree .full h g a) : Prop :=
  p.check = true /\ q.check = true /\ p.shape = q.shape

namespace Tree.Agrees
variable {p q r : Tree .full h g a}

theorem refl (ok : p.check = true) : p.Agrees p := .intro ok (.intro ok rfl)
theorem symm (eq : p.Agrees q) : q.Agrees p := .intro eq.2.1 (.intro eq.1 eq.2.2.symm)
theorem trans (one : p.Agrees q) (two : q.Agrees r) : p.Agrees r :=
  .intro one.1 (.intro two.2.1 (one.2.2.trans two.2.2))

theorem terminates_iff (eq : p.Agrees q) : Terminates p <-> Terminates q :=
  p.sameShape_terminates_iff q eq.1 eq.2.1 eq.2.2

theorem sweep (eq : p.Agrees q) : p.sweep.val.Agrees q.sweep.val := by
  refine .intro (p.sweepAccepted eq.1) (.intro (q.sweepAccepted eq.2.1) ?_)
  rw [p.shape_sweep eq.1, q.shape_sweep eq.2.1, eq.2.2]

theorem reduce (eq : p.Agrees q) (n : Nat) : (p.reduce n).val.Agrees (q.reduce n).val := by
  refine .intro (p.reduceAccepted n eq.1) (.intro (q.reduceAccepted n eq.2.1) ?_)
  rw [p.shape_reduce n eq.1, q.shape_reduce n eq.2.1, eq.2.2]

theorem transport (eq : p.Agrees q) (m : WorldMap h k) :
    (p.transport m).tree.Agrees (q.transport m).tree := by
  refine .intro (p.transportAccepted m eq.1) (.intro (q.transportAccepted m eq.2.1) ?_)
  rw [p.shape_transport m eq.1, q.shape_transport m eq.2.1, eq.2.2]

theorem cut {d c} {u v : Tree .full h (a :: d) c} (left : p.Agrees q) (right : u.Agrees v) :
    (Tree.cut p u).Agrees (Tree.cut q v) := by
  simp only [Tree.Agrees, Tree.check, fullMode, Bool.true_and, left.1, right.1,
    left.2.1, right.2.1, Tree.shape, left.2.2, right.2.2, and_self]

end Tree.Agrees

theorem Tree.shape_retype {d c} (hg : g = d) (ha : a = c) (p : Tree .full h g a) :
    (p.retype hg ha).shape = p.shape := by cases hg; cases ha; rfl

theorem identityFormula (h : History S N P G) (a : Formula S N P G) :
    (WorldMap.identity h).apply a = a := by
  change (a.substitute (Logic.HigherOrder.Quantified.identitySubstitution G)).replace
    (Replacement.identity P G) = a
  rw [Formula.substituteIdentity, Formula.replaceIdentity]

theorem identityContext (h : History S N P G) (g : Context S N P G) :
    mapContext (.identity h) g = g := List.map_id'' (identityFormula h) g

theorem composeContext (m : WorldMap h k) (n : WorldMap k l) (g : Context S N P G) :
    mapContext n (mapContext m g) = mapContext (m.compose n) g := by
  unfold mapContext
  rw [List.map_map]
  exact congrArg (fun f => List.map f g) (funext (WorldMap.applyComposition m n))

theorem Tree.transport_identity (p : Tree .full h g a) (ok : p.check = true) :
    ((p.transport (.identity h)).tree.retype (identityContext h g) (identityFormula h a)).Agrees p := by
  simp only [Agrees, retype_check, shape_retype, p.shape_transport _ ok,
    p.transportAccepted _ ok, ok, and_self]

theorem Tree.transport_compose (p : Tree .full h g a) (m : WorldMap h k) (n : WorldMap k l)
    (ok : p.check = true) :
    (((p.transport m).tree.transport n).tree.retype (composeContext m n g)
      (m.applyComposition n a)).Agrees (p.transport (m.compose n)).tree := by
  simp only [Agrees, retype_check, shape_retype, Tree.transportAccepted _ n (p.transportAccepted m ok),
    Tree.shape_transport _ n (p.transportAccepted m ok), p.shape_transport _ ok,
    p.transportAccepted _ ok, and_self]

theorem sameContext {m n : WorldMap h k} (same : m.SameSubstitution n) (g : Context S N P G) :
    mapContext m g = mapContext n g := congrArg (fun f => List.map f g) (funext same.apply)

theorem Tree.transport_sameSubstitution (p : Tree .full h g a) {m n : WorldMap h k}
    (same : m.SameSubstitution n) (ok : p.check = true) :
    ((p.transport m).tree.retype (sameContext same g)
      (same.apply a)).Agrees (p.transport n).tree := by
  simp only [Agrees, retype_check, shape_retype, p.shape_transport _ ok,
    p.transportAccepted _ ok, and_self]

theorem Tree.transport_sweep (p : Tree .full h g a) (m : WorldMap h k) (ok : p.check = true) :
    (p.sweep.val.transport m).tree.Agrees (p.transport m).tree.sweep.val := by
  refine .intro (p.sweep.val.transportAccepted m (p.sweepAccepted ok))
    (.intro (Tree.sweepAccepted _ (p.transportAccepted m ok)) ?_)
  rw [Tree.shape_transport _ m (p.sweepAccepted ok), p.shape_sweep ok,
    Tree.shape_sweep _ (p.transportAccepted m ok), p.shape_transport m ok]

theorem Tree.transport_reduce (p : Tree .full h g a) (m : WorldMap h k) (n : Nat)
    (ok : p.check = true) :
    ((p.reduce n).val.transport m).tree.Agrees ((p.transport m).tree.reduce n).val := by
  refine .intro (Tree.transportAccepted _ m (p.reduceAccepted n ok))
    (.intro (Tree.reduceAccepted _ n (p.transportAccepted m ok)) ?_)
  rw [Tree.shape_transport _ m (p.reduceAccepted n ok), p.shape_reduce n ok,
    Tree.shape_reduce _ n (p.transportAccepted m ok), p.shape_transport m ok]

theorem Tree.transport_residual (p : Tree .full h g a) (m : WorldMap h k) (n : Nat)
    (ok : p.check = true) :
    ((p.transport m).tree.reduce n).val.hasCut = (p.reduce n).val.hasCut := by
  rw [<- Tree.shape_active, <- Tree.shape_active (p.reduce n).val,
    Tree.shape_reduce _ n (p.transportAccepted m ok), p.shape_transport m ok, p.shape_reduce n ok]

theorem Tree.transport_terminates_iff (p : Tree .full h g a) (m : WorldMap h k)
    (ok : p.check = true) : Terminates (p.transport m).tree <-> Terminates p :=
  Tree.sameShape_terminates_iff _ _ (p.transportAccepted m ok) ok (p.shape_transport m ok)

theorem Tree.transport_accessible_iff (p : Tree .full h g a) (m : WorldMap h k)
    (ok : p.check = true) : Acc Next (p.transport m).tree <-> Acc Next p := by
  rw [<- terminates_iff_accessible, <- terminates_iff_accessible, p.transport_terminates_iff m ok]

theorem Tree.transport_success_iff (p : Tree .full h g a) (m : WorldMap h k) (n : Nat)
    (ok : p.check = true) :
    (Exists fun q => (p.transport m).tree.eliminateCutsWithin n = some q) <->
    (Exists fun r => p.eliminateCutsWithin n = some r) := by
  rw [eliminateCutsWithinSome_iff, eliminateCutsWithinSome_iff, p.transport_residual m n ok]
  exact and_congr (iff_of_true (p.transportAccepted m ok) ok) Iff.rfl

/-- The actual guarded successor in the new world agrees with the
    transported successor. It may contain different equality evidence. -/
theorem Next.transport {p q : Tree .full h g a} (step : Next q p) (m : WorldMap h k)
    (ok : p.check = true) : Exists fun r =>
    Next r (p.transport m).tree /\ (q.transport m).tree.Agrees r := by
  refine .intro (p.transport m).tree.sweep.val (.intro
    (.intro ((p.transportHasCut m).trans step.1) rfl) ?_)
  rw [step.2]
  exact p.transport_sweep m ok

theorem Next.reflectTransport {p : Tree .full h g a} (m : WorldMap h k)
    (ok : p.check = true) {r} (step : Next r (p.transport m).tree) :
    Exists fun q => Next q p /\ (q.transport m).tree.Agrees r := by
  refine .intro p.sweep.val (.intro (.intro ((p.transportHasCut m).symm.trans step.1) rfl) ?_)
  rw [step.2]
  exact p.transport_sweep m ok

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
