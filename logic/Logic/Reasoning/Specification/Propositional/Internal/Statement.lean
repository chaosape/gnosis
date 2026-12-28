import Logic.Reasoning.Specification.Propositional.Internal.ListInduction

/-! Schematic notation for R statements over data. Bound variables
are checked by Fin. Specialization below is ordinary R elimination. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Higher Higher.Subst

inductive Statement : Nat -> Type where
  | atom {n : Nat} (d : Program) (x : Pattern n) : Statement n
  | imp {n : Nat} (a b : Statement n) : Statement n
  | all {n : Nat} (a : Statement (n+1)) : Statement n
  | ex {n : Nat} (a : Statement (n+1)) : Statement n

namespace Statement

variable {n : Nat} {V W : List Ty} {H : Higher.Context V}
    {e : Fin n -> Code V}

def run : {n : Nat} -> {V : List Ty} -> Statement n -> (Fin n -> Code V) -> Higher.Formula V
  | _, _, .atom d x, f => query d (x.eval f)
  | _, _, .imp p q, f => .imp (run p f) (run q f)
  | _, _, .all p, f => .all dataTy (run p (raiseArgs f))
  | _, _, .ex p, f => .ex dataTy (run p (raiseArgs f))

theorem changeArgs (f : Subst V W) (e : Fin n -> Code V) :
    (fun i => image (lift dataTy f) (raiseArgs e i)) =
      raiseArgs (fun i => image f (e i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  next => rfl
  intro j
  change image (lift dataTy f) (image (wk dataTy) (e j)) = image (wk dataTy) (image f (e j))
  rw [image_wk, image_wk, image_lift]

theorem sub_run (p : Statement n) (e : Fin n -> Code V) (f : Subst V W) :
    (run p e).sub f = run p (fun i => image f (e i)) := by
  induction p generalizing V W with
  | atom d x =>
    change query d (image f (x.eval e)) = _
    rw [map_pattern]; rfl
  | imp p q ih jh => rw [run, Higher.Formula.sub, ih, jh]; rfl
  | all p ih | ex p ih => rw [run, Higher.Formula.sub, ih, changeArgs]; rfl

theorem opened (p : Statement (n+1)) (e : Fin n -> Code V) (x : Code V) :
    Higher.Formula.openAt x (p.run (raiseArgs e)) = p.run (extend x e) := by
  rw [Higher.Formula.openAt, sub_run]
  have eq : inst x = push x (Assignment.identity V) := by funext s i; cases i <;> rfl
  rw [eq, map_raise]
  simp only [image_id]

theorem useAll {p : Statement (n+1)} (x : Code V)
    (h : Higher.Derives .free H (run (.all p) e)) :
    Higher.Derives .free H (run p (extend x e)) := by
  rw [<- opened]
  exact .allE _ _ _ h

theorem openEx {p : Statement (n+1)} {C : Higher.Formula V}
    (h : Higher.Derives .free H (run (.ex p) e))
    (body : Higher.Derives .free (run p (raiseArgs e) :: raise dataTy H) (C.up dataTy)) :
    Higher.Derives .free H C :=
  .exE _ _ _ h body

theorem giveEx {p : Statement (n+1)} (x : Code V)
    (h : Higher.Derives .free H (run p (extend x e))) :
    Higher.Derives .free H (run (.ex p) e) := by
  rw [<- opened] at h
  exact .exI _ _ _ h

end Statement

end Logic.Reasoning.Specification.Propositional.Internal
