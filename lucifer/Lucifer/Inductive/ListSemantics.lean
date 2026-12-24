import Lucifer.Inductive.ListProof
import Lucifer.Inductive.ListResource

namespace Lucifer.FirstOrder.Lists

def Expr.value {G : List Ty} {s : Ty} (M : Structure) (env : Environment M G)
    (xs : List (M.Carrier s)) : Expr G s -> List (M.Carrier s)
  | .param => xs
  | .nil => []
  | .cons t ts => evaluate t env :: ts.value M env xs

def Assertion.holds {G : List Ty} {s : Ty} (M : FOModel) (env : Environment M.base G)
    (xs : List (M.base.Carrier s)) : Assertion G s -> M.resources.pcm.Pred
  | .base A => interp M A env
  | .listOf P ts => listResource M.resources (fun x => interp M P (extendEnvironment s x env))
      (ts.value M.base env xs)
  | .tensor A B => M.resources.pcm.star (A.holds M env xs) (B.holds M env xs)
  | .lolli A B => M.resources.pcm.wand (A.holds M env xs) (B.holds M env xs)

def contextHolds {G : List Ty} {s : Ty} (M : FOModel) (env : Environment M.base G)
    (xs : List (M.base.Carrier s)) : List (Assertion G s) -> M.resources.pcm.Pred
  | [] => M.resources.discard
  | A :: D => M.resources.pcm.star (A.holds M env xs) (contextHolds M env xs D)

private theorem evalExpand {G H : List Ty} {s : Ty} (M : FOModel) (env : Environment M.base H)
    (sigma : Substitution G H) (xs : List (Term H s)) (ts : Expr G s) :
    (ts.expand sigma xs).map (fun x => evaluate x env) =
      ts.value M.base (substituteEnvironment sigma env) (xs.map (fun x => evaluate x env)) := by
  induction ts with
  | nil | param => rfl
  | cons x ts ih => simp only [Expr.expand, Expr.value, List.map_cons, evaluateSubstitution, ih]

private theorem interpList {H : List Ty} {s : Ty} (M : FOModel) (env : Environment M.base H)
    (P : Formula (s :: H)) (xs : List (Term H s)) :
    interp M (unfoldList s P xs) env =
      listResource M.resources (fun x => interp M P (extendEnvironment s x env))
        (xs.map (fun x => evaluate x env)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [unfoldList, interp, List.map_cons, listResource, interpInstantiate, ih]

private theorem interpExpand {G H : List Ty} {s : Ty} (M : FOModel) (env : Environment M.base H)
    (sigma : Substitution G H) (xs : List (Term H s)) (A : Assertion G s) :
    interp M (A.expand sigma xs) env =
      A.holds M (substituteEnvironment sigma env) (xs.map (fun x => evaluate x env)) := by
  induction A with
  | base => exact interpSubstitution M sigma env _
  | listOf P ts =>
    simp only [Assertion.expand, Assertion.holds, interpList, interpSubstitution,
      liftEnvironment, evalExpand]
  | tensor A B ih jh | lolli A B ih jh => simp only [Assertion.expand, Assertion.holds, interp, ih, jh]

private theorem interpContextExpand {G H : List Ty} {s : Ty} (M : FOModel)
    (env : Environment M.base H) (sigma : Substitution G H) (xs : List (Term H s))
    (D : List (Assertion G s)) :
    interpContext M (D.map (Assertion.expand sigma xs)) env =
      contextHolds M (substituteEnvironment sigma env) (xs.map (fun x => evaluate x env)) D := by
  induction D with
  | nil => rfl
  | cons A D ih => simp only [List.map_cons, interpContext, contextHolds, interpExpand, ih]

-- Give each semantic element a fresh variable in a larger ordinary context.
-- This covers lists even when their elements have no closed term names.
private theorem represent {G : List Ty} {s : Ty} (M : FOModel) (env : Environment M.base G)
    (vs : List (M.base.Carrier s)) :
    exists (H : List Ty) (sigma : Substitution G H) (xs : List (Term H s))
      (rho : Environment M.base H), substituteEnvironment sigma rho = env /\
        xs.map (fun x => evaluate x rho) = vs := by
  induction vs with
  | nil => exact .intro G (.intro (identitySubstitution G) (.intro [] (.intro env (.intro rfl rfl))))
  | cons v vs ih =>
    let .intro H (.intro sigma (.intro xs (.intro rho (.intro henv hxs)))) := ih
    let tau : Substitution G (s :: H) := fun u i h => weaken s (sigma u i h)
    let rho' := extendEnvironment s v rho
    refine .intro (s :: H) (.intro tau (.intro (freshTerm s :: xs.map (weaken s)) (.intro rho' ?_)))
    constructor
    . rw [<- henv]
      funext i
      exact evaluateWeaken M.base s rho' _
    . simp only [List.map_cons, List.map_map]
      apply congrArg (List.cons v)
      rw [<- hxs]
      apply List.map_congr_left
      intro t _
      exact evaluateWeaken M.base s rho' t

theorem soundness {G : List Ty} {s : Ty} {m : Mode} {D : List (Assertion G s)} {C}
    (p : Proof m D C) (M : FOModel) (env : Environment M.base G)
    (vs : List (M.base.Carrier s)) (r : M.resources.pcm.Resource) :
    contextHolds M env vs D r -> C.holds M env vs r := by
  let .intro H (.intro sigma (.intro xs (.intro rho (.intro henv hxs)))) := represent M env vs
  have h := FirstOrder.soundness (specializeFree p sigma xs) M rho r
  rwa [interpContextExpand, interpExpand, henv, hxs] at h

end Lucifer.FirstOrder.Lists
