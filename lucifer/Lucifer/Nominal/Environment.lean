import Lucifer.Nominal.FreshScope

namespace Lucifer.Nominal
open FirstOrder

/-- Each value exposes a finite list of names. Functions can also mention
    fixed signature parameters, e.g. a nullary symbol denoting an atom. -/
structure NameDomain (k : Ty) (M : FirstOrder.Structure) where
  parameters : List Name
  names : (s : Ty) -> M.Carrier s -> List Name
  atom : Name -> M.Carrier k
  atomNames : forall a, names k (atom a) = [a]
  functionAvoids : forall (f : FunctionSymbol) args a, Outside a parameters ->
    (forall i, Outside a (names _ (args i))) -> Outside a (names _ (M.function f args))

namespace NameDomain

variable {k : Ty} {M : FirstOrder.Structure} (N : NameDomain k M)

def Avoids {G : List Ty} (env : Environment M G) (a : Name) : Prop :=
  forall i, Outside a (N.names _ (env i))

def tailEnv {s : Ty} {G : List Ty} (env : Environment M (s :: G)) : Environment M G :=
  fun i => env i.succ

def Legal {G : List Ty} : History k G -> Environment M G -> Prop
  | .empty, _ => True
  | .ordinary _ g, env => Legal g (tailEnv env)
  | .fresh g, env => Legal g (tailEnv env) /\ Exists fun a =>
      env 0 = N.atom a /\ Outside a N.parameters /\ N.Avoids (tailEnv env) a

theorem avoidsEvaluate {G s} (env : Environment M G) (t : Term G s) {a : Name}
    (hp : Outside a N.parameters) (he : N.Avoids env a) :
    Outside a (N.names s (evaluate t env)) := by
  induction t with
  | var i h => cases h; exact he i
  | apply f args ih => exact N.functionAvoids f _ a hp ih

theorem avoidsSubstitution {G D} (sigma : Substitution G D) (env : Environment M D)
    {a : Name} (hp : Outside a N.parameters) (he : N.Avoids env a) :
    N.Avoids (substituteEnvironment sigma env) a :=
  fun i => N.avoidsEvaluate env (sigma _ i rfl) hp he

theorem legalSubstitution {G D} {g : History k G} {d : History k D} (m : History.Map g d)
    (env : Environment M D) (he : N.Legal d env) :
    N.Legal g (substituteEnvironment m.terms env) := by
  induction m with
  | id => exact he
  | assignVar t m ih => exact ih env he
  | dropOrdinary => exact he
  | dropFresh => exact he.1
  | liftOrdinary s m ih =>
    have eq : tailEnv (substituteEnvironment (History.Map.liftOrdinary s m).terms env) =
        substituteEnvironment m.terms (tailEnv env) := by
      funext i
      exact evaluateWeaken M s env (m.terms _ i rfl)
    exact eq.symm.subst (ih (tailEnv env) he)
  | liftFresh m ih =>
    let .intro prev (.intro a (.intro v (.intro hp ha))) := he
    have tailEq : tailEnv (substituteEnvironment (History.Map.liftFresh m).terms env) =
        substituteEnvironment m.terms (tailEnv env) := by
      funext i
      exact evaluateWeaken M k env (m.terms _ i rfl)
    simp only [Legal]
    constructor
    . rw [tailEq]
      exact ih _ prev
    . refine .intro a (.intro v (.intro hp ?_))
      rw [tailEq]
      exact N.avoidsSubstitution m.terms _ hp ha
  | comp m n ihm ihn =>
    have eq : substituteEnvironment (History.Map.comp m n).terms env =
        substituteEnvironment m.terms (substituteEnvironment n.terms env) := by
      funext i
      exact evaluateSubstitution n.terms env (m.terms _ i rfl)
    rw [eq]
    exact ihm _ (ihn env he)

/-- Fill the inserted slot and retain every old assignment, including the
    values of fresh declarations later in the history. -/
def fill {G D} {g : History k G} {d : History k D} (o : History.Insert g d)
    (a : Name) (env : Environment M G) : Environment M D :=
  match o with
  | .here _ => extendEnvironment k (N.atom a) env
  | .under inner => extendEnvironment k (env 0) (fill inner a (tailEnv env))

theorem fillSection {G D} {g : History k G} {d : History k D} (o : History.Insert g d)
    (a : Name) (env : Environment M G) :
    substituteEnvironment o.embedding.terms (N.fill o a env) = env := by
  induction o with
  | here _ => rfl
  | under inner ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact (evaluateWeaken M k _ (inner.embedding.terms _ i rfl)).trans
        (congrFun (ih (tailEnv env)) i)

theorem fillAvoids {G D} {g : History k G} {d : History k D} (o : History.Insert g d)
    (a : Name) (env : Environment M G) {b : Name} (diff : Not (b = a)) (h : N.Avoids env b) :
    N.Avoids (N.fill o a env) b := by
  induction o with
  | here g =>
    intro i
    cases i using Fin.cases with
    | zero =>
      change Outside b (N.names k (N.atom a))
      rw [N.atomNames]
      intro hit
      exact diff (List.mem_singleton.mp hit)
    | succ i => exact h i
  | under _ ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact h 0
    | succ i => exact ih _ (fun j => h j.succ) i

theorem fillLegal {G D} {g : History k G} {d : History k D} (o : History.Insert g d)
    (a : Name) (env : Environment M G) (hp : Outside a N.parameters)
    (ha : N.Avoids env a) (legal : N.Legal g env) : N.Legal d (N.fill o a env) := by
  induction o with
  | here _ => exact .intro legal (.intro a (.intro rfl (.intro hp ha)))
  | under inner ih =>
    let .intro prev (.intro b (.intro eq (.intro bp be))) := legal
    have different : Not (b = a) := by
      intro same
      have avoid : Outside a (N.names k (env 0)) := ha 0
      rw [eq, N.atomNames, same] at avoid
      exact avoid (.head _)
    exact .intro (ih _ (fun i => ha i.succ) prev)
      (.intro b (.intro eq (.intro bp (N.fillAvoids inner a _ different be))))

end NameDomain
end Lucifer.Nominal
