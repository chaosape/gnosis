import Lucifer.HigherOrder.Nominal.Inductive.Syntax
import Lucifer.HigherOrder.Nominal.Scoped.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive
variable {S : Signature} {N K G H : List (Ty S.arity)}

abbrev Predicate (M : Scoped.Model S N) (K : List (Ty S.arity)) :=
  Environment M.toModel K -> M.resources.pcm.Pred

def Included (M : Scoped.Model S N) (P Q : Predicate M K) : Prop :=
  forall env r, P env r -> Q env r

def Stable (M : Scoped.Model S N) (P : Predicate M K) : Prop := forall env, M.resources.Stable (P env)

namespace Body

def interp (M : Scoped.Model S N) (P : Predicate M K) :
    {G : List (Ty S.arity)} -> Body S N K G -> Predicate M G
  | _, .recur args, env => P (substituteEnvironment M.toModel args env)
  | _, .fixed A, env => Scoped.interp M A env
  | _, .tensor A B, env => M.resources.pcm.star (A.interp M P env) (B.interp M P env)
  | _, .conj A B, env => fun r => A.interp M P env r /\ B.interp M P env r
  | _, .plus A B, env => fun r => A.interp M P env r \/ B.interp M P env r
  | _, .lolli A B, env => M.resources.pcm.wand (Scoped.interp M A env) (B.interp M P env)
  | _, .bang A, env => M.resources.bang (A.interp M P env)
  | _, .all _ A, env => fun r => forall x, A.interp M P (x,env) r
  | _, .ex _ A, env => fun r => exists x, A.interp M P (x,env) r
  | _, .nabla s allowed A, env => fun r => Lucifer.Nominal.Cofinite (fun a => A.interp M P ((M.domain s allowed).atom a,env) r)

theorem interpFill (M : Scoped.Model S N) (A : Body S N K G) (P : Scoped.Formula S N K) (env : Environment M.toModel G) :
    Scoped.interp M (A.fill P) env = A.interp M (Scoped.interp M P) env := by
  induction A with
  | recur args => exact Scoped.interpSubstitution M args env P
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [fill, interp, Scoped.interp, ih, jh]
  | lolli A B ih | bang B ih => simp only [fill, interp, Scoped.interp, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [fill, interp, Scoped.interp, Scoped.extendEnvironment, ih]

theorem interpMonotone (M : Scoped.Model S N) (A : Body S N K G) {P Q : Predicate M K} (below : Included M P Q) :
    Included M (A.interp M P) (A.interp M Q) := by
  induction A with
  | recur args => exact fun env r h => below _ r h
  | fixed A => exact fun _ _ h => h
  | tensor A B ih jh =>
    intro env r h
    exact M.resources.pcm.starCases h (fun x y join px py => M.resources.pcm.starIntro join (ih env x px) (jh env y py))
  | conj A B ih jh => exact fun env r h => .intro (ih env r h.1) (jh env r h.2)
  | plus A B ih jh => exact fun env r h => h.elim (fun h => .inl (ih env r h)) (fun h => .inr (jh env r h))
  | lolli A B ih => exact fun env r h x result join ax => ih env result (h x result join ax)
  | bang A ih =>
    intro env r h
    let .intro T (.intro persistent (.intro sub hr)) := h
    exact .intro T (.intro persistent (.intro (fun x hx => ih env x (sub x hx)) hr))
  | all s A ih => exact fun env r h x => ih (x,env) r (h x)
  | ex s A ih => exact fun env r h => h.elim (fun x hx => .intro x (ih (x,env) r hx))
  | nabla s allowed A ih =>
    intro env r h
    let .intro E hE := h
    exact .intro E (fun a ha => ih _ r (hE a ha))

theorem interpStable (M : Scoped.Model S N) (A : Body S N K G) {P : Predicate M K} (stable : Stable M P) :
    Stable M (A.interp M P) := by
  induction A with
  | recur args => exact fun env => stable _
  | fixed A => exact Scoped.interpStable M A
  | tensor A B ih jh => exact fun env => M.resources.stableStar (ih env)
  | conj A B ih jh => exact fun env {_ _ _} join discard h => .intro (ih env join discard h.1) (jh env join discard h.2)
  | plus A B ih jh =>
    intro env x y r join discard h
    exact h.elim (fun h => .inl (ih env join discard h)) (fun h => .inr (jh env join discard h))
  | lolli A B ih => exact fun env => M.resources.stableWand (ih env)
  | bang A ih => exact fun env => (M.resources.bangPersistent _).stable
  | all s A ih => exact fun env {_ _ _} join discard h x => ih (x,env) join discard (h x)
  | ex s A ih => exact fun env {_ _ _} join discard h => h.elim (fun x hx => .intro x (ih (x,env) join discard hx))
  | nabla s allowed A ih =>
    intro env x y r join discard h
    let .intro E hE := h
    exact .intro E (fun a ha => ih _ join discard (hE a ha))

theorem interpSubstitution (M : Scoped.Model S N) (A : Body S N K G) (sigma : Substitution S G H)
    (P : Predicate M K) (env : Environment M.toModel H) :
    (A.substitute sigma).interp M P env = A.interp M P (substituteEnvironment M.toModel sigma env) := by
  induction A generalizing H with
  | recur args => exact congrArg P (substitutionCompose M.toModel args sigma env)
  | fixed A => exact Scoped.interpSubstitution M sigma env A
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [substitute, interp, ih, jh]
  | lolli A B ih => simp only [substitute, interp, ih, Scoped.interpSubstitution]
  | bang A ih => simp only [substitute, interp, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih =>
    simp only [substitute, interp, ih, Quantified.liftSubstitution, substitutionLift]

theorem interpBind (M : Scoped.Model S N) {J} (A : Body S N K G) (B : Body S N J K)
    (P : Predicate M J) (env : Environment M.toModel G) :
    (bind B A).interp M P env = A.interp M (B.interp M P) env := by
  induction A with
  | recur args => exact B.interpSubstitution M args P env
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [bind, interp, ih, jh]
  | lolli A B ih | bang B ih => simp only [bind, interp, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [bind, interp, ih]

end Body
end Lucifer.HigherOrder.Nominal.Inductive
