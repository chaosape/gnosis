import Lucifer.Nominal.Prefix
import Lucifer.Nominal.Environment

namespace Lucifer.Nominal
open FirstOrder

theorem NameDomain.finiteAvoids {k M G} (N : NameDomain k M) (env : Environment M G) :
    Cofinite (N.Avoids env) := by
  induction G with
  | nil => exact .intro [] (fun _ _ i => Fin.elim0 i)
  | cons s G ih =>
    let .intro E he := ih (NameDomain.tailEnv env)
    refine .intro (N.names s (env 0) ++ E) (fun a h i => ?_)
    have both := outsideAppend.mp h
    cases i using Fin.cases with
    | zero => exact both.1
    | succ j => exact he a both.2 j

theorem NameDomain.cofiniteLegal {k M G} (N : NameDomain k M) {g : History k G}
    {env : Environment M G} (h : N.Legal g env) :
    Cofinite (fun a => N.Legal (.fresh g) (extendEnvironment k (N.atom a) env)) := by
  let .intro E he := N.finiteAvoids env
  refine .intro (N.parameters ++ E) (fun a ha => ?_)
  have both := outsideAppend.mp ha
  exact .intro h (.intro a (.intro rfl (.intro both.1 (he a both.2))))

theorem Apart.sound {k M G s} {g : History k G} {n : Term G k} {t : Term G s}
    (h : Apart g n t) (N : NameDomain k M) (env : Environment M G) (e : N.Legal g env) :
    Exists fun a => evaluate n env = N.atom a /\ Outside a (N.names s (evaluate t env)) := by
  induction h with
  | newest g t =>
    let .intro _ (.intro a (.intro eq (.intro hp he))) := e
    refine .intro a (.intro eq ?_)
    rw [evaluateWeaken]
    exact N.avoidsEvaluate _ t hp he
  | transport m _ ih =>
    rw [evaluateSubstitution, evaluateSubstitution]
    exact ih _ (N.legalSubstitution m env e)
  | restrict o _ ih =>
    let .intro E he := N.finiteAvoids env
    let .intro a ha := existsFresh (N.parameters ++ E)
    have both := outsideAppend.mp ha
    have opened := ih _ (N.fillLegal o a env both.1 (he a both.2) e)
    simpa only [evaluateSubstitution, N.fillSection] using opened

namespace Prefix

def holds {k G} (M : FOModel) (N : NameDomain k M.base) :
    Goal k G -> Environment M.base G -> M.resources.pcm.Pred
  | .fo A, env => interp M A env
  | .equal t u, env => fun r => M.resources.discard r /\ evaluate t env = evaluate u env
  | .fresh n t, env => fun r => M.resources.discard r /\ Exists fun a =>
      evaluate n env = N.atom a /\ Outside a (N.names _ (evaluate t env))
  | .nabla body, env => fun r => Cofinite (fun a => holds M N body (extendEnvironment k (N.atom a) env) r)

theorem holdsSubstitution {k G D} (M : FOModel) (N : NameDomain k M.base)
    (B : Goal k G) (sigma : Substitution G D) (env : Environment M.base D) :
    holds M N (B.subst sigma) env = holds M N B (substituteEnvironment sigma env) := by
  induction B generalizing D with
  | fo A => exact interpSubstitution M sigma env A
  | fresh n t | equal n t => simp only [Goal.subst, holds, evaluateSubstitution]
  | nabla body ih =>
    simp only [Goal.subst, holds, ih, liftEnvironment]

def Valid {k G} (g : History k G) (D : FirstOrder.Context G) (B : Goal k G) : Prop :=
  forall (M : FOModel) (N : NameDomain k M.base) (env : Environment M.base G),
    N.Legal g env -> forall r, interpContext M D env r -> holds M N B env r

theorem soundness {k G m} {g : History k G} {D B} (p : Derivation m g D B) : Valid g D B := by
  induction p with
  | fo p => exact fun M _ env _ => FirstOrder.soundness p M env
  | freshR h p => exact fun M N env e r hr => .intro (FirstOrder.soundness p M env r hr) (h.sound N env e)
  | reflR _ p => exact fun M _ env _ r hr => .intro (FirstOrder.soundness p M env r hr) rfl
  | nablaR _ ih =>
    intro M N env e r hr
    let .intro E he := N.cofiniteLegal e
    refine .intro E (fun a ha => ih M N _ (he a ha) r ?_)
    rw [weakenContextInterp]
    exact hr
  | cut _ p _ ih =>
    intro M N env e r hr
    rw [interpContextAppend] at hr
    apply M.resources.pcm.starCases hr
    intro x y j hx hy
    exact ih M N env e r (M.resources.pcm.starIntro j (FirstOrder.soundness p M env x hx) hy)

/-- Validity of opening a generic assumption with a fresh eigenname. The
    resource split is fixed before the witness is chosen. No support
    reflection or distributivity of cofinite quantification over star is used. -/
theorem nablaLeftSound {k G} {g : History k G} (D : FirstOrder.Context G)
    (A : Goal k (k :: G)) (B : Goal k G)
    (step : forall (M : FOModel) (N : NameDomain k M.base) (env : Environment M.base (k :: G)),
      N.Legal (.fresh g) env -> forall r,
      M.resources.pcm.star (holds M N A env) (interpContext M (weakenContext k D) env) r ->
      holds M N (B.subst (weakeningSubstitution k)) env r) :
    forall (M : FOModel) (N : NameDomain k M.base) (env : Environment M.base G),
      N.Legal g env -> forall r,
      M.resources.pcm.star (holds M N (.nabla A) env) (interpContext M D env) r -> holds M N B env r := by
  intro M N env e r h
  apply M.resources.pcm.starCases h
  intro x y j hx hy
  let .intro E he := N.cofiniteLegal e
  let .intro F hf := hx
  let .intro a ha := existsFresh (E ++ F)
  have both := outsideAppend.mp ha
  have raised := step M N _ (he a both.1) r
  rw [holdsSubstitution, weakenContextInterp] at raised
  exact raised (M.resources.pcm.starIntro j (hf a both.2) hy)

end Prefix
end Lucifer.Nominal
