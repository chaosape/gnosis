import Lucifer.Nominal.Entailment
import Lucifer.Nominal.PrefixSemantics

namespace Lucifer.Nominal.Prefix
open FirstOrder

theorem holdsStable {k G} (M : FOModel) (N : NameDomain k M.base) (B : Goal k G)
    (env : Environment M.base G) : M.resources.Stable (holds M N B env) := by
  induction B with
  | fo A => exact interpStable M A env
  | fresh _ _ | equal _ _ => exact fun j h p => .intro (M.resources.combine j h p.1) p.2
  | nabla body ih =>
    intro x y r j h p
    let .intro E he := p
    exact .intro E (fun a ha => ih _ j h (he a ha))

theorem Replacement.interp {G s} {t u : Term G s} {A B} (rep : Replacement t u A B)
    (M : FOModel) (e : Environment M.base G) (eq : evaluate t e = evaluate u e) :
    FirstOrder.interp M A e = FirstOrder.interp M B e := by
  cases rep <;> simp only [interpInstantiate, eq]

def Entails.Valid {k G} (g : History k G) (A : Goal k G) (D : FirstOrder.Context G)
    (B : Goal k G) : Prop :=
  forall (M : FOModel) (N : NameDomain k M.base) (env : Environment M.base G),
    N.Legal g env -> forall x y r, M.resources.pcm.Join x y r ->
    holds M N A env x -> interpContext M D env y -> holds M N B env r

theorem Entails.soundness {k G m} {g : History k G} {A D B} (p : Entails m g A D B) :
    Entails.Valid g A D B := by
  induction p with
  | id => exact fun M N env _ _ _ _ j a d => holdsStable M N _ env (M.resources.pcm.comm j) d a
  | foL p => exact fun M N env e _ _ r j a d =>
      Prefix.soundness p M N env e r (M.resources.pcm.starIntro j a d)
  | freshL p | equalL p =>
    exact fun M N env e _ _ r j a d =>
      Prefix.soundness p M N env e r (M.resources.pcm.starIntro j a.1 d)
  | rewriteL rep perm p =>
    intro M N env legal x y r j test ctx
    rw [interpContextPerm M env perm] at ctx
    simp only [interpContext, rep.interp M env test.2] at ctx
    exact Prefix.soundness p M N env legal r (interpContextStable M _ env j test.1 ctx)
  | nablaL _ ih =>
    intro M N env e x y r j hx hy
    apply nablaLeftSound _ _ _ _ M N env e r (M.resources.pcm.starIntro j hx hy)
    intro L domain rho legal total h
    exact L.resources.pcm.starCases h (fun u v split hu hv => ih L domain rho legal u v total split hu hv)
  | generic _ ih =>
    intro M N env e x y r j a d
    let .intro E he := N.cofiniteLegal e
    let .intro F hf := a
    refine .intro (E ++ F) (fun n hn => ?_)
    have both := outsideAppend.mp hn
    apply ih M N _ (he n both.1) x y r j (hf n both.2)
    rw [weakenContextInterp]
    exact d
  | cut _ _ _ ihp ihq =>
    intro M N env e x side r j a d
    rw [interpContextAppend] at d
    apply M.resources.pcm.starCases d
    intro v w split hv hw
    let .intro xv (.intro left right) := M.resources.pcm.reassocLeft split j
    exact ihq M N env e xv w r right (ihp M N env e x v xv left a hv) hw

end Lucifer.Nominal.Prefix
