import Logic.Reasoning.Structure

/-! Cut elimination for the intuitionistic reasoning judgment R.
Reusable assumptions permit simultaneous substitution of proofs. Explicit
composition is available only in full mode, so full derivations reduce to
free derivations without replacing any logical rule. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

namespace Derives

variable {V : List S}

/-- A family of free proofs for every hypothesis occurrence in `H`. -/
abbrev Providers (H K : List (Form signature V)) : Prop :=
  forall {formula : Form signature V}, List.Mem formula H ->
    Derives signature .free K formula

theorem providers_cons {H K : List (Form signature V)}
    {extra : Form signature V} (providers : Providers H K) :
    Providers (extra :: H) (extra :: K) := by
  intro formula member
  cases member with
  | head _ => exact .hyp (List.Mem.head _)
  | tail _ older => exact (providers older).weaken

theorem providers_rename {V W : List S} (rho : Ren V W)
    {H K : List (Form signature V)} (providers : Providers H K) :
    Providers (Form.renameList rho H) (Form.renameList rho K) := by
  intro formula member
  cases (Form.mem_renameList_iff rho H formula).mp member with
  | intro source rest =>
      cases rest with
      | intro sourceMember equality =>
          rw [<- equality]
          exact (providers sourceMember).rename rho

/-- Simultaneous proof substitution in free mode. Every reusable hypothesis
may be discharged by the same proof or by distinct proofs; the theorem does
not depend on the shape of the supplied family. -/
theorem substituteFree {H K : List (Form signature V)}
    {formula : Form signature V}
    (consumer : Derives signature .free H formula)
    (providers : Providers H K) :
    Derives signature .free K formula := by
  revert providers
  induction consumer with
  | hyp member =>
      intro providers
      exact providers member
  | falseElim premise ih =>
      intro providers
      exact .falseElim (ih providers)
  | conjIntro left right leftIH rightIH =>
      intro providers
      exact .conjIntro (leftIH providers) (rightIH providers)
  | conjElimLeft premise ih =>
      intro providers
      exact .conjElimLeft (ih providers)
  | conjElimRight premise ih =>
      intro providers
      exact .conjElimRight (ih providers)
  | impIntro premise ih =>
      intro providers
      exact .impIntro (ih (providers_cons providers))
  | impElim function argument functionIH argumentIH =>
      intro providers
      exact .impElim (functionIH providers) (argumentIH providers)
  | disjIntroLeft premise ih =>
      intro providers
      exact .disjIntroLeft (ih providers)
  | disjIntroRight premise ih =>
      intro providers
      exact .disjIntroRight (ih providers)
  | disjElim premise left right premiseIH leftIH rightIH =>
      intro providers
      exact .disjElim (premiseIH providers)
        (leftIH (providers_cons providers))
        (rightIH (providers_cons providers))
  | allIntro sort body premise ih =>
      intro providers
      exact .allIntro sort body
        (ih (providers_rename (Ren.weaken sort) providers))
  | allElim body term premise ih =>
      intro providers
      exact .allElim body term (ih providers)
  | exIntro body term premise ih =>
      intro providers
      exact .exIntro body term (ih providers)
  | exElim body target premise branch premiseIH branchIH =>
      intro providers
      have branchProviders : Providers
          (body :: Form.renameList (Ren.weaken _) _)
          (body :: Form.renameList (Ren.weaken _) K) :=
        providers_cons (providers_rename (Ren.weaken _) providers)
      exact .exElim body target (premiseIH providers)
        (branchIH branchProviders)
  | eqRefl term =>
      intro _
      exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      intro providers
      exact .eqReplace (equalityIH providers) slot (proofIH providers)
  | comp allowed _ _ _ _ =>
      cases allowed

/-- Discharge one head assumption using a free proof. -/
theorem cutAdmissible {H : List (Form signature V)}
    {cut formula : Form signature V}
    (producer : Derives signature .free H cut)
    (consumer : Derives signature .free (cut :: H) formula) :
    Derives signature .free H formula :=
  substituteFree consumer (fun member => by
    cases member with
    | head _ => exact producer
    | tail _ older => exact .hyp older)

/-- Every full R derivation has a derivation in free mode. Induction on the
derivation removes each explicit composition node by simultaneous proof
substitution after eliminating its producer and consumer. -/
theorem eliminateCuts {H : List (Form signature V)}
    {formula : Form signature V}
    (proof : Derives signature .full H formula) :
    Derives signature .free H formula := by
  induction proof with
  | hyp member => exact .hyp member
  | falseElim premise ih => exact .falseElim ih
  | conjIntro left right leftIH rightIH => exact .conjIntro leftIH rightIH
  | conjElimLeft premise ih => exact .conjElimLeft ih
  | conjElimRight premise ih => exact .conjElimRight ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | disjIntroLeft premise ih => exact .disjIntroLeft ih
  | disjIntroRight premise ih => exact .disjIntroRight ih
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim premiseIH leftIH rightIH
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | allElim body term premise ih => exact .allElim body term ih
  | exIntro body term premise ih => exact .exIntro body term ih
  | exElim body target premise branch premiseIH branchIH =>
      exact .exElim body target premiseIH branchIH
  | eqRefl term => exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | comp _ producer consumer producerIH consumerIH =>
      exact substituteFree consumerIH (by
        intro formula member
        cases member with
        | head _ => exact producerIH
        | tail _ older => exact .hyp older)

/-- Embed a cut-free reasoning derivation into full mode. -/
theorem embedFree {H : List (Form signature V)}
    {formula : Form signature V}
    (proof : Derives signature .free H formula) :
    Derives signature .full H formula := by
  induction proof with
  | hyp member => exact .hyp member
  | falseElim premise ih => exact .falseElim ih
  | conjIntro left right leftIH rightIH => exact .conjIntro leftIH rightIH
  | conjElimLeft premise ih => exact .conjElimLeft ih
  | conjElimRight premise ih => exact .conjElimRight ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | disjIntroLeft premise ih => exact .disjIntroLeft ih
  | disjIntroRight premise ih => exact .disjIntroRight ih
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim premiseIH leftIH rightIH
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | allElim body term premise ih => exact .allElim body term ih
  | exIntro body term premise ih => exact .exIntro body term ih
  | exElim body target premise branch premiseIH branchIH =>
      exact .exElim body target premiseIH branchIH
  | eqRefl term => exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | comp allowed _ _ _ _ => cases allowed

end Derives

end Logic.Reasoning
