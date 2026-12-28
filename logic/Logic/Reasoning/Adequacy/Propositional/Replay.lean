import Logic.Reasoning.Adequacy.Propositional.Sharing
import Logic.Reasoning.Higher.Format

/-! The expected claim is supplied separately from the proof. These are
existence and rejection theorems for the external token checker. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Logic.Certificate.CutElimination
open Logic (Context Mode)
open Higher.Wire
variable {m : Mode} {g d : Context} {a : Logic.Formula} {n : Nat}

def Replayable (A : Higher.Formula []) :=
  exists tokens, checkTokens (emit (Claim.mk .free [] [] A).encode []) tokens = true

theorem replay_iff (A : Higher.Formula []) :
    Replayable A <-> Higher.Derives .free [] A :=
  checkTokens_iff (Claim.mk .free [] [] A)

theorem replayWithin :
    Replayable (ask program (withinR (qM m) (num n) (qG g) (qG d) (qF a))) <->
      Within m n (g ++ d) a :=
  (replay_iff _).trans withinR_iff

theorem replayDerivable :
    Replayable (ask program (derivableR (qM m) (qG g) (qG d) (qF a))) <->
      Logic.Derives m (g ++ d) a :=
  (replay_iff _).trans derivableR_iff

theorem replayMerge : Replayable mergeClaim := (replay_iff _).mpr mergeProof

theorem replayTensor : Replayable sharedTensorClaim := (replay_iff _).mpr sharedTensor

theorem replayLoose : Replayable looseTensorClaim := (replay_iff _).mpr looseTensor

end Logic.Reasoning.Specification.Propositional.Internal
