import Logic.Reasoning.Adequacy.Quantified.Sequents
import Logic.Reasoning.Higher.Format

/-! R-only evidence for a quoted SL sequent. The trusted caller fixes
the indices and supplies only declarations justified by the signature.
The goal does not depend on the R proof or any SL evidence stream. -/
namespace Logic.Reasoning.Adequacy.Quantified.Sequents
open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld
open Specification.Indexed Specification.Indexed.Sequents
open BinderTrial (Bits)

variable {S : Logic.HigherOrder.Signature} {N G : List (Ty S.arity)}
  {P : List (List (Ty S.arity))}

/-- Declaration selection remains an external, signature-indexed parameter. -/
structure Declarations (S : Logic.HigherOrder.Signature) where
  entries : List Bits
  legal : Theory.Legal (Input (Terms.signature S)) entries

def expected (d : Declarations S) (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) : Higher.Wire.Claim :=
  .mk .free [] [] (Higher.Horn.ask (Theory.supply program d.entries)
    (derivable (world m h) (data g) (data a)))

def checkR (d : Declarations S) (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G)
    (proof : List Nat) : Bool :=
  Higher.Wire.checkTokens (Higher.Wire.emit (expected d m h g a).encode []) proof

theorem checkR_sound {d : Declarations S} {m : Logic.Mode} {h : History S N P G}
    {g : Binding.Quantified.Context S N P G} {a : Binding.Formula S N P G} {proof : List Nat}
    (ok : checkR d m h g a proof = true) : Binding.Quantified.Derives m h g a :=
  (correspondence m h g a).mp (.intro d.entries (.intro d.legal
    ((Higher.Wire.checkTokens_iff (expected d m h g a)).mp (.intro proof ok))))

theorem checkR_iff (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) :
    (exists d proof, checkR d m h g a proof = true) <-> Binding.Quantified.Derives m h g a := by
  constructor
  . intro p
    let .intro _ (.intro _ ok) := p
    exact checkR_sound ok
  . intro p
    let .intro ds (.intro legal d) := (correspondence m h g a).mpr p
    exact .intro (.mk ds legal) ((Higher.Wire.checkTokens_iff (expected (.mk ds legal) m h g a)).mpr d)

end Logic.Reasoning.Adequacy.Quantified.Sequents
