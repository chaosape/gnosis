import Prover.Ground

/-! Reuse a single submission under two interpretations. A projection
on atoms need not preserve an implication, so project only the selected
facts and discharge the R proof again for each interpretation. -/
namespace Gnosis.Prover.Reasoning.Ground

variable {A : Type} {t : Theory A} {p q : A -> Prop} {o : Outline}

def atomic (ctx : Context) : Bool :=
  ctx.all (fun e => match e.2 with | .atom _ => true | _ => false)

theorem projectAtoms {ctx : Context} (ok : atomic ctx = true)
    (known : Supported (t.meaning p) ctx) (weaken : forall a, p a -> q a) :
    Supported (t.meaning q) ctx := by
  intro e hit
  have valid := known e hit
  have atom := List.all_eq_true.mp ok e hit
  let .mk x f := e
  cases f <;> try contradiction
  rename_i i
  change t.meaning p i at valid
  change t.meaning q i
  unfold Theory.meaning at valid
  unfold Theory.meaning
  cases ix : t.atoms[i]? <;> rw [ix] at valid
  . contradiction
  . exact weaken _ valid

def checkPair (t : Theory A) (oracle : Oracle (fun a => p a /\ q a)) (o : Outline)
    (lib : Library := []) :
    Except String { c : Certified t p o //
      Supported (t.meaning fun a => p a /\ q a) c.ctx } := do
  let joint <- check t oracle o lib
  if valid : atomic joint.ctx = true then
    return .mk (.mk joint.lib joint.ctx (projectAtoms valid joint.known (fun _ h => h.1))
      joint.proofs) joint.known
  throw "expected atomic premises"

theorem Certified.paired (c : Certified t p o)
    (extra : Supported (t.meaning fun a => p a /\ q a) c.ctx) :
    Supported (t.meaning fun a => p a /\ q a) t.claims :=
  (Certified.mk (holds := fun a => p a /\ q a) c.lib c.ctx extra c.proofs).sound

end Gnosis.Prover.Reasoning.Ground
