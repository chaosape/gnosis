import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Transport
namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportEvidence
private def signature : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun _ => .base 0
private def s : Ty signature.arity := .base 0
private def h : History signature [s] [] [s, s] := .fresh s (.head []) (.ordinary s .empty)
def original : Tree .full h [] (.fact (.fresh (.head []) (.var .here) (.var (.there .here)))) :=
  .facts (h := h) (fs := []) (.history (.newest (.head []) (.ordinary s .empty) (.var .here)))
def image := (original.transport (.identity h)).tree
private def apartNewest {G} {hist : Scoped.History signature [s] G}
    {t u} {allowed : List.Mem t [s]} {n : Term signature G t} {v : Term signature G u}
    (p : ApartTree hist allowed n v) : Bool :=
  match p with
  | .newest _ _ _ => true
  | .transport _ _ => false
private def factNewest {G} {hist : Scoped.History signature [s] G} {fs f}
    (p : FactTree hist fs f) : Bool :=
  match p with
  | .history p => apartNewest p
  | _ => false
private def newest {P G g a} {hist : History signature [s] P G} (p : Tree .full hist g a) : Bool :=
  match p with
  | .facts p => factNewest p
  | _ => false
theorem originalAccepted : original.check = true := rfl
theorem imageAccepted : image.check = true := rfl
theorem originalCutFree : original.hasCut = false := rfl
theorem imageCutFree : image.hasCut = false := rfl
/-- Identity transport preserves an accepted history certificate literally.
    The explicit identity branch in fact transport prevents the old spurious
    history-map node. General coordinate maps still have separate naturality
    and termination-preservation obligations. -/
theorem identityPreservesEvidence : image = original := rfl
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportEvidence
