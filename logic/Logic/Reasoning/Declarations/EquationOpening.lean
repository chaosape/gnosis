import Logic.Reasoning.Declarations.RecursionTheory

/-! Opening a closed equation in ordinary R. Quantification closes the head
of the field scope first, so elimination supplies the tail before the head.
No equation rule or assumption about the meaning of the symbols is used. -/

namespace Logic.Reasoning

theorem Derives.openQuantifiedEquation {S : Type} {signature : Signature S}
    {scope V : List S} {mode : RMode} {H : List (Form signature V)}
    (sigma : Sub signature scope V) (body : Form signature scope)
    {empty : Sub signature [] V}
    (proof : Derives signature mode H
      (Form.subst empty (FunctionDefinition.quantifyEquation scope body))) :
    Derives signature mode H (Form.subst sigma body) := by
  induction scope with
  | nil =>
    have same : empty = sigma := by
      funext s x
      cases x
    rw [<- same]
    exact proof
  | cons s rest ih =>
    let tail : Sub signature rest V := fun t x => sigma t (.tail s x)
    let head := sigma s (.head s)
    have outer := ih tail (.all s body) proof
    have opened := Derives.allElim (Form.subst (Sub.lift s tail) body) head outer
    unfold Form.openBinder at opened
    rw [Form.subst_comp] at opened
    have same : Sub.comp (Sub.head s head) (Sub.lift s tail) = sigma := by
      funext t x
      cases x with
      | head => rfl
      | tail _ y => exact Term.open_weaken s head (tail _ y)
    rw [same] at opened
    exact opened

end Logic.Reasoning
