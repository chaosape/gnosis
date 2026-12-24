import Lucifer.HigherOrder.Linear.Syntax
import Lucifer.Labelled.Cut

namespace Lucifer.HigherOrder.Linear

theorem cutElimination {S G p} {V : Context S p G} {A} (proof : Derives .full V A) :
    Derives .free V A := Labelled.cutElimination proof

theorem cutAdmissible {S G p} {V D : Context S p G} {A B}
    (producer : Derives .free V A) (consumer : Derives .free (A :: D) B) :
    Derives .free (V ++ D) B := Labelled.cutAdmissible producer consumer

/-- An implication theorem consumes all of its own resources and those of
    its argument. Type-correct instantiation is supplied by substituteDerivation. -/
theorem applyTheorem {S G p} {V D : Context S p G} {A B}
    (lemma : Derives .full V (.lolli A B)) (argument : Derives .full D A) :
    Derives .free (V ++ D) B := by
  apply cutElimination
  apply Labelled.Derives.cut rfl lemma
  simpa only [List.append_nil] using Labelled.Derives.lolliL (D := []) argument (.id (A := B))


end Lucifer.HigherOrder.Linear
