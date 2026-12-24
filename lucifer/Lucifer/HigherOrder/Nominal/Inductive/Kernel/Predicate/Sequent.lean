import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Variance

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Replacement of assumptions is contravariant and preserves every
    resource occurrence, including repetitions of the same formula. -/
theorem useContext (g : List (Template S N P G)) {rho eta : Assignment S N P}
    (related : forall a, List.Mem a g -> a.Related eta rho) (w : Equational.World S N G)
    {d : Context S N G} {c : Formula S N G}
    (p : CutFree w (g.map (Template.instantiate rho) ++ d) c) :
    CutFree w (g.map (Template.instantiate eta) ++ d) c := by
  induction g generalizing d with
  | nil => exact p
  | cons a g ih =>
    have tail : CutFree w (g.map (Template.instantiate eta) ++ (a.instantiate rho :: d)) c :=
      ih (fun b hb => related b (.tail _ hb)) (.exchange List.perm_middle.symm p)
    have head := a.mapProof (related a (.head _)) w
    have result := cutAdmissible (d := g.map (Template.instantiate eta) ++ d) head (.exchange List.perm_middle tail)
    simpa only [List.map_cons, List.cons_append, List.singleton_append, List.nil_append] using result

theorem transportCutFree (g : List (Template S N P G)) (c : Template S N P G)
    {rho eta : Assignment S N P}
    (inputs : forall a, List.Mem a g -> a.Related eta rho) (output : c.Related rho eta)
    (w : Equational.World S N G) (p : CutFree w (g.map (Template.instantiate rho)) (c.instantiate rho)) :
    CutFree w (g.map (Template.instantiate eta)) (c.instantiate eta) := by
  have moved := useContext g inputs w (d := []) (by simpa only [List.append_nil] using p)
  have result := cutAdmissible (by simpa only [List.append_nil] using moved) (c.mapProof output w)
  simpa only [List.append_nil] using result

theorem transportProvable (g : List (Template S N P G)) (c : Template S N P G)
    {rho eta : Assignment S N P}
    (inputs : forall a, List.Mem a g -> a.Related eta rho) (output : c.Related rho eta)
    (w : Equational.World S N G) (p : Provable w (g.map (Template.instantiate rho)) (c.instantiate rho)) :
    CutFree w (g.map (Template.instantiate eta)) (c.instantiate eta) :=
  transportCutFree g c inputs output w (cutElimination p)

theorem equivalentProvable (g : List (Template S N P G)) (c : Template S N P G)
    {rho eta : Assignment S N P} (eq : Equivalent rho eta) (w : Equational.World S N G) :
    Provable w (g.map (Template.instantiate rho)) (c.instantiate rho) <->
      Provable w (g.map (Template.instantiate eta)) (c.instantiate eta) := by
  constructor
  . intro p
    exact (transportProvable g c (fun a _ => a.relatedEquivalent (.intro eq.right eq.left))
      (c.relatedEquivalent eq) w p).ofCutFree .full
  . intro p
    exact (transportProvable g c (fun a _ => a.relatedEquivalent eq)
      (c.relatedEquivalent (.intro eq.right eq.left)) w p).ofCutFree .full

theorem varianceSequent (g : List (Template S N P G)) (c : Template S N P G) (signs : Directions P)
    (inputs : forall a, List.Mem a g -> a.checkVariance signs false = true)
    (output : c.checkVariance signs true = true) {rho eta : Assignment S N P}
    (h : Directed signs rho eta) (w : Equational.World S N G)
    (p : Provable w (g.map (Template.instantiate rho)) (c.instantiate rho)) :
    CutFree w (g.map (Template.instantiate eta)) (c.instantiate eta) :=
  transportProvable g c (fun a ha => (a.varianceRelated signs h).right (inputs a ha))
    ((c.varianceRelated signs h).left output) w p

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
