import Lucifer.Nominal.History

namespace Lucifer.Nominal.History
open FirstOrder

/-- Insert one fresh declaration, optionally underneath other fresh binders.
    This describes exactly the scopes crossed by a prenex generic goal. -/
inductive Insert {k : Ty} : {G D : List Ty} -> History k G -> History k D -> Type where
  | here {G} (g : History k G) : Insert g (.fresh g)
  | under {G D} {g : History k G} {d : History k D} :
      Insert g d -> Insert (.fresh g) (.fresh d)

namespace Insert

def embedding {k G D} {g : History k G} {d : History k D} : Insert g d -> Map g d
  | .here g => .dropFresh g
  | .under o => .liftFresh o.embedding

private def defaultTerm (G : List Ty) (k : Ty) : Term G k :=
  .apply {arity := 0, domain := Fin.elim0, result := k} (fun i => nomatch i)

/-- Used only to lower ordinary first-order proofs. The current first-order
    syntax includes a nullary function symbol at every sort. This substitution
    need not preserve nominal freshness, so it cannot lower an Apart proof. -/
def retract {k G D} {g : History k G} {d : History k D} : Insert g d -> Substitution D G
  | .here _ => instantiateSubstitution k (defaultTerm _ k)
  | .under o => liftSubstitution k o.retract

theorem sectionLaw {k G D} {g : History k G} {d : History k D} (o : Insert g d) :
    composeSubstitution o.embedding.terms o.retract = identitySubstitution G := by
  induction o with
  | here g => funext s i h; exact instantiateSubstitutionSucc k (defaultTerm _ k) i h
  | under o ih =>
    change composeSubstitution (liftSubstitution k o.embedding.terms)
      (liftSubstitution k o.retract) = identitySubstitution _
    rw [<- liftComposition, ih, liftIdentity]

theorem termInjective {k G D s} {g : History k G} {d : History k D} (o : Insert g d)
    {t u : Term G s} (eq : substitute o.embedding.terms t = substitute o.embedding.terms u) : t = u := by
  have back := congrArg (substitute o.retract) eq
  simpa only [substituteComposition, sectionLaw, substituteTermIdentity] using back

end Insert
end Lucifer.Nominal.History
