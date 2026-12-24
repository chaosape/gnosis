import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.SideRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
variable {S : Signature} {N : List (Ty S.arity)} {P G}

/-- Turn a dependent argument vector into an ordinary typed formal context. -/
def domainList : {n : Nat} -> (Fin n -> Ty S.arity) -> List (Ty S.arity)
  | 0, _ => []
  | _ + 1, d => d 0 :: domainList (fun i => d i.succ)

def domainVariable : {n : Nat} -> (d : Fin n -> Ty S.arity) -> (i : Fin n) -> Var (domainList d) (d i)
  | _ + 1, _, .mk 0 _ => .here
  | _ + 1, d, .mk (i + 1) hi => .there (domainVariable (fun j => d j.succ) (.mk i (Nat.lt_of_succ_lt_succ hi)))

def domainSubstitution {G} : {n : Nat} -> (d : Fin n -> Ty S.arity) ->
    ((i : Fin n) -> Term S G (d i)) -> Substitution S (domainList d) G
  | 0, _, _, _, v => nomatch v
  | _ + 1, _, args, _, .here => args 0
  | _ + 1, d, args, _, .there v => domainSubstitution (fun i => d i.succ) (fun i => args i.succ) v

theorem domainInstance {n} (d : Fin n -> Ty S.arity) (args : (i : Fin n) -> Term S G (d i)) (i : Fin n) :
    domainSubstitution d args (domainVariable d i) = args i := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => d j.succ) (fun j => args j.succ) i

theorem domainEquality {n} {w : AssumedFacts.World S N P G} (d : Fin n -> Ty S.arity)
    (args other : (i : Fin n) -> Term S G (d i))
    (eq : forall i, w.Proves (.equal (args i) (other i))) :
    forall {s} (v : Var (domainList d) s), w.Proves (.equal (domainSubstitution d args v) (domainSubstitution d other v)) := by
  induction n with
  | zero => intro s v; exact nomatch v
  | succ n ih =>
    intro s v
    cases v with
    | here => exact eq 0
    | there v => exact ih (fun i => d i.succ) (fun i => args i.succ) (fun i => other i.succ) (fun i => eq i.succ) v

theorem atomInstance {w : AssumedFacts.World S N P G} (p : Scoped.PredicateSymbol S)
    (args other : (i : Fin p.arity) -> Term S G (p.domain i))
    (eq : forall i, w.Proves (.equal (args i) (other i))) :
    InstanceEquality w.history w.facts (.fixed (.atom p args)) (.fixed (.atom p other)) := by
  have result := InstanceEquality.substitute (h := w.history)
    (Formula.fixed (P := P) (N := N) (.atom p (fun i => .var (domainVariable p.domain i))))
    (domainSubstitution p.domain args) (domainSubstitution p.domain other)
    (Replacement.identity P G) (domainEquality p.domain args other eq)
  simpa only [Formula.replaceIdentity, Formula.substitute, Inductive.Positive.substituteFormula,
    Lucifer.HigherOrder.Quantified.substitute, subst, domainInstance] using result

theorem atomCongruence {w : AssumedFacts.World S N P G} (p : Scoped.PredicateSymbol S)
    (args other : (i : Fin p.arity) -> Term S G (p.domain i))
    (eq : forall i, w.Proves (.equal (args i) (other i))) :
    AssumedFacts.CutFree w [.fixed (.atom p args)] (.fixed (.atom p other)) :=
  AssumedFacts.Derives.rewrite (atomInstance p args other eq) (AssumedFacts.identity _)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
