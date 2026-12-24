import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Syntax

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
variable {S : Signature} {N : List (Ty S.arity)}

/-- Formal arguments precede captured term variables. A closure may refer to
    either, and nested term binders still use ordinary capture-avoiding lifting. -/
def appendSubstitution {K G H : List (Ty S.arity)} (args : Substitution S K H)
    (capture : Substitution S G H) : Substitution S (K ++ G) H :=
  match K with
  | [] => capture
  | _ :: _ => fun v => match v with
    | .here => args .here
    | .there j => appendSubstitution (fun i => args (.there i)) capture j


def Formula.openArguments {P K G} (a : Formula S N P (K ++ G)) (args : Substitution S K G) : Formula S N P G :=
  a.substitute (appendSubstitution args Term.var)


end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
