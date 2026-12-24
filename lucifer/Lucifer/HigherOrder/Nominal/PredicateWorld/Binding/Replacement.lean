import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Arguments

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def formalVar {K G : List (Ty S.arity)} {s : Ty S.arity} : Var K s -> Var (K ++ G) s
  | .here => .here
  | .there v => .there (formalVar v)

def captureVar {G : List (Ty S.arity)} (K : List (Ty S.arity)) {s : Ty S.arity} (v : Var G s) : Var (K ++ G) s :=
  match K with | [] => v | _ :: K => .there (captureVar K v)

def formalArguments (K G : List (Ty S.arity)) : Substitution S K (K ++ G) := fun v => .var (formalVar v)
def captureArguments (K G : List (Ty S.arity)) : Substitution S G (K ++ G) := fun v => .var (captureVar K v)

def underArguments {G H : List (Ty S.arity)} (K : List (Ty S.arity)) (sigma : Substitution S G H) :
    Substitution S (K ++ G) (K ++ H) :=
  match K with | [] => sigma | s :: K => Substitution.lift s (underArguments K sigma)

theorem appendFormal {K G H} (args : Substitution S K H) (capture : Substitution S G H) {s} (v : Var K s) :
    appendSubstitution args capture (formalVar v) = args v := by
  induction v with
  | here => rfl
  | there v ih => exact ih (fun i => args (.there i))

theorem appendCapture {K G H} (args : Substitution S K H) (capture : Substitution S G H) {s} (v : Var G s) :
    appendSubstitution args capture (captureVar K v) = capture v := by
  induction K with
  | nil => rfl
  | cons s K ih => exact ih (fun i => args (.there i))

theorem formalOpen {P K G} (i : Slot P K) (args : Substitution S K G) :
    (Formula.pred i (formalArguments K G) : Formula S N P (K ++ G)).openArguments args = .pred i args := by
  unfold Formula.openArguments Formula.substitute
  congr 1
  funext s v
  exact appendFormal args Term.var v

/-- Each replacement is syntax with explicit formal arguments followed by
    captured variables. This permits open formula-valued instantiation. -/
abbrev Replacement (S : Signature) (N : List (Ty S.arity)) (P Q : List (List (Ty S.arity))) (G : List (Ty S.arity)) :=
  {K : List (Ty S.arity)} -> Slot P K -> Formula S N Q (K ++ G)

def Replacement.cons {P Q K G} (a : Formula S N Q (K ++ G)) (r : Replacement S N P Q G) : Replacement S N (K :: P) Q G :=
  fun i => match i with | .here => a | .there j => r j

def Replacement.mapTerms {P Q G H} (r : Replacement S N P Q G) (sigma : Substitution S G H) : Replacement S N P Q H :=
  fun i => (r i).substitute (underArguments _ sigma)

def Replacement.lift {P Q G} (K : List (Ty S.arity)) (r : Replacement S N P Q G) : Replacement S N (K :: P) (K :: Q) G :=
  fun i => match i with
    | .here => .pred .here (formalArguments K G)
    | .there j => (r j).rename (fun i => .there i)

def Formula.replace {P Q G} (r : Replacement S N P Q G) : Formula S N P G -> Formula S N Q G
  | .fixed a => .fixed a
  | .pred i args => (r i).openArguments args
  | .tensor a b => .tensor (a.replace r) (b.replace r)
  | .lolli a b => .lolli (a.replace r) (b.replace r)
  | .conj a b => .conj (a.replace r) (b.replace r)
  | .plus a b => .plus (a.replace r) (b.replace r)
  | .bang a => .bang (a.replace r)
  | .all s a => .all s (a.replace (r.mapTerms (weakeningSubstitution s)))
  | .ex s a => .ex s (a.replace (r.mapTerms (weakeningSubstitution s)))
  | .nabla s allowed a => .nabla s allowed (a.replace (r.mapTerms (weakeningSubstitution s)))
  | .allPred K a => .allPred K (a.replace (r.lift K))
  | .exPred K a => .exPred K (a.replace (r.lift K))

def Replacement.identity (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) : Replacement S N P P G :=
  fun i => .pred i (formalArguments _ G)

def Replacement.single {P K G} (value : Formula S N P (K ++ G)) : Replacement S N (K :: P) P G :=
  fun i => match i with | .here => value | .there j => Replacement.identity P G j

def Formula.instantiatePredicate {P K G} (a : Formula S N (K :: P) G) (value : Formula S N P (K ++ G)) : Formula S N P G :=
  a.replace (Replacement.single value)

/-- Compose captured replacements while replacing their captured term
    variables. Formal arguments are protected by underArguments. -/
def Replacement.compose {P Q R G H} (r : Replacement S N P Q G) (sigma : Substitution S G H)
    (q : Replacement S N Q R H) : Replacement S N P R H :=
  fun i => ((r i).substitute (underArguments _ sigma)).replace (q.mapTerms (captureArguments _ H))

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
