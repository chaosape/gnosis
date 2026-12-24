import Lucifer.Nominal.History

namespace Lucifer.Nominal.Scoped
open FirstOrder

/-- The order is shared by all linear resources. Only designated sorts may
    be introduced as fresh names; ordinary declarations may have any sort. -/
inductive History (N : List Ty) : List Ty -> Type where
  | empty : History N []
  | ordinary {G} (s : Ty) : History N G -> History N (s :: G)
  | fresh {G} (s : Ty) (allowed : List.Mem s N) : History N G -> History N (s :: G)

namespace History
variable {N : List Ty}

inductive Map : {G H : List Ty} -> History N G -> History N H -> Type where
  | id {G} (g : History N G) : Map g g
  | assignVar {G H s} {g : History N G} {h : History N H} (t : Term H s) :
      Map g h -> Map (.ordinary s g) h
  | dropOrdinary {G} (s : Ty) (g : History N G) : Map g (.ordinary s g)
  | dropFresh {G} (s : Ty) (allowed : List.Mem s N) (g : History N G) : Map g (.fresh s allowed g)
  | liftOrdinary {G H} {g : History N G} {h : History N H} (s : Ty) :
      Map g h -> Map (.ordinary s g) (.ordinary s h)
  | liftFresh {G H} {g : History N G} {h : History N H} (s : Ty) (allowed : List.Mem s N) :
      Map g h -> Map (.fresh s allowed g) (.fresh s allowed h)
  | comp {G H K} {g : History N G} {h : History N H} {k : History N K} :
      Map g h -> Map h k -> Map g k

def Map.terms {G H} {g : History N G} {h : History N H} : Map g h -> Substitution G H
  | .id _ => identitySubstitution _
  | .assignVar t m => Nominal.History.assign t m.terms
  | .dropOrdinary s _ => weakeningSubstitution s
  | .dropFresh s _ _ => weakeningSubstitution s
  | .liftOrdinary s m => liftSubstitution s m.terms
  | .liftFresh s _ m => liftSubstitution s m.terms
  | .comp m n => composeSubstitution m.terms n.terms

/-- Ordinary instantiation never identifies two fresh declarations. It can
    assign an already available nominal variable to a later ordinary one. -/
def instantiate {G s} (g : History N G) (t : Term G s) : Map (.ordinary s g) g :=
  .assignVar t (.id g)

theorem instantiateTerms {G s} (g : History N G) (t : Term G s) :
    (instantiate g t).terms = instantiateSubstitution s t := by
  funext ty i typed
  cases i using Fin.cases with
  | zero => cases typed; rfl
  | succ i => rw [instantiateSubstitutionSucc s t i typed]; rfl

end History

variable {N : List Ty}

/-- This side judgment contains only syntactic introduction and legal
    transport. It makes no semantic validity an inference-rule premise. -/
inductive Apart : {G : List Ty} -> History N G -> {s : Ty} ->
    (allowed : List.Mem s N) -> Term G s -> {t : Ty} -> Term G t -> Prop where
  | newest {G s t} (allowed : List.Mem s N) (g : History N G) (value : Term G t) :
      Apart (.fresh s allowed g) allowed (freshTerm s) (weaken s value)
  | transport {G H s t} {g : History N G} {h : History N H}
      {allowed : List.Mem s N} {name : Term G s} {value : Term G t}
      (m : History.Map g h) : Apart g allowed name value ->
      Apart h allowed (substitute m.terms name) (substitute m.terms value)

end Lucifer.Nominal.Scoped
