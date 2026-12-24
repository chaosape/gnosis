import Lucifer.HigherOrder.Substitution

namespace Lucifer.HigherOrder.Nominal.Scoped

/-- One declaration order is shared by the whole linear sequent. -/
inductive History (S : Signature) (N : List (Ty S.arity)) : List (Ty S.arity) -> Type where
  | empty : History S N []
  | ordinary {G} (s : Ty S.arity) : History S N G -> History S N (s :: G)
  | fresh {G} (s : Ty S.arity) (allowed : List.Mem s N) : History S N G -> History S N (s :: G)

namespace History
variable {S : Signature} {N : List (Ty S.arity)}

def assign {G H s} (t : Term S H s) (sigma : Substitution S G H) : Substitution S (s :: G) H :=
  fun v => match v with
  | .here => t
  | .there w => sigma w

inductive Map : {G H : List (Ty S.arity)} -> History S N G -> History S N H -> Type where
  | id {G} (g : History S N G) : Map g g
  | assignVar {G H s} {g : History S N G} {h : History S N H} (t : Term S H s) :
      Map g h -> Map (.ordinary s g) h
  | dropOrdinary {G} (s : Ty S.arity) (g : History S N G) : Map g (.ordinary s g)
  | dropFresh {G} (s : Ty S.arity) (allowed : List.Mem s N) (g : History S N G) : Map g (.fresh s allowed g)
  | liftOrdinary {G H} {g : History S N G} {h : History S N H} (s : Ty S.arity) :
      Map g h -> Map (.ordinary s g) (.ordinary s h)
  | liftFresh {G H} {g : History S N G} {h : History S N H} (s : Ty S.arity) (allowed : List.Mem s N) :
      Map g h -> Map (.fresh s allowed g) (.fresh s allowed h)
  | comp {G H K} {g : History S N G} {h : History S N H} {k : History S N K} :
      Map g h -> Map h k -> Map g k

def Map.terms {G H} {g : History S N G} {h : History S N H} : Map g h -> Substitution S G H
  | .id _ => Term.var
  | .assignVar t m => assign t m.terms
  | .dropOrdinary _ _ => fun v => .var (.there v)
  | .dropFresh _ _ _ => fun v => .var (.there v)
  | .liftOrdinary s m => Substitution.lift s m.terms
  | .liftFresh s _ m => Substitution.lift s m.terms
  | .comp m n => fun v => subst n.terms (m.terms v)

def instantiate {G s} (g : History S N G) (t : Term S G s) : Map (.ordinary s g) g :=
  .assignVar t (.id g)

theorem instantiateTerms {G s} (g : History S N G) (t : Term S G s) :
    ((instantiate g t).terms : Substitution S (s :: G) G) = (fun {_} v => Substitution.single t v) := by
  funext A v
  cases v <;> rfl

end History

variable {S : Signature} {N : List (Ty S.arity)}

/-- Freshness is generated syntactically and transported by legal history
    substitutions. Values here may be lambda abstractions or applications. -/
inductive Apart : {G : List (Ty S.arity)} -> History S N G -> {s : Ty S.arity} ->
    (allowed : List.Mem s N) -> Term S G s -> {t : Ty S.arity} -> Term S G t -> Prop where
  | newest {G s t} (allowed : List.Mem s N) (g : History S N G) (value : Term S G t) :
      Apart (.fresh s allowed g) allowed (.var .here) (weaken s value)
  | transport {G H s t} {g : History S N G} {h : History S N H}
      {allowed : List.Mem s N} {name : Term S G s} {value : Term S G t}
      (m : History.Map g h) : Apart g allowed name value ->
      Apart h allowed (subst m.terms name) (subst m.terms value)

end Lucifer.HigherOrder.Nominal.Scoped
