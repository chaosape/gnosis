import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/- All four quantified and generic connectives use the same construction as
   the existing connective candidates. A seed is an introduction whose
   active premise already belongs to the candidate of its instantiated
   body. Saturation is then the exact biorthogonal closure. -/

inductive UniversalSeed {s} {a : Formula S N P (s :: G)}
    (x : Saturated (.ordinary s h) a) :
    {g : Context S N P G} -> Tree .full h g (.all s a) -> Prop where
  | intro {g} (p : Tree .full (.ordinary s h) (weakenTerm s g) a) :
      x.predicate p -> UniversalSeed x (.allR p)

theorem universalSeedTerminates {s} {a : Formula S N P (s :: G)}
    (x : Saturated (.ordinary s h) a) : AllTerminate (UniversalSeed x) := by
  intro g p member
  cases member with
  | intro p hp =>
    have checkedRun := x.membersTerminate p hp
    exact .intro checkedRun.1 (UnarySweep.allR.terminates p checkedRun.2)

def universal {s} {a : Formula S N P (s :: G)}
    (x : Saturated (.ordinary s h) a) : Saturated h (.all s a) :=
  .closure (UniversalSeed x) (universalSeedTerminates x)

theorem universalIntro {s g} {a : Formula S N P (s :: G)}
    (x : Saturated (.ordinary s h) a)
    (p : Tree .full (.ordinary s h) (weakenTerm s g) a) (member : x.predicate p) :
    (universal x).predicate (.allR p) :=
  enter (universalSeedTerminates x) _ (.intro p member)

inductive ExistentialSeed {s} {a : Formula S N P (s :: G)}
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t)) :
    {g : Context S N P G} -> Tree .full h g (.ex s a) -> Prop where
  | intro {g} (t : Term S G s) (p : Tree .full h g (a.instantiateTerm t)) :
      (x t).predicate p -> ExistentialSeed x (.exR t p)

theorem existentialSeedTerminates {s} {a : Formula S N P (s :: G)}
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t)) :
    AllTerminate (ExistentialSeed x) := by
  intro g p member
  cases member with
  | intro t p hp =>
    have checkedRun := (x t).membersTerminate p hp
    exact .intro checkedRun.1 (UnarySweep.exR t |>.terminates p checkedRun.2)

def existential {s} {a : Formula S N P (s :: G)}
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t)) :
    Saturated h (.ex s a) :=
  .closure (ExistentialSeed x) (existentialSeedTerminates x)

theorem existentialIntro {s g} {a : Formula S N P (s :: G)}
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t))
    (t : Term S G s) (p : Tree .full h g (a.instantiateTerm t))
    (member : (x t).predicate p) :
    (existential x).predicate (.exR t p) :=
  enter (existentialSeedTerminates x) _ (.intro t p member)

inductive UniversalPredicateSeed {K} {a : Formula S N (K :: P) G}
    (x : Saturated (.predicate K h) a) :
    {g : Context S N P G} -> Tree .full h g (.allPred K a) -> Prop where
  | intro {g} (p : Tree .full (.predicate K h) (weakenPredicate K g) a) :
      x.predicate p -> UniversalPredicateSeed x (.allPredR p)

theorem universalPredicateSeedTerminates {K}
    {a : Formula S N (K :: P) G} (x : Saturated (.predicate K h) a) :
    AllTerminate (UniversalPredicateSeed x) := by
  intro g p member
  cases member with
  | intro p hp =>
    have checkedRun := x.membersTerminate p hp
    exact .intro checkedRun.1 (UnarySweep.allPredR.terminates p checkedRun.2)

def universalPredicate {K} {a : Formula S N (K :: P) G}
    (x : Saturated (.predicate K h) a) : Saturated h (.allPred K a) :=
  .closure (UniversalPredicateSeed x) (universalPredicateSeedTerminates x)

theorem universalPredicateIntro {K g} {a : Formula S N (K :: P) G}
    (x : Saturated (.predicate K h) a)
    (p : Tree .full (.predicate K h) (weakenPredicate K g) a)
    (member : x.predicate p) :
    (universalPredicate x).predicate (.allPredR p) :=
  enter (universalPredicateSeedTerminates x) _ (.intro p member)

inductive ExistentialPredicateSeed {K} {a : Formula S N (K :: P) G}
    {I : Type} (value : I -> Formula S N P (K ++ G))
    (x : (i : I) -> Saturated h (a.instantiatePredicate (value i))) :
    {g : Context S N P G} -> Tree .full h g (.exPred K a) -> Prop where
  | intro {g} (i : I) (p : Tree .full h g (a.instantiatePredicate (value i))) :
      (x i).predicate p -> ExistentialPredicateSeed value x (.exPredR (value i) p)

theorem existentialPredicateSeedTerminates {K}
    {a : Formula S N (K :: P) G} {I : Type}
    (value : I -> Formula S N P (K ++ G))
    (x : (i : I) -> Saturated h (a.instantiatePredicate (value i))) :
    AllTerminate (ExistentialPredicateSeed value x) := by
  intro g p member
  cases member with
  | intro i p hp =>
    have checkedRun := (x i).membersTerminate p hp
    exact .intro checkedRun.1 (UnarySweep.exPredR (value i) |>.terminates p checkedRun.2)

def existentialPredicate {K} {a : Formula S N (K :: P) G} {I : Type}
    (value : I -> Formula S N P (K ++ G))
    (x : (i : I) -> Saturated h (a.instantiatePredicate (value i))) :
    Saturated h (.exPred K a) :=
  .closure (ExistentialPredicateSeed value x)
    (existentialPredicateSeedTerminates value x)

theorem existentialPredicateIntro {K g} {a : Formula S N (K :: P) G} {I : Type}
    (value : I -> Formula S N P (K ++ G))
    (x : (i : I) -> Saturated h (a.instantiatePredicate (value i)))
    (i : I) (p : Tree .full h g (a.instantiatePredicate (value i)))
    (member : (x i).predicate p) :
    (existentialPredicate value x).predicate (.exPredR (value i) p) :=
  enter (existentialPredicateSeedTerminates value x) _ (.intro i p member)

inductive BlockSeed {s} {allowed : List.Mem s N}
    {a : Formula S N P (s :: G)} (x : Saturated (.fresh s allowed h) a) :
    {g : Context S N P G} -> Tree .full h g (.nabla s allowed a) -> Prop where
  | intro {bodies g} (p : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a) :
      x.predicate p -> BlockSeed x (.blockR p)

theorem blockSeedTerminates {s} {allowed : List.Mem s N}
    {a : Formula S N P (s :: G)} (x : Saturated (.fresh s allowed h) a) :
    AllTerminate (BlockSeed x) := by
  intro g p member
  cases member with
  | intro p hp =>
    have checkedRun := x.membersTerminate p hp
    exact .intro checkedRun.1 (UnarySweep.blockR allowed |>.terminates p checkedRun.2)

def block {s} {allowed : List.Mem s N} {a : Formula S N P (s :: G)}
    (x : Saturated (.fresh s allowed h) a) : Saturated h (.nabla s allowed a) :=
  .closure (BlockSeed x) (blockSeedTerminates x)

theorem blockIntro {s allowed bodies g} {a : Formula S N P (s :: G)}
    (x : Saturated (.fresh s allowed h) a)
    (p : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (member : x.predicate p) :
    (block x).predicate (.blockR p) :=
  enter (blockSeedTerminates x) _ (.intro p member)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
