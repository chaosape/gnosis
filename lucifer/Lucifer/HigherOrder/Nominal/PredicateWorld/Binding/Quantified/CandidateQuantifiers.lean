import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateReindex

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Quantifier witnesses can contain arbitrary represented candidates. Transport
    is explicit because a witness may capture the current mixed world. -/
structure Indices (S : Signature) (N : List (Ty S.arity)) where
  type : {P G : _} -> History S N P G -> Type
  map : {P Q G H : _} -> {h : History S N P G} -> {k : History S N Q H} ->
    Action h k -> type h -> type k

/-- A body family commutes with transport of both the world and the witness.
    This is an equation about interpretations, not a cut-admissibility law. -/
structure Family (i : Indices S N) (h : History S N P G) where
  body : {Q H : _} -> (k : History S N Q H) -> Action h k -> i.type k -> Saturated k
  transport : forall {Q R H J} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) w,
    body l (m.compose n) (i.map n w) = (body k m w).reindex n

def every {i : Indices S N} (f : Family i h) : Predicate h := fun k m g =>
  forall {R J} (l : History S N R J) (n : Action k l) w,
    (f.body l (m.compose n) w).predicate l (Action.identity l) (n.context g)

def some {i : Indices S N} (f : Family i h) : Predicate h := fun k m g =>
  exists w, (f.body k m w).predicate k (Action.identity k) g

theorem everyNatural {i : Indices S N} (f : Family i h) : Natural (every f) := by
  intro Q R H J k l m n g member T L v u w
  rw [Action.contextComposition, Action.associative]
  exact member v (n.compose u) w

theorem someNatural {i : Indices S N} (f : Family i h) : Natural (some f) := by
  intro Q R H J k l m n g member
  let .intro w hw := member
  refine .intro (i.map n w) ?_
  rw [f.transport]
  change (f.body k m w).predicate l (n.compose (Action.identity l)) (n.context g)
  rw [Action.rightIdentity]
  have result := (f.body k m w).natural (Action.identity k) n g hw
  rwa [Action.leftIdentity] at result

theorem everyHere {i : Indices S N} {f : Family i h} {Q H} {k : History S N Q H}
    {m : Action h k} {g} (member : every f k m g) (w : i.type k) :
    (f.body k m w).predicate k (Action.identity k) g := by
  have result := member k (Action.identity k) w
  simpa only [Action.rightIdentity, Action.contextIdentity] using result

theorem everyClosed {i : Indices S N} (f : Family i h) : Closed (every f) := by
  intro Q H k m g member R J l n w
  apply (f.body l (m.compose n) w).closed
  intro T L v u d c test
  rw [Action.contextComposition]
  apply member v (n.compose u) d c
  intro U V z t e he
  have inst :=  everyHere he (i.map (u.compose t) w)
  rw [<- Action.associative m n u, Action.associative (m.compose n) u t, f.transport] at inst
  apply test z t e
  change (f.body l (m.compose n) w).predicate z (((Action.identity l).compose u).compose t) e
  simpa only [Saturated.reindex, Candidates.reindex, Action.rightIdentity, Action.leftIdentity] using inst

def Family.universal {i : Indices S N} (f : Family i h) : Saturated h :=
  .mk (every f) (everyNatural f) (everyClosed f)

def Family.existential {i : Indices S N} (f : Family i h) : Saturated h := Saturated.closure (some f)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
