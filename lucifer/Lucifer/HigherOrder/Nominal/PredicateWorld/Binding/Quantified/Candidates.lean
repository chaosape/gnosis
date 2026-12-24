import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Action

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Sequent candidates range over future mixed worlds and exact linear
    contexts. This is continuation saturation for proof-existence cut
    elimination, not a claim of strong normalization for a reduction syntax. -/
abbrev Predicate (h : History S N P G) :=
  {Q : List (List (Ty S.arity))} -> {H : List (Ty S.arity)} ->
    (k : History S N Q H) -> Action h k -> Context S N Q H -> Prop

def Included (x y : Predicate h) : Prop := forall {Q H} (k : History S N Q H) m g, x k m g -> y k m g

def Natural (x : Predicate h) : Prop :=
  forall {Q R H J} {k : History S N Q H} {l : History S N R J} (m : Action h k) (n : Action k l) g,
    x k m g -> x l (m.compose n) (n.context g)

def Tests (x : Predicate h) {Q H} (k : History S N Q H) (m : Action h k)
    (d : Context S N Q H) (c : Formula S N Q H) : Prop :=
  forall {R J} (l : History S N R J) (n : Action k l) g,
    x l (m.compose n) g -> CutFree l (g ++ n.context d) (n.apply c)

theorem Tests.here {x : Predicate h} {Q H} {k : History S N Q H} {m : Action h k} {d c}
    (test : Tests x k m d c) {g} (member : x k m g) : CutFree k (g ++ d) c := by
  have result := test k (Action.identity k) g
  simp only [Action.rightIdentity, Action.contextIdentity, Action.applyIdentity] at result
  exact result member

theorem Tests.transport {x : Predicate h} {Q R H J} {k : History S N Q H} {l : History S N R J}
    {m : Action h k} {d c} (test : Tests x k m d c) (n : Action k l) :
    Tests x l (m.compose n) (n.context d) (n.apply c) := by
  intro T L v u g member
  rw [Action.associative] at member
  have result := test v (n.compose u) g member
  rw [Action.contextComposition, Action.applyComposition]
  exact result

def close (x : Predicate h) : Predicate h := fun k m g =>
  forall {R J} (l : History S N R J) (n : Action k l) d c,
    Tests x l (m.compose n) d c -> CutFree l (n.context g ++ d) c

def Closed (x : Predicate h) : Prop := Included (close x) x

theorem enter {x : Predicate h} (natural : Natural x) : Included x (close x) := by
  intro Q H k m g member R J l n d c test
  exact test.here (natural m n g member)

theorem closeNatural (x : Predicate h) : Natural (close x) := by
  intro Q R H J k l m n g member T L v u d c test
  rw [Action.contextComposition]
  apply member v (n.compose u) d c
  rwa [Action.associative] at test

theorem closeMono {x y : Predicate h} (below : Included x y) : Included (close x) (close y) := by
  intro Q H k m g member R J l n d c test
  apply member l n d c
  intro T L v u e he
  exact test v u e (below v _ e he)

theorem closeClosed (x : Predicate h) : Closed (close x) := by
  intro Q H k m g member R J l n d c test
  apply member l n d c
  intro T L v u e he
  have result := he v (Action.identity v) (u.context d) (u.apply c)
  simp only [Action.rightIdentity, Action.contextIdentity] at result
  exact result (test.transport u)

theorem closeLeast {x y : Predicate h} (closed : Closed y) (below : Included x y) : Included (close x) y :=
  fun k m g member => closed k m g (closeMono below k m g member)

/-- An arbitrary saturated predicate need not be the interpretation of a
    formula. Representation is a separate theorem about a particular label. -/
structure Saturated (h : History S N P G) where
  predicate : Predicate h
  natural : Natural predicate
  closed : Closed predicate

def Saturated.closure {h : History S N P G} (x : Predicate h) : Saturated h :=
  .mk (close x) (closeNatural x) (closeClosed x)

def intersection {I : Sort _} (x : I -> Predicate h) : Predicate h := fun k m g => forall i, x i k m g

theorem intersectionNatural {I : Sort _} {x : I -> Predicate h} (natural : forall i, Natural (x i)) :
    Natural (intersection x) := fun m n g member i => natural i m n g (member i)

theorem intersectionClosed {I : Sort _} {x : I -> Predicate h} (closed : forall i, Closed (x i)) :
    Closed (intersection x) := by
  intro Q H k m g member i
  exact closed i k m g (closeMono (fun _ _ _ value => value i) k m g member)

def Saturated.intersection {I : Sort _} (x : I -> Saturated h) : Saturated h :=
  .mk (Candidates.intersection (fun i => (x i).predicate)) (intersectionNatural (fun i => (x i).natural))
    (intersectionClosed (fun i => (x i).closed))

def proof (a : Formula S N P G) : Predicate h := fun k m g => CutFree k g (m.apply a)

theorem proofNatural (a : Formula S N P G) : Natural (proof (h := h) a) := by
  intro Q R H J k l m n g member
  have result := member.action n
  rw [Action.applyComposition] at result
  exact result

/-- Closure of the proof predicate uses only cut-free derivation substitution
    and the continuation definition. No cut theorem occurs in this proof. -/
theorem proofClosed (a : Formula S N P G) : Closed (proof (h := h) a) := by
  intro Q H k m g member
  have result := member k (Action.identity k) [] (m.apply a)
  simp only [Action.contextIdentity, Action.rightIdentity, List.append_nil] at result
  apply result
  intro R J l n d hd
  change CutFree l d ((m.compose n).apply a) at hd
  change CutFree l (d ++ []) (n.apply (m.apply a))
  rw [List.append_nil, Action.applyComposition]
  exact hd

def proofCandidate (a : Formula S N P G) : Saturated h := .mk (proof a) (proofNatural a) (proofClosed a)

structure Represents (a : Formula S N P G) (x : Saturated h) : Prop where
  identity : forall {Q H} (k : History S N Q H) (m : Action h k), x.predicate k m [m.apply a]
  reflects : Included x.predicate (proof a)

theorem proofRepresents (a : Formula S N P G) : Represents (h := h) a (proofCandidate a) :=
  .mk (fun _ _ => .id) (fun _ _ _ p => p)

/-- Representation of a nonempty intersection is inherited from every member.
    Saturation itself above requires no nonemptiness assumption. -/
theorem Represents.intersection {I : Sort _} (witness : I) {a : Formula S N P G}
    {x : I -> Saturated h} (represents : forall i, Represents a (x i)) : Represents a (Saturated.intersection x) := by
  constructor
  . intro Q H k m i
    exact (represents i).identity k m
  . intro Q H k m g member
    exact (represents witness).reflects k m g (member witness)

def reindex {Q H} {k : History S N Q H} (m : Action h k) (x : Predicate h) : Predicate k :=
  fun l n g => x l (m.compose n) g

theorem reindexNatural {Q H} {k : History S N Q H} (m : Action h k) {x : Predicate h}
    (natural : Natural x) : Natural (reindex m x) := by
  intro R T J L l v n u g member
  have result := natural (m.compose n) u g member
  rw [Action.associative] at result
  exact result

theorem reindexClosed {Q H} {k : History S N Q H} (m : Action h k) {x : Predicate h}
    (closed : Closed x) : Closed (reindex m x) := by
  intro R J l n g member
  apply closed l (m.compose n) g
  intro T L v u d c test
  apply member v u d c
  intro U V z t e he
  apply test z t e
  change x z (m.compose ((n.compose u).compose t)) e at he
  rw [Action.associative, Action.associative]
  rw [Action.associative] at he
  exact he

def Saturated.reindex {Q H} {k : History S N Q H} (m : Action h k) (x : Saturated h) : Saturated k :=
  .mk (Candidates.reindex m x.predicate) (reindexNatural m x.natural) (reindexClosed m x.closed)

theorem Represents.reindex {Q H} {k : History S N Q H} {a : Formula S N P G} {x : Saturated h}
    (represents : Represents a x) (m : Action h k) : Represents (m.apply a) (x.reindex m) := by
  constructor
  . intro R J l n
    change x.predicate l (m.compose n) [n.apply (m.apply a)]
    rw [Action.applyComposition]
    exact represents.identity l (m.compose n)
  . intro R J l n g member
    have result := represents.reflects l (m.compose n) g member
    change CutFree l g (n.apply (m.apply a))
    rw [Action.applyComposition]
    exact result

/-- Heterogeneous candidate assignments with explicit formal arguments and
    shared captures. Entries are arbitrary saturated predicates, not merely
    interpretations constructed from the object syntax. -/
abbrev Valuation {Q H} (k : History S N Q H) (R : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Inductive.Kernel.Predicate.Slot R K -> Saturated (Binding.History.arguments K k)

def RepresentsReplacement {Q H R} {k : History S N Q H} (r : Replacement S N R Q H) (x : Valuation k R) : Prop :=
  forall {K} (i : Inductive.Kernel.Predicate.Slot R K), Represents (r i) (x i)

def proofValuation {Q H R} (k : History S N Q H) (r : Replacement S N R Q H) : Valuation k R :=
  fun i => proofCandidate (r i)

theorem proofValuationRepresents {Q H R} (k : History S N Q H) (r : Replacement S N R Q H) :
    RepresentsReplacement r (proofValuation k r) := fun i => proofRepresents (r i)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
