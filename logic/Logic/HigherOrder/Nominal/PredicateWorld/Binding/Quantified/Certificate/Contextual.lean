import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SharedUse

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open SharedUse
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Candidate meanings at one history. A connective law is required only
    where a proof actually uses it. -/
abbrev Assignment (h : History S N P G) := (a : Formula S N P G) -> Candidates.Saturated h a

def Reducible (I : Assignment h) {src dst} : Substitutions h src dst -> Prop
  | .empty => True
  | .exchange prior _ => Reducible I prior
  | .supply prior p => Reducible I prior /\ (I _).predicate p

/-- The remaining substitutions quantify over open inputs and can target
    captures introduced by earlier inputs. Empty substitution tests the proof
    in its original assumption context. -/
def Valid (I : Assignment h) {src c} (q : Tree .full h src c) : Prop :=
  forall {dst} (s : Substitutions h src dst), Reducible I s -> (I c).predicate (s.apply q)

/-- Only suppliers of reusable formulas need a specified introduction shape.
    An open fact may use arbitrarily many assumptions. -/
def Generator {g a} (p : Tree .full h g a) : Prop :=
  (forall b, a = .bang b -> reusable g = true /\
    Exists fun body => p.shape = .promote (flags g) body) /\
  (forall (f : Equational.Fact S N G), a = .fact f -> reusable g = true /\
    flags g = List.replicate g.length false /\ p.shape = .facts g.length)

/-- The next cut may inspect a supplier only after it has finished.
    Identity has a separate operational shortcut. -/
def AdmissibleInput {g a} (p : Tree .full h g a) : Prop :=
  forall n, (p.reduce n).val.hasCut = false ->
    (p.reduce n).val.shape = .id \/ Generator (p.reduce n).val

def GeneratorInputs {g d} : Substitutions h g d -> Prop
  | .empty => True
  | .exchange s _ => GeneratorInputs s
  | .supply s p => GeneratorInputs s /\ AdmissibleInput p

/-- Contextual validity for substitutions whose reusable suppliers have a
    supported cut-free shape. The result candidate and its tests are arbitrary. -/
def GeneratorValid (I : Assignment h) {g c} (p : Tree .full h g c) : Prop :=
  forall {d} (s : Substitutions h g d), Reducible I s -> GeneratorInputs s -> (I c).predicate (s.apply p)

theorem Valid.generatorValid {I : Assignment h} {g c} {p : Tree .full h g c} (v : Valid I p) :
    GeneratorValid I p := by intro _ s good _; exact v s good

theorem Generator.admissible {g a} {p : Tree .full h g a} (gen : Generator p) (free : p.hasCut = false) :
    AdmissibleInput p := by
  intro n _
  rw [p.reduceCutFree n free]
  exact .inr gen

def chain {g d e} (u : Substitutions h g d) : Substitutions h d e -> Substitutions h g e
  | .empty => u
  | .exchange tail r => .exchange (chain u tail) r
  | .supply tail p => .supply (chain u tail) p

theorem chain_apply {g d e c} (u : Substitutions h g d) (v : Substitutions h d e)
    (q : Tree .full h g c) : (chain u v).apply q = v.apply (u.apply q) := by
  induction v with
  | empty => rfl
  | exchange tail r ih => exact congrArg (Tree.exchange r) ih
  | supply tail p ih => exact congrArg (Tree.cut p) ih

theorem chain_good (I : Assignment h) {g d e} (u : Substitutions h g d)
    (v : Substitutions h d e) (hu : Reducible I u) (hv : Reducible I v) : Reducible I (chain u v) := by
  induction v with
  | empty => exact hu
  | exchange tail r ih => exact ih hv
  | supply tail p ih => exact .intro (ih hv.1) hv.2

theorem GeneratorInputs.chain {g d e} {u : Substitutions h g d} {v : Substitutions h d e}
    (hu : GeneratorInputs u) (hv : GeneratorInputs v) : GeneratorInputs (Contextual.chain u v) := by
  induction v with
  | empty => exact hu
  | exchange _ _ ih => exact ih hv
  | supply _ _ ih => exact .intro (ih hv.1) hv.2

theorem GeneratorValid.apply {I : Assignment h} {g d c} {q : Tree .full h g c} (ih : GeneratorValid I q)
    (u : Substitutions h g d) (hu : Reducible I u) (gen : GeneratorInputs u) : GeneratorValid I (u.apply q) := by
  intro e v hv gv
  rw [<- chain_apply]
  exact ih (chain u v) (chain_good I u v hu hv) (gen.chain gv)

/-- In an empty context an exchange is the only possible schedule step. -/
theorem valid_emptyContext (I : Assignment h) {a} (p : Tree .full h [] a) (m : (I a).predicate p) :
    Valid I p := by
  have empty {d} (s : Substitutions h [] d) : d = [] /\ (I a).predicate (s.apply p) := by
    induction s with
    | empty => exact .intro rfl m
    | exchange _ r ih =>
      have len := r.sound.length_eq
      rw [ih.1] at len
      exact .intro (List.length_eq_zero_iff.mp len.symm) (((I a).exchangeMember_iff r _).mpr ih.2)
    | supply _ _ ih => cases ih.1
  intro _ s _
  exact (empty s).2

theorem valid_apply (I : Assignment h) {g d c} (q : Tree .full h g c) (ih : Valid I q)
    (u : Substitutions h g d) (hu : Reducible I u) : Valid I (u.apply q) := by
  intro e v hv
  rw [<- chain_apply]
  exact ih (chain u v) (chain_good I u v hu hv)

theorem cut (I : Assignment h) {a c d g} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (ip : Valid I p) (iq : Valid I q) : Valid I (.cut p q) :=
  valid_apply I q iq (.supply .empty p) (.intro trivial (ip .empty trivial))

theorem validTwice (I : Assignment h) {a c d g k} (q : Tree .full h (a :: a :: d) c)
    (ih : Valid I q) (p : Tree .full h g a) (r : Tree .full h k a)
    (hp : (I a).predicate p) (hr : (I a).predicate r) : Valid I (twoUseInteraction p r q) :=
  valid_apply I q ih (.supply (.exchange (.supply .empty r) (Permutation.pullFront a k d)) p)
    (.intro (.intro trivial hr) hp)

theorem contractionTest (I : Assignment h) {a c d}
    (box : I (.bang a) = Candidates.exponential (I a))
    (q : Tree .full h (.bang a :: .bang a :: d) c) (ih : Valid I q) :
    Candidates.Tests (Candidates.exponential (I a)).predicate (.contract q) := by
  apply (SplitUse.contractTest_iff (I a) q).mpr
  refine .intro ((I c).membersTerminate _ (ih .empty trivial)) ?_
  intro g p legal hp
  have mem : (I (.bang a)).predicate (.promote p) := by
    rw [box]
    exact Candidates.exponentialIntro _ p legal hp
  exact ((I c).membersTerminate _ (validTwice I q ih _ _ mem mem .empty trivial)).2

theorem Reducible.accepted {I : Assignment h} {g k} (s : Substitutions h g k)
    (ok : Reducible I s) : s.Accepted := by
  induction s with
  | empty => trivial
  | exchange _ _ ih => exact ih ok
  | supply _ p ih => exact .intro (ih ok.1) ((I _).membersTerminate p ok.2).1

theorem GeneratorValid.conjunction {I : Assignment h} {g a b} {p : Tree .full h g a} {q : Tree .full h g b}
    (left : GeneratorValid I p) (right : GeneratorValid I q) (law : I (.conj a b) = Candidates.conjunction (I a) (I b)) :
    GeneratorValid I (.withR p q) := by
  intro _ s good gen
  rw [law]
  exact s.withMember (Reducible.accepted s good) _ _ p q ((I a).membersTerminate _ (left .empty trivial trivial)).1
    ((I b).membersTerminate _ (right .empty trivial trivial)).1 (left s good gen) (right s good gen)

/-- Pending substitutions preserve all final shapes of the hole. Supplies
    can be active, use captures, and test the result of earlier substitutions. -/
theorem substituteResults {g k c} (s : Substitutions h g k) {p q : Tree .full h g c}
    (eq : Skeleton.SameResults p.shape q.shape) :
    Skeleton.SameResults (s.apply p).shape (s.apply q).shape := by
  induction s with
  | empty => exact eq
  | exchange prior perm ih =>
    have ex : Skeleton.SweepWrapper (Skeleton.exchange perm.route) := .mk (fun _ => rfl) (fun _ => rfl)
    exact ex.congr ih
  | supply _ _ ih => exact Skeleton.SameResults.cut (fun _ => Iff.rfl) ih

theorem valid_iff_of_results (I : Assignment h) {g c} (p q : Tree .full h g c)
    (ap : p.check = true) (aq : q.check = true) (same : Skeleton.SameResults p.shape q.shape) :
    Valid I p <-> Valid I q := by
  have obs {k} (s : Substitutions h g k) (ok : Reducible I s) :=
    (I c).sameResultsMember_iff (s.apply p) (s.apply q) (s.accepts (ok.accepted s) p ap)
      (s.accepts (ok.accepted s) q aq) (substituteResults s same)
  exact .intro (fun v _ s ok => (obs s ok).mp (v s ok)) (fun v _ s ok => (obs s ok).mpr (v s ok))

theorem GeneratorValid.of_results {I : Assignment h} {g c} {p q : Tree .full h g c}
    (v : GeneratorValid I p) (aq : q.check = true) (same : Skeleton.SameResults p.shape q.shape) :
    GeneratorValid I q := by
  intro k s ok gen
  have ap := ((I c).membersTerminate _ (v .empty trivial trivial)).1
  exact ((I c).sameResultsMember_iff (s.apply p) (s.apply q) (s.accepts (ok.accepted s) p ap)
    (s.accepts (ok.accepted s) q aq) (substituteResults s same)).mp (v s ok gen)

/-- Root cut expansion under any remaining open assumption substitutions
    and any result test. The two input copies retain their entire shared
    capture context until the explicit structural contractions merge it. -/
theorem contractionObserved {g d k e a c b} (p : Tree .full h g a)
    (q : Tree .full h (.bang a :: .bang a :: d) c) (legal : reusable g = true)
    (s : Substitutions h (g ++ d) k) (observer : Tree .full h (c :: e) b) :
    Skeleton.SameResults (Tree.cut (s.apply (.cut (.promote p) (.contract q))) observer).shape
      (Tree.cut (s.apply (Tree.contractReusable g legal (twoUseInteraction (.promote p) (.promote p) q)).tree)
        observer).shape :=
  (substituteResults s (SplitUse.contractResults p q legal)).cut (fun _ => Iff.rfl)

theorem validContract_iff (I : Assignment h) {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (.bang a :: .bang a :: d) c) (legal : reusable g = true)
    (ap : p.check = true) (aq : q.check = true) :
    Valid I (.cut (.promote p) (.contract q)) <->
      Valid I (Tree.contractReusable g legal (twoUseInteraction (.promote p) (.promote p) q)).tree := by
  apply valid_iff_of_results
  . simp [Tree.check, fullMode, legal, ap, aq]
  . apply Tree.contractReusableAccepted
    simp [twoUseInteraction, Tree.check, fullMode, legal, ap, aq]
  exact SplitUse.contractResults p q legal

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
