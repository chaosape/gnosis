import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CaptureSubstitution

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton SharedUse
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Exchanges produced by earlier substitutions are retained. An identity
    may remain until the first non-identity input is supplied. -/
private inductive Evidence : Skeleton -> Prop where
  | identity : Evidence .id
  | assumptions (n) : Evidence (.facts n)
  | perm (r) {z} : Evidence z -> Evidence (.exchange r z)

private theorem Evidence.free {z} (ev : Evidence z) : z.active = false := by
  induction ev <;> first | rfl | assumption

private theorem Evidence.fill {z} (ev : Evidence z) (n i : Nat) :
    Evidence (consume (.facts n) z i) := by
  induction ev generalizing i with
  | identity => exact .assumptions _
  | assumptions => exact .assumptions _
  | perm r _ ih =>
    rw [consume.eq_def]
    exact .perm _ (ih _)

private theorem Evidence.focus {g a z b d} (ev : Evidence z) (p : Tree .full h g a)
    (eq : p.shape = z) (goal : Exists fun f => a = Formula.fact f) (i : Focus b g d) :
    Exists fun f => b = Formula.fact f := by
  induction ev generalizing g d with
  | identity =>
    cases p <;> try cases eq
    cases i with
    | head => exact goal
    | tail i => cases i
  | assumptions n =>
    cases p <;> try cases eq
    rename_i fs _ _
    cases i.unmap Formula.fact fs with
    | found _ same => exact .intro _ same.symm
  | perm r _ ih =>
    let .intro _ (.intro r0 (.intro t pair)) := p.stripExchange eq
    exact ih t pair.2 (r0.pullback i).selected

private theorem Evidence.member {g a z} (ev : Evidence z) (x : Candidates.Saturated h a)
    (p : Tree .full h g a) (ok : p.check = true) (eq : p.shape = z) : x.predicate p := by
  induction ev generalizing g with
  | identity =>
    cases p <;> try cases eq
    exact x.identityMember
  | assumptions => exact x.evidenceMember p eq ok
  | perm r _ ih =>
    let .intro _ (.intro r0 (.intro t pair)) := p.stripExchange eq
    rw [pair.1] at ok |-
    exact (x.exchangeMember_iff r0 t).mpr (ih t ok pair.2)

private theorem reachesEvidence {g a k} {I : Assignment h} (p : Tree .full h g a)
    (goal : Exists fun f => a = Formula.fact f) (ok : p.check = true) (ev : Evidence p.shape)
    (s : Substitutions h g k) (good : Reducible I s) (gen : GeneratorInputs s) :
    Exists fun z => (s.apply p).shape.Evaluates z /\ Evidence z := by
  induction s with
  | empty => exact .intro _ (.intro (.done ev.free) ev)
  | exchange _ perm ih =>
    let .intro z (.intro run ready) := ih good gen
    exact .intro _ (.intro (run.exchange perm.route) (.perm _ ready))
  | supply s v ih =>
    let .intro z (.intro run ready) := ih good.1 gen.1
    let .intro m (.intro step _) := run
    have ap := s.accepts (good.1.accepted s) p ok
    let .intro f fact := ready.focus _ (((s.apply p).shape_reduce m ap).trans step) goal .head
    let .intro av (.intro n free) := (I _).membersTerminate v good.2
    have eval : v.shape.Evaluates (v.reduce n).val.shape :=
      .intro n (.intro (v.shape_reduce n av).symm ((v.reduce n).val.shape_active.trans free))
    have next : Evidence (interact (v.reduce n).val.shape z) := by
      cases gen.2 n free with
      | inl id => rw [id]; exact ready
      | inr introShape =>
        rw [(introShape.2 f fact).2.2]
        exact ready.fill _ 0
    exact .intro _ (.intro ((evaluates_cut_iff eval run _).mpr (.done next.free)) next)

private theorem validEvidence {g a} (I : Assignment h) (p : Tree .full h g a)
    (goal : Exists fun f => a = Formula.fact f) (ok : p.check = true) (ev : Evidence p.shape) :
    GeneratorValid I p := by
  intro _ s good gen
  let .intro z (.intro (.intro n (.intro step _)) ready) := reachesEvidence p goal ok ev s good gen
  have ap := s.accepts (good.accepted s) p ok
  apply ((I a).reduceMember_iff (s.apply p) n ap).mp
  exact ready.member _ _ ((s.apply p).reduceAccepted n ap) (((s.apply p).shape_reduce n ap).trans step)

/-- The result candidate and all the supplier candidates are arbitrary. -/
theorem GeneratorValid.facts (I : Assignment h) {fs f} (e : FactTree h.terms fs f)
    (ok : e.check = true) : GeneratorValid I (.facts e) :=
  validEvidence I (.facts e) (.intro f rfl) ok (.assumptions _)

theorem GeneratorValid.factIdentity (I : Assignment h) (f : Equational.Fact S N G) :
    GeneratorValid I (.id : Tree .full h [.fact f] (.fact f)) :=
  validEvidence I .id (.intro f rfl) rfl .identity

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
