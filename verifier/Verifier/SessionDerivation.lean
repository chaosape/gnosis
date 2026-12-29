import Verifier.SessionEvidence

/-! Construct a finite R proof from a protocol derivation. Combining
premises concatenates only lists of independently justified ground tests. -/
namespace Gnosis.Verifier.Stream.Copy.Protocol
open Logic.Reasoning Logic.Reasoning.BinderTrial
open Logic.Reasoning.Higher Higher.Subst
open Higher.Horn (dataTy Code encode read)

private theorem atom {n t} (ok : Allowed n t) : Supported (.rel n (encode t)) := by
  refine .intro [.rel n (encode t)] (.intro ?_ (.hyp _ (.head _)))
  intro _ mem
  cases mem with
  | head => exact .intro n (.intro t (.intro rfl ok))
  | tail _ m => cases m

private theorem combine {A B} (h : Supported A) (k : Supported B) : Supported (.conj A B) := by
  let .intro H (.intro ha pa) := h
  let .intro K (.intro hb pb) := k
  refine .intro (H ++ K) (.intro ?_ (.pair _ _
    (Inclusion.transport pa (fun m => List.mem_append_left _ m))
    (Inclusion.transport pb (fun m => List.mem_append_right _ m))))
  intro A mem
  exact (List.mem_append.mp mem).elim (ha A) (hb A)

private def filled {V} (b : Higher.Body slots V) (f : Higher.Subst V []) :=
  (b.fill (point .least block)).sub f

private theorem witness {V} (b : Higher.Body slots (dataTy :: V))
    (f : Higher.Subst V []) (t : Code []) (h : Supported (filled b (push t f))) :
    Supported (filled (.ex dataTy b) f) := by
  let .intro H (.intro valid proof) := h
  refine .intro H (.intro valid (.exI _ _ t ?_))
  change Higher.Derives .free H
    (Higher.Formula.openAt t ((b.fill (point .least block)).sub (lift dataTy f)))
  unfold Higher.Formula.openAt
  rw [Higher.Formula.sub_comp]
  have eq : Assignment.comp (inst t) (lift dataTy f) = push t f := by
    rw [show inst t = push t (Assignment.identity []) by funext s i; cases i <;> rfl, push_lift]
    congr 1
    funext s i
    exact image_id _
  rw [eq]
  exact proof

private def Intro (a : Node) (r : Rule) :=
  Supported (filled r.body (push (encode a.code) empty))

variable {a b c : Node} {flag : Bool}

private theorem Intro.left {r s} (h : Intro a r) : Intro a (.either r s) := by
  let .intro H (.intro valid proof) := h
  exact .intro H (.intro valid (.inl _ _ proof))

private theorem Intro.right {r s} (h : Intro a s) : Intro a (.either r s) := by
  let .intro H (.intro valid proof) := h
  exact .intro H (.intro valid (.inr _ _ proof))

private theorem Intro.fold (h : Intro a (rules a.layer)) : Proves a := by
  have guard : Allowed (kindId a.layer) a.code :=
    show Observes (fun b => a.layer.ctorIdx = b.layer.ctorIdx) a.code from
      .intro a (.intro rfl rfl)
  let .intro H (.intro valid proof) := combine (atom guard) h
  refine .intro H (.intro valid (.fold _ _ _ _ ?_))
  rw [get]
  exact proof

private theorem base (e : Base flag a) : Intro a (.base flag) := by
  have ok : Allowed (baseId flag) a.code := by
    cases flag <;> exact Exists.intro a (And.intro rfl e)
  exact atom ok

private theorem unary (e : Next flag a b) (h : Proves b) :
    Intro a (.next flag b.layer) := by
  have ok : Allowed (nextId flag) (.pair a.code b.code) := by
    cases flag <;> exact Exists.intro a (Exists.intro b (And.intro rfl e))
  unfold Intro
  rw [Rule.body]
  apply witness _ _ (encode b.code)
  exact combine (atom ok) h

private theorem binary (e : Join a b c) (h : Proves b) (k : Proves c) :
    Intro a (.join b.layer c.layer) := by
  have ok : Allowed 4 (.pair a.code (.pair b.code c.code)) :=
    Exists.intro a (Exists.intro b (Exists.intro c (And.intro rfl e)))
  unfold Intro
  rw [Rule.body]
  apply witness _ _ (encode b.code)
  apply witness _ _ (encode c.code)
  exact combine (atom ok) (combine h k)

theorem Base.proves (e : Base flag a) : Proves a := by
  have step := base e
  apply Intro.fold
  cases e with
  | done | eof | doneInputs => exact .left step
  | stop => exact .right (.left step)

theorem Next.proves (e : Next flag a b) (h : Proves b) : Proves a := by
  have step := unary e h
  apply Intro.fold
  cases e with
  | step | closeError => exact .right (.right step)
  | error | missing | stop => exact .right (.left step)
  | abort => exact .right (.right (.left step))
  | stdin | file | noMemory => exact .left step
  | initial | files => exact .right step

theorem Join.proves (e : Join a b c) (h : Proves b) (k : Proves c) : Proves a := by
  have step := binary e h k
  apply Intro.fold
  cases e with
  | more => exact .right (.right (.right step))
  | next => exact .right (.right step)

end Gnosis.Verifier.Stream.Copy.Protocol

namespace Gnosis.Verifier.Stream.Copy

open Protocol
variable {off cap i n : Nat} {idx fd : Int32} {cs tail : Calls} {r : Result}
  {bs out pending : Data}

theorem Drain.proves (h : Drain off bs cs tail out pending) :
    Proves (.drain off bs cs tail out pending) := by
  induction h with
  | done => exact (Base.done _ _).proves
  | stop pos bad => exact (Base.stop pos bad).proves
  | step pos le _ ih => exact (Next.step pos le).proves ih

private theorem start : Proves origin := (Base.done 0 []).proves

theorem Reads.proves (h : Reads cap idx fd cs tail r) :
    Proves (.reads cap idx fd cs tail r) := by
  induction h with
  | eof => exact (Base.eof _ _ _ _).proves
  | error => exact (Next.error _ _ _ _).proves start
  | abort pos le ne d => exact (Next.abort pos le ne).proves d.proves
  | more pos le d _ ih => exact (Join.more pos le).proves d.proves ih

theorem Input.proves (h : Input cap i cs tail r) : Proves (.input cap i cs tail r) := by
  cases h with
  | stdin reads => exact Next.stdin.proves reads.proves
  | missing _ pos => exact (Next.missing _ pos).proves start
  | file pos ok reads => exact (Next.file pos ok).proves reads.proves
  | closeError pos ok reads => exact (Next.closeError pos ok).proves reads.proves

theorem Inputs.proves (h : Inputs cap i n cs tail r) : Proves (.inputs cap i n cs tail r) := by
  induction h with
  | done => exact (Base.doneInputs _ _ _).proves
  | stop input bad => exact (Next.stop bad).proves input.proves
  | next input keep _ ih => exact (Join.next keep).proves input.proves ih

theorem Session.proves (h : Session cap n cs r) : Proves (.session cap n cs r) := by
  cases h with
  | noMemory => exact (Next.noMemory _ _).proves start
  | stdin z inputs => exact (Next.initial z).proves inputs.proves
  | files pos inputs => exact (Next.files pos).proves inputs.proves

theorem Protocol.proves_iff (a : Node) : Proves a <-> a.claim := by
  refine .intro Proves.claim ?_
  cases a with
  | drain => exact Drain.proves
  | reads => exact Reads.proves
  | input => exact Input.proves
  | inputs => exact Inputs.proves
  | session => exact Session.proves

/-- The domain includes all binary trees. A wrong slot or malformed
tree cannot acquire a supported derivation. -/
theorem Protocol.ground_iff (l : Layer) (t : Logic.Reasoning.BinderTrial.Bits) :
    Supported (query l (Logic.Reasoning.Higher.Horn.encode t)) <->
      exists a : Node, t = a.code /\ a.layer = l /\ a.claim := by
  constructor
  . intro h
    simpa only [Logic.Reasoning.Higher.Horn.read_encode] using h.reflect
  . intro h
    let .intro a (.intro eq (.intro kind claim)) := h
    rw [eq, <- kind]
    exact (proves_iff a).mpr claim

theorem Session.iff_proves : Session cap n cs r <-> Proves (.session cap n cs r) :=
  .intro Session.proves Proves.claim

end Gnosis.Verifier.Stream.Copy
