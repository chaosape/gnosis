import Verifier.SessionCode
import Verifier.LocalEvidence

/-! Sound use of local premises. The invariant symbol is interpreted
afresh for each property. No allowed premise can assert that property,
the fixed point or even the result of a single recursive call. -/
namespace Gnosis.Verifier.Stream.Copy.Protocol
open Logic.Reasoning Logic.Reasoning.BinderTrial
open Logic.Reasoning.Higher Higher.Subst
open Higher.Horn (dataTy Code encode read)

def Observes (P : Node -> Prop) (t : Bits) := exists a, t = a.code /\ P a

def Test (P : Node -> Prop) : Nat -> Bits -> Prop
  | 0, t => Observes (Base false) t
  | 1, t => Observes (Base true) t
  | 2, t => exists a b, t = .pair a.code b.code /\ Next false a b
  | 3, t => exists a b, t = .pair a.code b.code /\ Next true a b
  | 4, t => exists a b c, t = .pair a.code (.pair b.code c.code) /\ Join a b c
  | 5, t => Observes P t
  | n+6, t => Observes (fun a => n = a.layer.ctorIdx) t

def Allowed (n : Nat) (t : Bits) := Test (fun _ => False) n t

theorem noInvariant (t : Bits) : Not (Allowed 5 t) := by
  intro h
  let .intro _ (.intro _ bad) := h
  exact bad

theorem Allowed.test {n t} (h : Allowed n t) (P : Node -> Prop) : Test P n t := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+6 => exact h
  | 5 => exact False.elim (noInvariant _ h)

def Valid (H : Higher.Context []) :=
  forall A, List.Mem A H -> exists n t, A = .rel n (encode t) /\ Allowed n t

def Supported (A : Higher.Formula []) :=
  exists H, Valid H /\ Higher.Derives .free H A

def Proves (a : Node) := Supported (query a.layer (encode a.code))

/-- Reserve exactly 0 through 10 for the protocol. Extra symbols
cannot supply any layer, constructor edge or observation invariant. -/
def extend (P : Node -> Prop) (extra : LocalEvidence.Facts) : LocalEvidence.Facts :=
  fun n => if n < 11 then Test P n else extra n

def withFacts (extra : LocalEvidence.Facts) := extend (fun _ => False) extra

theorem Allowed.extendTo {n t} (h : Allowed n t) (extra : LocalEvidence.Facts) :
    withFacts extra n t := by
  have bound : n < 11 := by
    by_cases bad : n < 11
    . exact bad
    have eq : n = n - 6 + 6 := by omega
    rw [eq] at h
    let .intro a (.intro _ kind) := h
    have small : a.layer.ctorIdx < 5 := by cases a.layer <;> decide
    omega
  simp only [withFacts, extend, ite_eq_left bound]
  exact h

theorem withFacts.test {extra n t} (h : withFacts extra n t) (P : Node -> Prop) :
    extend P extra n t := by
  unfold withFacts extend at h
  unfold extend
  split at h <;> split <;> first | assumption | contradiction | exact Allowed.test h P

private def model (P : Node -> Prop) := LocalEvidence.model (Test P)

private theorem satisfies {H} (h : Valid H) (P : Node -> Prop) :
    Higher.Satisfies (model P) () empty H := by
  intro A mem
  let .intro n (.intro t (.intro eq ok)) := h A mem
  rw [eq]
  change Test P n (read (image empty (encode t)))
  rw [Horn.image_encode, Horn.read_encode]
  exact ok.test P

/-- Local assumptions can be satisfied together. A supported proof
can therefore be used to reflect an independent API query. -/
theorem Supported.realize {A : Higher.Formula []} (h : Supported A) :
    exists M : Higher.Model [], exists w, Higher.Forces M w empty A := by
  let .intro H (.intro valid proof) := h
  exact .intro (model (fun _ => False)) (.intro ()
    (proof.soundness _ _ _ (satisfies valid _)))

private theorem recover {P a} (h : Observes P a.code) : P a := by
  let .intro b (.intro eq ok) := h
  rwa [code_injective eq]

def invariant : Predicate := .rel 5 x

theorem closedLaws {P : Node -> Prop} (c : Stable P) (extra : LocalEvidence.Facts) :
    Higher.Forces (LocalEvidence.model (extend P extra)) () empty (laws invariant) := by
  intro _ _ t
  refine And.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
  . intro _ _ h
    change Observes (Base false) (read t) at h
    let .intro a (.intro eq e) := h
    exact show Observes P (read t) from .intro a (.intro eq (c.empty e))
  . intro _ _ h
    change Observes (Base true) (read t) at h
    let .intro a (.intro eq e) := h
    exact show Observes P (read t) from .intro a (.intro eq (c.blocked e))
  . intro _ _ h
    change exists y : Code [], Test P 2 (.pair (read t) (read y)) /\ Observes P (read y) at h
    let .intro y (.intro edge sub) := h
    let .intro a (.intro b (.intro eq e)) := edge
    have parts := Bits.pair.inj eq
    rw [parts.2] at sub
    exact show Observes P (read t) from .intro a (.intro parts.1 (c.emit e (recover sub)))
  . intro _ _ h
    change exists y : Code [], Test P 3 (.pair (read t) (read y)) /\ Observes P (read y) at h
    let .intro y (.intro edge sub) := h
    let .intro a (.intro b (.intro eq e)) := edge
    have parts := Bits.pair.inj eq
    rw [parts.2] at sub
    exact show Observes P (read t) from .intro a (.intro parts.1 (c.fault e (recover sub)))
  . intro _ _ h
    change exists y z : Code [], Test P 4 (.pair (read t) (.pair (read y) (read z))) /\
      Observes P (read y) /\ Observes P (read z) at h
    let .intro y (.intro z (.intro edge (.intro l r))) := h
    let .intro a (.intro b (.intro d (.intro eq e))) := edge
    have parts := Bits.pair.inj eq
    have pair := Bits.pair.inj parts.2
    rw [pair.1] at l
    rw [pair.2] at r
    exact show Observes P (read t) from
      .intro a (.intro parts.1 (c.join e (recover l) (recover r)))

/-- Specialize the induction theorem and apply the session proof in R.
Only the closure conditions remain as an implication premise. -/
theorem specializeAt {l : Layer} {t : Code []} {H : Higher.Context []}
    (proof : Higher.Derives .free H (query l t)) (I : Predicate) :
    Higher.Derives .free H (.imp (laws I) (instanceAt I t)) := by
  apply Higher.Derives.introImp
  have th : Higher.Derives .free (laws I :: H) (conclusion I l) :=
    .applyImp _ _ (Inclusion.transport (inductionProof I l) (fun m => nomatch m))
      (.hyp _ (.head _))
  have inst := Higher.Derives.allE _ (.imp (query l x) I) t th
  have same : Higher.Subst.inst t = push t empty := by
    funext _ i
    cases i with
    | head => rfl
    | tail _ j => cases j
  unfold Higher.Formula.openAt at inst
  rw [same] at inst
  exact .applyImp (query l t) _ inst (Inclusion.transport proof (fun m => .tail _ m))

theorem Supported.specialize {l : Layer} {t : Code []} (h : Supported (query l t)) (I : Predicate) :
    Supported (.imp (laws I) (instanceAt I t)) := by
  let .intro H (.intro valid proof) := h
  exact .intro H (.intro valid (specializeAt proof I))

theorem inductWith {extra : LocalEvidence.Facts} {l : Layer} {t : Code []}
    (h : LocalEvidence.Supported (withFacts extra) (query l t))
    {P : Node -> Prop} (c : Stable P) : Observes P (read t) := by
  let .intro H (.intro valid proof) := h
  have imp : LocalEvidence.Supported (withFacts extra) (.imp (laws invariant) (instanceAt invariant t)) :=
    .intro H (.intro valid (specializeAt proof invariant))
  have th := imp.sound (fun _ _ ok => withFacts.test ok P)
  have obs : Observes P (read (image empty t)) := th () trivial (closedLaws c extra)
  have eq : (empty : Higher.Subst [] []) = Assignment.identity [] := by funext _ i; cases i
  rwa [eq, image_id] at obs

theorem Supported.extendTo {A : Higher.Formula []} (h : Supported A) (extra : LocalEvidence.Facts) :
    LocalEvidence.Supported (withFacts extra) A := by
  let .intro H (.intro valid proof) := h
  refine .intro H (.intro ?_ proof)
  intro B mem
  let .intro n (.intro d (.intro eq hit)) := valid B mem
  exact .intro n (.intro d (.intro eq (hit.extendTo extra)))

private theorem observeClosed {P n} {t : Code []}
    (h : Higher.Forces (model P) () empty (.rel n t)) : Test P n (read t) := by
  change Test P n (read (image empty t)) at h
  have eq : (empty : Higher.Subst [] []) = Assignment.identity [] := by funext _ i; cases i
  rwa [eq, image_id] at h

/-- Apply the closed induction theorem in a model for this property. -/
theorem Supported.induct {l : Layer} {t : Code []} (h : Supported (query l t))
    {P : Node -> Prop} (c : Stable P) : Observes P (read t) :=
  inductWith (h.extendTo Allowed) c

/-- Even an arbitrary closed lambda term must denote a protocol node
of the requested kind. The stage guard is essential for this conclusion. -/
theorem Supported.reflect {l : Layer} {t : Code []} (h : Supported (query l t)) :
    exists a : Node, read t = a.code /\ a.layer = l /\ a.claim := by
  let .intro a (.intro eq ok) := h.induct claimStable
  let .intro H (.intro valid proof) := h
  have part := Higher.Derives.unfoldAt .least block (slot l) t proof
  rw [get] at part
  have guard : Higher.Derives .free H (.rel (kindId l) t) := .first _ _ part
  have kind := observeClosed (guard.soundness (model Node.claim) () empty (satisfies valid _))
  rw [eq] at kind
  have same : l.ctorIdx = a.layer.ctorIdx := recover
    (P := fun b => l.ctorIdx = b.layer.ctorIdx) kind
  refine .intro a (.intro eq (.intro ?_ ok))
  generalize a.layer = m at *
  cases l <;> cases m <;> first | rfl | contradiction

theorem Proves.induct {a : Node} (h : Proves a) {P : Node -> Prop} (c : Stable P) : P a := by
  have obs := Supported.induct h c
  rw [Horn.read_encode] at obs
  exact recover obs

theorem Proves.claim {a : Node} (h : Proves a) : a.claim := h.induct claimStable

theorem Proves.closed {a : Node} (h : Proves a) {P : Result -> Prop} (c : Closed P) :
    P a.result := h.induct (resultStable c)

end Gnosis.Verifier.Stream.Copy.Protocol
