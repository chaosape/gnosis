import Lucifer.Nominal.Certificate.EntailmentComplete

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

def compose {k G} {g : History k G} (A B C : Goal k G) (V D : FirstOrder.Context G)
    (producer consumer : UseTree g) : Option (UseTree g) :=
  if producer.accepts (A,V,B) && consumer.accepts (B,D,C) then
    some (.cut A B C V D producer consumer)
  else none

theorem composeAccepted {k G} {g : History k G} {A B C V D p q result}
    (h : compose (g := g) A B C V D p q = some result) :
    result.accepts (A,V ++ D,C) = true := by
  unfold compose at h
  split at h
  . rename_i checks
    cases h
    simpa [UseTree.accepts, UseTree.conclusion, UseTree.check] using checks
  . cases h

/-- Application keeps both certificates as evidence. It invokes the existing
    admissibility theorem on acceptance and introduces no new logical rule. -/
structure Application {k G} (g : History k G) where
  producer : Tree g
  consumer : UseTree g

def Application.conclusion {k G} {g : History k G} (a : Application g) : Claim k G :=
  (a.producer.conclusion.1 ++ a.consumer.conclusion.2.1, a.consumer.conclusion.2.2)

def Application.check {k G} {g : History k G} (a : Application g) : Bool :=
  decide (a.producer.conclusion.2 = a.consumer.conclusion.1) && a.producer.check && a.consumer.check

def Application.accepts {k G} {g : History k G} (a : Application g) (claim : Claim k G) : Bool :=
  decide (a.conclusion = claim) && a.check

theorem Application.sound {k G} {g : History k G} (a : Application g) (h : a.check = true) :
    Derivation .free g a.conclusion.1 a.conclusion.2 := by
  have checks : (a.producer.conclusion.2 = a.consumer.conclusion.1 /\ a.producer.check = true) /\
      a.consumer.check = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
  have p := a.producer.sound checks.1.2
  rw [checks.1.1] at p
  exact Prefix.applyTheorem p (a.consumer.sound checks.2)

theorem Application.acceptedSound {k G} {g : History k G} {a : Application g} {claim}
    (h : a.accepts claim = true) : Derivation .free g claim.1 claim.2 := by
  have checks : a.conclusion = claim /\ a.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have p := a.sound checks.2
  rw [checks.1] at p
  exact p

end Lucifer.Nominal.Prefix.Certificate
