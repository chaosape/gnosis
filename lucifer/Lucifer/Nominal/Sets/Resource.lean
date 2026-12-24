import Lucifer.Nominal.Sets.Freshness
import Lucifer.Semantics.Resource

namespace Lucifer.Nominal.Sets

/-- Names act on resources as well as values. Splitting and discardability
    commute with this action; no linear rule is assumed as a model field. -/
structure ResourceAction (M : ResourceModel) where
  action : Action M.pcm.Resource
  finite : forall r, Exists fun S : List Name => action.Supports S r
  join : forall p x y r,
    M.pcm.Join (action.act p x) (action.act p y) (action.act p r) <-> M.pcm.Join x y r
  discard : forall p r, M.discard (action.act p r) <-> M.discard r

namespace ResourceAction
variable {M : ResourceModel} (R : ResourceAction M)

abbrev space : Space where
  Carrier := M.pcm.Resource
  action := R.action
  finite := R.finite

def rename (p : Permutation) (P : M.pcm.Pred) : M.pcm.Pred :=
  fun r => P (R.action.act p.inverse r)

theorem renameAt (p : Permutation) (P : M.pcm.Pred) (r : M.pcm.Resource) :
    R.rename p P (R.action.act p r) = P r := by
  exact congrArg P (R.action.cancelLeft p r)

theorem stableRename {P : M.pcm.Pred} (stable : M.Stable P) (p : Permutation) :
    M.Stable (R.rename p P) := by
  intro x y r join discard py
  exact stable ((R.join p.inverse x y r).mpr join) ((R.discard p.inverse x).mpr discard) py

theorem starRename (p : Permutation) (P Q : M.pcm.Pred) :
    M.pcm.star (R.rename p P) (R.rename p Q) = R.rename p (M.pcm.star P Q) := by
  funext r
  apply propext
  constructor
  . intro h
    apply M.pcm.starCases h
    intro x y join px qy
    exact M.pcm.starIntro ((R.join p.inverse x y r).mpr join) px qy
  . intro h
    apply M.pcm.starCases h
    intro x y join px qy
    have j := (R.join p x y (R.action.act p.inverse r)).mpr join
    rw [R.action.cancelRight] at j
    exact M.pcm.starIntro j ((R.renameAt p P x).mpr px) ((R.renameAt p Q y).mpr qy)

theorem wandRename (p : Permutation) (P Q : M.pcm.Pred) :
    M.pcm.wand (R.rename p P) (R.rename p Q) = R.rename p (M.pcm.wand P Q) := by
  funext r
  apply propext
  constructor
  . intro h x result join px
    have j := (R.join p x (R.action.act p.inverse r) result).mpr join
    rw [R.action.cancelRight] at j
    have qr := h (R.action.act p x) (R.action.act p result) j ((R.renameAt p P x).mpr px)
    exact (R.renameAt p Q result).mp qr
  . intro h x result join px
    exact h (R.action.act p.inverse x) (R.action.act p.inverse result)
      ((R.join p.inverse x r result).mpr join) px

theorem persistentRename {P : M.pcm.Pred} (persistent : M.Persistent P) (p : Permutation) :
    M.Persistent (R.rename p P) where
  stable := R.stableRename persistent.stable p
  drop := fun {r} h => (R.discard p.inverse r).mp (persistent.drop h)
  copy := by
    intro r h
    rw [R.starRename]
    exact persistent.copy h

theorem bangRename (p : Permutation) (P : M.pcm.Pred) :
    M.bang (R.rename p P) = R.rename p (M.bang P) := by
  funext r
  apply propext
  constructor
  . intro h
    let .intro Q (.intro persistent (.intro sub qr)) := h
    refine .intro (R.rename p.inverse Q) (.intro (R.persistentRename persistent p.inverse) (.intro ?_ ?_))
    . intro x qx
      have px := sub (R.action.act p x) qx
      exact (R.renameAt p P x).mp px
    . change Q (R.action.act p.inverse.inverse (R.action.act p.inverse r))
      rw [Permutation.inverseInverse, R.action.cancelRight]
      exact qr
  . intro h
    let .intro Q (.intro persistent (.intro sub qr)) := h
    exact .intro (R.rename p Q) (.intro (R.persistentRename persistent p)
      (.intro (fun x qx => sub _ qx) qr))

/-- A supported resource predicate can move coherently with the resource
    it describes. The stability proof is separate from its nominal support. -/
structure Assertion where
  predicate : Predicate R.space
  stable : M.Stable predicate.toFun

namespace Assertion

theorem ext {P Q : R.Assertion} (same : P.predicate.toFun = Q.predicate.toFun) : P = Q := by
  have eq := Map.ext same
  cases P
  cases Q
  cases eq
  rfl

def rename (p : Permutation) (P : R.Assertion) : R.Assertion where
  predicate := Map.rename p P.predicate
  stable := R.stableRename P.stable p

end Assertion

abbrev assertions : Space where
  Carrier := R.Assertion
  action := {
    act := Assertion.rename R
    identity := fun P => Assertion.ext R ((functionAction R.space Truth).identity P.predicate.toFun)
    compose := fun p q P => Assertion.ext R ((functionAction R.space Truth).compose p q P.predicate.toFun) }
  finite := by
    intro P
    let .intro S hs := P.predicate.finite
    exact .intro S (fun p hp => Assertion.ext R (hs p hp))

/-- Any ordinary resource model gives a concrete instance by letting name
    permutations fix resources. Nontrivial actions satisfy the same laws. -/
def trivial (M : ResourceModel) : ResourceAction M where
  action := (Space.trivial M.pcm.Resource).action
  finite := (Space.trivial M.pcm.Resource).finite
  join := fun _ _ _ _ => Iff.rfl
  discard := fun _ _ => Iff.rfl

end ResourceAction
end Lucifer.Nominal.Sets
