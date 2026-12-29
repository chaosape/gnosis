import Logic.Reasoning.Adequacy.Quantified.Action
import Logic.Reasoning.Specification.Indexed.Conversion

/-! Soundness and completeness of conversion in R, including the hidden
middle term of transitivity. The proof does not normalize either input. -/
namespace Logic.Reasoning.Adequacy.Quantified.Conversion

open Logic.HigherOrder
open Specification.Indexed Specification.Indexed.Conversion
open BinderTrial (Bits)

local notation "Tm" => Logic.HigherOrder.Term

variable {S : Logic.HigherOrder.Signature} {G : List (Ty S.arity)} {a b : Ty S.arity}
  {x y g k : Bits}

private theorem weakened (a : Ty S.arity) (f : Tm S G b) :
    Specification.Indexed.Action.Eval
      (Specification.Indexed.Action.run Specification.Indexed.Action.shift (data f))
      (data (weaken a f)) := by
  unfold weaken
  rw [renameAsSubst]
  exact Action.runTerm (Action.weakening a) f

theorem encode {t u : Tm S G a} (p : Convert t u) :
    Related (Terms.signature S) (data G) (data a) (data t) (data u) := by
  induction p with
  | refl t => exact .refl (Terms.encodeTerm t)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | @app _ a _ _ _ _ _ _ _ ih jh =>
    exact .app ((Terms.type_iff S.arity _).mpr (.intro a rfl)) ih jh
  | lam _ ih => exact .lam ih
  | @beta _ a _ t x =>
    exact .beta ((Terms.type_iff S.arity _).mpr (.intro a rfl))
      (Terms.encodeTerm t) (Terms.encodeTerm x) (Action.runTerm (Action.plug x) t)
  | @eta _ a _ f => exact .eta (Terms.encodeTerm f) (weakened a f)

private theorem typed (h : Specification.Indexed.Terms.Typed (Terms.signature S) (data G) (data a) x) :
    exists t : Tm S G a, x = data t := by
  let .intro s (.intro t (.intro e h)) := Terms.recoverTerm S h G rfl
  cases Basics.data_inj e
  exact .intro t h

theorem recover (r : Related (Terms.signature S) g k x y) :
    forall (G : List (Ty S.arity)) (a : Ty S.arity), g = data G -> k = data a ->
      exists t u : Tm S G a, x = data t /\ y = data u /\ Convert t u := by
  induction r with
  | refl h =>
    intro G a eg ea
    subst_vars
    let .intro t e := typed h
    exact .intro t (.intro t (.intro e (.intro e (.refl t))))
  | symm _ ih =>
    intro G a eg ea
    let .intro t (.intro u (.intro et (.intro eu p))) := ih G a eg ea
    exact .intro u (.intro t (.intro eu (.intro et (.symm p))))
  | trans _ _ ih jh =>
    intro G a eg ea
    let .intro t (.intro u (.intro et (.intro eu p))) := ih G a eg ea
    let .intro v (.intro w (.intro ev (.intro ew q))) := jh G a eg ea
    cases Basics.data_inj (eu.symm.trans ev)
    exact .intro t (.intro w (.intro et (.intro ew (.trans p q))))
  | app domain _ _ ih jh =>
    intro G b eg eb
    let .intro a ea := (Terms.type_iff S.arity _).mp domain
    subst_vars
    let .intro f (.intro k (.intro ef (.intro ek p))) := ih G (.arrow a b) rfl rfl
    let .intro x (.intro y (.intro ex (.intro ey q))) := jh G a rfl rfl
    subst_vars
    exact .intro (.app f x) (.intro (.app k y) (.intro rfl (.intro rfl (.app p q))))
  | lam _ ih =>
    intro G s eg es
    let .intro a (.intro b (.intro e (.intro ea eb))) := Terms.arrow_parts s es
    subst_vars
    let .intro t (.intro u (.intro et (.intro eu p))) := ih (a :: G) b rfl rfl
    subst_vars
    exact .intro (.lam t) (.intro (.lam u) (.intro rfl (.intro rfl (.lam p))))
  | beta domain body arg run =>
    intro G b eg eb
    let .intro a ea := (Terms.type_iff S.arity _).mp domain
    subst_vars
    let .intro t et := typed (G := a :: G) (a := b) body
    let .intro x ex := typed arg
    subst_vars
    have e := Specification.Indexed.Action.functional run (Action.runTerm (Action.plug x) t)
    exact .intro (.app (.lam t) x) (.intro (instantiate t x) (.intro rfl (.intro e (.beta t x))))
  | eta funOK run =>
    intro G s eg es
    let .intro a (.intro b (.intro e (.intro ea eb))) := Terms.arrow_parts s es
    subst_vars
    let .intro f ef := typed (G := G) (a := .arrow a b) funOK
    subst_vars
    have eq := Specification.Indexed.Action.functional run (weakened a f)
    rw [eq]
    exact .intro (.lam (.app (weaken a f) (.var .here))) (.intro f
      (.intro rfl (.intro rfl (.eta f))))

theorem raw_iff (S : Logic.HigherOrder.Signature) (G : List (Ty S.arity)) (a : Ty S.arity)
    (x y : Bits) :
    Query (Terms.signature S) (equiv (data G) (data a) x y) <->
      exists t u : Tm S G a, x = data t /\ y = data u /\ Convert t u := by
  rw [related_iff]
  refine Iff.intro (fun p => recover p G a rfl rfl) ?_
  intro p
  let .intro t (.intro u (.intro et (.intro eu h))) := p
  subst x y
  exact encode h

theorem convert_iff (t u : Tm S G a) :
    Query (Terms.signature S) (equiv (data G) (data a) (data t) (data u)) <-> Convert t u := by
  rw [related_iff]
  refine Iff.intro ?_ encode
  intro r
  let .intro v (.intro w (.intro et (.intro eu h))) := recover r G a rfl rfl
  cases Basics.data_inj et
  cases Basics.data_inj eu
  exact h

end Logic.Reasoning.Adequacy.Quantified.Conversion
