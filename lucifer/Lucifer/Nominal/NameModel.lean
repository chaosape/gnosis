import Lucifer.Nominal.EntailmentSemantics
import Lucifer.Nominal.Bags

namespace Lucifer.Nominal.NameModel
open FirstOrder Prefix

/-- All sorts are inhabited by names. A symbol observes its first argument,
    or the fixed signature parameter 0 when there are no arguments. -/
def first (arity : Nat) (args : Fin arity -> Name) : Name :=
  if h : 0 < arity then args (.mk 0 h) else 0

def model : FOModel where
  resources := Bag.model.asResource
  base := { Carrier := fun _ => Name, function := fun f args => first f.arity args }
  predicate := fun p args r => r = Bag.single (first p.arity args)
  predicateStable := by
    intro p args x y r j hx hy
    change x = Bag.model.unit at hx
    subst x
    exact ((Bag.model.leftId _ _).mp j).trans hy

def domain (k : Ty) : NameDomain k model.base where
  parameters := [0]
  names := fun _ n => [n]
  atom := id
  atomNames := fun _ => rfl
  functionAvoids := by
    intro f args a hp h
    change Outside a [first f.arity args]
    have choose : forall (n : Nat) (v : Fin n -> Name), Outside a [0] ->
        (forall i, Outside a [v i]) -> Outside a [first n v] := by
      intro n v z each
      cases n with
      | zero => exact z
      | succ n => exact each 0
    exact choose _ _ hp h

theorem inhabitedHistory {k G} (g : History k G) :
    Exists fun env : Environment model.base G => (domain k).Legal g env := by
  induction g with
  | empty => exact .intro Fin.elim0 trivial
  | ordinary s g ih =>
    let .intro env h := ih
    exact .intro (extendEnvironment s (0 : Name) env) h
  | fresh g ih =>
    let .intro env h := ih
    let .intro E he := (domain k).cofiniteLegal h
    let .intro a ha := existsFresh E
    exact .intro _ (he a ha)

theorem consistency {k G} (g : History k G) :
    Not (Derivation .full g [] (.fo .zero)) := by
  intro p
  let .intro env e := inhabitedHistory g
  exact Prefix.soundness p model (domain k) env e Bag.empty rfl

/-- A name cannot avoid itself even under generic quantification. -/
theorem noSelfFresh (k : Ty) :
    Not (Derivation .full (.empty : History k []) []
      (.nabla (.fresh (freshTerm k) (freshTerm k)))) := by
  intro p
  let .intro E he := Prefix.soundness p model (domain k) Fin.elim0 trivial Bag.empty rfl
  let .intro a ha := existsFresh E
  let .intro _ (.intro b (.intro eq apart)) := he a ha
  change a = b at eq
  subst b
  exact apart (.head _)

def token {G : List Ty} : FirstOrder.Formula G :=
  .atom {arity := 0, domain := Fin.elim0} (fun i => nomatch i)

/-- A true reflexivity test cannot pay for an unrelated linear resource. -/
theorem noDiscardAtEquality {k G s} (g : History k G) (t : Term G s) :
    Not (Derivation .full g [token] (.equal t t)) := by
  intro p
  let .intro env e := inhabitedHistory g
  have paid : interpContext model [token] env (Bag.single 0) := by
    rw [interpContextSingleton]
    rfl
  have drop := (Prefix.soundness p model (domain k) env e _ paid).1
  have counts := congrArg (fun x : Bag => x.count 0) drop
  simp [Bag.model, Bag.single, Bag.empty] at counts

/-- The type-correct substitution identifying an older variable and its
    younger fresh declaration cannot be certified by a history map. -/
theorem noEarlierCapture (k : Ty) :
    Not (Exists fun m : History.Map (.fresh (.ordinary k (.empty : History k [])))
        (.ordinary k .empty) => m.terms = History.assign (freshTerm k) (identitySubstitution [k])) := by
  rintro h
  let .intro m eq := h
  let env : Environment model.base [k] := extendEnvironment k (3 : Name) Fin.elim0
  have e := (domain k).legalSubstitution m env trivial
  rw [eq] at e
  let .intro _ (.intro a (.intro same (.intro _ apart))) := e
  change 3 = a at same
  subst a
  exact apart 0 (.head _)

/-- A witness outside the empty environment and the signature can still
    occur in the resource. Testing the binder at that name changes truth. -/
theorem witnessNeedsResource (k : Ty) :
    let body : Goal k [k] := .fo (.atom {arity := 1, domain := fun _ => k} (fun _ => freshTerm k))
    holds model (domain k) body (extendEnvironment k (1 : Name) Fin.elim0) (Bag.single 1) /\
    Not (holds model (domain k) (.nabla body) Fin.elim0 (Bag.single 1)) := by
  constructor
  . rfl
  . intro co
    let .intro E he := co
    let .intro a ha := existsFresh ([1] ++ E)
    have both := outsideAppend.mp ha
    have neq : Not (a = 1) := by rintro rfl; exact both.1 (.head _)
    have bad : Bag.single 1 = Bag.single a := he a both.2
    have count := congrArg (fun x : Bag => x.count a) bad
    simp [Bag.single, neq] at count

end Lucifer.Nominal.NameModel
