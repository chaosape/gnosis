import Logic.Reasoning.Specification.Indexed.Rewriting
import Logic.Reasoning.Adequacy.Quantified.Evidence
import Logic.Reasoning.Adequacy.Quantified.Formulas
import Logic.Reasoning.Adequacy.Quantified.Traversal

/-! Recover the two dependent substitution tables together, and use one
replacement environment for both instantiations of the same body. -/
namespace Logic.Reasoning.Adequacy.Quantified.Rewriting
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Specification.Indexed Specification.Indexed.Rewriting
open BinderTrial (Bits)
open Basics (data_inj uncons)
open Binding (Replacement)
open Specification.Indexed.Traversal (functional)

variable {S : Logic.HigherOrder.Signature} {N G D : List (Ty S.arity)}
  {P Q : List (List (Ty S.arity))} {h : Scoped.History S N G}
  {fs : List (Equational.Fact S N G)}
  {n g k l s t x y w p q r u : Bits}
local notation "Su" => Logic.HigherOrder.Substitution
local notation "Va" => Logic.HigherOrder.Var
set_option maxHeartbeats 2000000

abbrev Checks (h : Scoped.History S N G) (fs : List (Equational.Fact S N G))
    (sigma tau : Su S D G) :=
  VarTable D (fun v => FactTree h fs (.equal (sigma v) (tau v)))

def evidence {sigma tau : Su S D G} (d : Checks h fs sigma tau) :=
  data (X := Checks h fs sigma tau) (@d)

def accepted {sigma tau : Su S D G} (d : Checks h fs sigma tau) :=
  allVars D (fun v => (d v).check) = true

theorem encodeTable (sigma tau : Su S D G) (d : Checks h fs sigma tau) (ok : accepted d) :
    Table (Terms.signature S) (data N) (data G) (data h) (data fs) (data D)
      (Action.table sigma) (Action.table tau) (evidence d) := by
  induction D with
  | nil => exact .empty
  | cons a D ih =>
    have both := Bool.and_eq_true_iff.mp ok
    exact .cons (Evidence.encode (d .here) both.1) (ih
      (fun i => sigma (.there i)) (fun i => tau (.there i)) (fun i => d (.there i)) both.2)

theorem recoverTable (d : Table (Terms.signature S) n g k l u x y w) :
    forall {N G} (h : Scoped.History S N G) (fs : List (Equational.Fact S N G)) (D : List (Ty S.arity)),
      n = data N -> g = data G -> k = data h -> l = data fs -> u = data D ->
      exists sigma tau : Su S D G, exists eq : Checks h fs sigma tau,
        x = Action.table sigma /\ y = Action.table tau /\ w = evidence eq /\ accepted eq := by
  induction d with
  | empty =>
    intro N G h fs D en eg ek el eu
    have e : ([] : List (Ty S.arity)) = D := data_inj eu
    subst D
    exact .intro (fun i => nomatch i) (.intro (fun i => nomatch i) (.intro
      (fun i => nomatch i) (.intro rfl (.intro rfl (.intro rfl rfl)))))
  | cons step _ ih =>
    intro N G h fs D en eg ek el eu
    let .intro a (.intro H (.intro ed (.intro ea eH))) := uncons eu
    let .intro sigma (.intro tau (.intro tail (.intro ex (.intro ey (.intro ew ok))))) :=
      ih h fs H en eg ek el eH
    let .intro f (.intro z (.intro ef (.intro ez oz))) := Evidence.recover step h fs en eg ek el
    let .intro b (.intro i (.intro j (.intro e (.intro eb (.intro ei ej))))) := Evidence.equalParts ef
    cases data_inj (ea.symm.trans eb)
    subst_vars
    let left : Su S (a :: H) G := fun v => match v with
      | .here => i
      | .there x => sigma x
    let right : Su S (a :: H) G := fun v => match v with
      | .here => j
      | .there x => tau x
    let proof : Checks h fs left right := fun v => match v with
      | .here => z
      | .there x => tail x
    exact .intro left (.intro right (.intro proof (.intro rfl (.intro rfl
      (.intro rfl (Bool.and_eq_true_iff.mpr (.intro oz ok)))))))

def values (rho : Replacement S N Q P G) := data (X := Replacement S N Q P G) (@rho)

theorem encodeLabels (rho : Replacement S N Q P G) :
    exists r, Labels (Terms.signature S) (data N) (data G) (data P) (data Q) (values rho) r /\
      Traversal.Syntax.ReplacementRealizes r rho := by
  induction Q with
  | nil => exact .intro _ (.intro .none (fun i => nomatch i))
  | cons K Q ih =>
    let .intro r (.intro d ok) := ih (fun j => rho (.there j))
    refine .intro _ (.intro (.more (Basics.encodeJoin K G) (Formulas.encode (rho .here)) d) ?_)
    intro J i
    cases i with
    | here => exact .head
    | there j => exact .tail (ok j)

theorem recoverLabels (d : Labels (Terms.signature S) n g p q x r) :
    forall (N G : List (Ty S.arity)) (P Q : List (List (Ty S.arity))),
    n = data N -> g = data G -> p = data P -> q = data Q ->
    exists rho : Replacement S N Q P G, x = values rho /\ Traversal.Syntax.ReplacementRealizes r rho := by
  induction d with
  | none =>
    intro N G P Q en eg ep eq
    have e : ([] : List (List (Ty S.arity))) = Q := data_inj eq
    subst Q
    exact .intro (fun i => nomatch i) (.intro rfl (fun i => nomatch i))
  | more j valid _ ih =>
    intro N G P Q en eg ep eq
    let .intro K (.intro T (.intro e (.intro ek et))) := uncons eq
    let .intro rho (.intro ev ok) := ih N G P T en eg ep et
    subst_vars
    have eg' := Basics.join_unique j (Basics.encodeJoin K G)
    subst_vars
    let .intro a ea := Formulas.recover valid
    subst_vars
    let z : Replacement S N (K :: T) P G := fun i => match i with
      | .here => a
      | .there j => rho j
    refine .intro z (.intro rfl ?_)
    intro J i
    cases i with
    | here => exact .head
    | there j => exact .tail (ok j)

variable {hist : History S N P G} {a b : Binding.Formula S N P G}

theorem encode (p : InstanceTree hist fs a b) (ok : p.check = true) :
    Instance (Terms.signature S) (data N) (data G) (data hist.terms) (data P)
      (data fs) (data a) (data b) (data p) := by
  cases p with
  | @substitute Q D body sigma tau rho eq =>
    let .intro r (.intro d valid) := encodeLabels rho
    exact .substitute (Formulas.groupProof S Q) (Formulas.scopeProof S D) (Formulas.encode body)
      (encodeTable sigma tau eq ok) d
      (Traversal.Syntax.formula (Action.realizesTable sigma) body)
      (Traversal.Syntax.formula (Action.realizesTable tau) body)
      (Traversal.Syntax.formula_replace valid (body.substitute sigma))
      (Traversal.Syntax.formula_replace valid (body.substitute tau))

theorem recover (hist : History S N P G) (fs : List (Equational.Fact S N G))
    (p : Instance (Terms.signature S) (data N) (data G) (data hist.terms) (data P) (data fs) x y w) :
    exists a b, exists z : InstanceTree hist fs a b,
      x = data a /\ y = data b /\ w = data z /\ z.check = true := by
  cases p with
  | substitute group scope form eq labels sub1 sub2 rep1 rep2 =>
    let .intro Q eqQ := Formulas.recoverGroup group
    let .intro D eqD := Formulas.recoverScope scope
    subst_vars
    let .intro body eb := Formulas.recover form
    let .intro sigma (.intro tau (.intro proof (.intro es (.intro et (.intro ep ok))))) :=
      recoverTable eq hist.terms fs D rfl rfl rfl rfl rfl
    let .intro rho (.intro er real) := recoverLabels labels N G P Q rfl rfl rfl rfl
    subst_vars
    have e1 := functional sub1 (Traversal.Syntax.formula (Action.realizesTable sigma) body)
    have e2 := functional sub2 (Traversal.Syntax.formula (Action.realizesTable tau) body)
    subst_vars
    have left := functional rep1 (Traversal.Syntax.formula_replace real (body.substitute sigma))
    have right := functional rep2 (Traversal.Syntax.formula_replace real (body.substitute tau))
    exact .intro _ (.intro _ (.intro (.substitute body sigma tau rho proof)
      (.intro left (.intro right (.intro rfl ok)))))

theorem raw_iff (hist : History S N P G) (fs : List (Equational.Fact S N G)) (x y w : Bits) :
    Query (Terms.signature S) (instanceOf (data N) (data G) (data hist.terms) (data P) (data fs) x y w) <->
      exists a b, exists z : InstanceTree hist fs a b,
        x = data a /\ y = data b /\ w = data z /\ z.check = true := by
  rw [instance_iff]
  refine Iff.intro (recover hist fs) ?_
  intro d
  let .intro a (.intro b (.intro z (.intro ex (.intro ey (.intro ew ok))))) := d
  subst x y w
  exact encode z ok

end Logic.Reasoning.Adequacy.Quantified.Rewriting
