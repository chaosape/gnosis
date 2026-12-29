import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Complete
import Logic.Reasoning.Adequacy.Quantified.Rewriting
import Logic.Reasoning.Adequacy.Quantified.Traversal
import Logic.Reasoning.Specification.Indexed.Sequents

/-! Reconstruct quantified SL proofs from raw R derivations. In the reverse
direction all hidden contexts, binders and instantiations must be recovered
from the given sequent and the R clauses alone. -/
namespace Logic.Reasoning.Adequacy.Quantified

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

namespace Sequents
open Logic.HigherOrder.Quantified (weakeningSubstitution)

open Basics (data_inj uncons unTensor unLolli unConj unPlus unBox encodeJoin join_unique splitJoin
  permEncode permRecover reuseData)
open Specification.Indexed Specification.Indexed.Sequents
open Specification.Indexed.Basics (binary)
open BinderTrial (Bits)

set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {S : Logic.HigherOrder.Signature} {N : List (Ty S.arity)}
  {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {h : History S N P G}
  {m : Logic.Mode} {g : Binding.Quantified.Context S N P G} {a : Binding.Formula S N P G}

def world (m : Logic.Mode) (h : History S N P G) :=
  key (tree (putMode m)) (data N) (data h) (data P) (data G)

theorem weakenSlots (k : List (Ty S.arity)) (l : Binding.Quantified.Context S N P G) :
    Specification.Indexed.Traversal.Eval
      (Specification.Indexed.Traversal.listAction
        (Specification.Indexed.Traversal.slots Specification.Indexed.Action.shift) (data l))
      (data (weakenPredicate k l)) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (Traversal.Syntax.formula_rename
      (Traversal.Syntax.shiftRenames k) a) ih

theorem wrap {s : Ty S.arity} (ok : List.Mem s N)
    (l : Binding.Quantified.Context S N P (s :: G)) :
    Wrap (data s) (data l) (data (l.map (Binding.Formula.nabla s ok))) := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih

theorem quoteFact (P : List (List (Ty S.arity))) (f : Equational.Fact S N G) :
    AsFact (data f) (data (Binding.Formula.fact (P := P) f)) := by
  cases f with
  | equal => exact .equal _
  | fresh => exact .fresh _

theorem recoverFact {x y : Bits} (p : AsFact x y) (eq : y = data a) :
    exists f : Equational.Fact S N G, a = .fact f /\ x = data f := by
  cases a with
  | fixed b =>
    cases b with
    | equal t u =>
      cases p with
      | equal x =>
        have he := (Bits.pair.inj (Bits.pair.inj eq).2).2
        exact .intro (.equal t u) (.intro rfl (congrArg (fork (leaf 0)) he))
      | fresh => cases eq
    | fresh _ ok t u =>
      cases p with
      | equal => cases eq
      | fresh x =>
        have he := (Bits.pair.inj (Bits.pair.inj eq).2).2
        exact .intro (.fresh ok t u) (.intro rfl (congrArg (fork (leaf 1)) he))
    | _ => cases p <;> cases eq
  | _ => cases p <;> cases eq

theorem packFacts (P : List (List (Ty S.arity))) (fs : List (Equational.Fact S N G)) :
    Packed (data fs) (data (fs.map (Binding.Formula.fact (P := P)))) := by
  induction fs with
  | nil => exact .nil
  | cons f _ ih => exact .cons (quoteFact P f) ih

theorem unpackFacts {l d : Bits} (p : Packed l d) :
    forall g : Binding.Quantified.Context S N P G, d = data g ->
      exists fs : List (Equational.Fact S N G), g = fs.map Binding.Formula.fact /\ l = data fs := by
  induction p with
  | nil =>
    intro g eg
    have e : ([] : Binding.Quantified.Context S N P G) = g := data_inj eg
    subst g
    exact .intro [] (.intro rfl rfl)
  | cons f _ ih =>
    intro g eg
    let .intro a (.intro tail (.intro e (.intro ea et))) := uncons eg
    let .intro b (.intro eb eq) := recoverFact f ea
    let .intro fs (.intro ed es) := ih tail et
    subst_vars
    exact .intro (b :: fs) (.intro rfl rfl)

inductive Included (m : Logic.Mode) :
    {P : List (List (Ty S.arity))} -> {G : List (Ty S.arity)} -> (h : History S N P G) ->
    {g : Binding.Quantified.Context S N P G} -> {a : Binding.Formula S N P G} ->
    Tree m h g a -> Prop where
  | identity {P G : _} {h : History S N P G} (b : Binding.Formula S N P G) : Included m h (Tree.id (A := b))
  | unitR {P G : _} {h : History S N P G} : Included m h Tree.oneR
  | unitL {P G : _} {h : History S N P G} {l c} {t : Tree m h l c} : Included m h t -> Included m h (.oneL t)
  | exchange {P G : _} {h : History S N P G} {l d c} (w : Permutation l d) {t : Tree m h l c} :
      Included m h t -> Included m h (.exchange w t)
  | tensorR {P G : _} {h : History S N P G} {l r c b} {p : Tree m h l c} {q : Tree m h r b} :
      Included m h p -> Included m h q -> Included m h (.tensorR p q)
  | tensorL {P G : _} {h : History S N P G} {l c x y} {p : Tree m h (x :: y :: l) c} :
      Included m h p -> Included m h (.tensorL p)
  | lolliR {P G : _} {h : History S N P G} {l x y} {p : Tree m h (x :: l) y} : Included m h p -> Included m h (.lolliR p)
  | lolliL {P G : _} {h : History S N P G} {l r x y c} {p : Tree m h l x} {q : Tree m h (y :: r) c} :
      Included m h p -> Included m h q -> Included m h (.lolliL p q)
  | withR {P G : _} {h : History S N P G} {l x y} {p : Tree m h l x} {q : Tree m h l y} :
      Included m h p -> Included m h q -> Included m h (.withR p q)
  | withL1 {P G : _} {h : History S N P G} {l x c} (y : Binding.Formula S N P G) {p : Tree m h (x :: l) c} :
      Included m h p -> Included m h (.withL1 (B := y) p)
  | withL2 {P G : _} {h : History S N P G} {l y c} (x : Binding.Formula S N P G) {p : Tree m h (y :: l) c} :
      Included m h p -> Included m h (.withL2 (A := x) p)
  | plusR1 {P G : _} {h : History S N P G} {l x} (y : Binding.Formula S N P G) {p : Tree m h l x} :
      Included m h p -> Included m h (.plusR1 (B := y) p)
  | plusR2 {P G : _} {h : History S N P G} {l y} (x : Binding.Formula S N P G) {p : Tree m h l y} :
      Included m h p -> Included m h (.plusR2 (A := x) p)
  | plusL {P G : _} {h : History S N P G} {l x y c} {p : Tree m h (x :: l) c} {q : Tree m h (y :: l) c} :
      Included m h p -> Included m h q -> Included m h (.plusL p q)
  | topR {P G : _} {h : History S N P G} (l : Binding.Quantified.Context S N P G) : Included m h (.topR (Gamma := l))
  | zeroL {P G : _} {h : History S N P G} (l : Binding.Quantified.Context S N P G) (c : Binding.Formula S N P G) :
      Included m h (.zeroL (Gamma := l) (C := c))
  | promote {P G : _} {h : History S N P G} {l x} (ok : reusable l = true) {p : Tree m h l x} :
      Included m h p -> Included m h (.promote p)
  | derelict {P G : _} {h : History S N P G} {l x c} {p : Tree m h (x :: l) c} : Included m h p -> Included m h (.derelict p)
  | weaken {P G : _} {h : History S N P G} {l c} (x : Binding.Formula S N P G) {p : Tree m h l c} :
      Included m h p -> Included m h (.weaken (A := x) p)
  | contract {P G : _} {h : History S N P G} {l x c} {p : Tree m h (.bang x :: .bang x :: l) c} :
      Included m h p -> Included m h (.contract p)

  | allR {P G s : _} {h : History S N P G} {l} {b : Binding.Formula S N P (s :: G)}
      {t : Tree m (.ordinary s h) (weakenTerm s l) b} :
      Included m _ t -> Included m h (.allR t)
  | allL {P G s : _} {h : History S N P G} {l c} {b : Binding.Formula S N P (s :: G)}
      (x : Logic.HigherOrder.Term S G s) {t : Tree m h (b.instantiateTerm x :: l) c} :
      Included m h t -> Included m h (.allL x t)
  | exR {P G s : _} {h : History S N P G} {l} {b : Binding.Formula S N P (s :: G)}
      (x : Logic.HigherOrder.Term S G s) {t : Tree m h l (b.instantiateTerm x)} :
      Included m h t -> Included m h (.exR x t)
  | exL {P G s : _} {h : History S N P G} {l} {c : Binding.Formula S N P G} {b}
      {t : Tree m (.ordinary s h) (b :: weakenTerm s l) (c.substitute (weakeningSubstitution s))} :
      Included m _ t -> Included m h (.exL t)
  | allPredR {P G k : _} {h : History S N P G} {l} {b : Binding.Formula S N (k :: P) G}
      {t : Tree m (.predicate k h) (weakenPredicate k l) b} :
      Included m _ t -> Included m h (.allPredR t)
  | allPredL {P G k : _} {h : History S N P G} {l c} {b : Binding.Formula S N (k :: P) G}
      (x : Binding.Formula S N P (k ++ G)) {t : Tree m h (b.instantiatePredicate x :: l) c} :
      Included m h t -> Included m h (.allPredL x t)
  | exPredR {P G k : _} {h : History S N P G} {l} {b : Binding.Formula S N (k :: P) G}
      (x : Binding.Formula S N P (k ++ G)) {t : Tree m h l (b.instantiatePredicate x)} :
      Included m h t -> Included m h (.exPredR x t)
  | exPredL {P G k : _} {h : History S N P G} {l} {c : Binding.Formula S N P G} {b}
      {t : Tree m (.predicate k h) (b :: weakenPredicate k l) (c.rename (fun i => .there i))} :
      Included m _ t -> Included m h (.exPredL t)
  | blockR {P G s : _} {ok : List.Mem s N} {h : History S N P G}
      {xs : Binding.Quantified.Context S N P (s :: G)} {l b}
      {t : Tree m (.fresh s ok h) (xs ++ weakenTerm s l) b} :
      Included m _ t -> Included m h (.blockR t)
  | blockL {P G s : _} {ok : List.Mem s N} {h : History S N P G}
      {xs : Binding.Quantified.Context S N P (s :: G)} {l} {c : Binding.Formula S N P G}
      {t : Tree m (.fresh s ok h) (xs ++ weakenTerm s l) (c.substitute (weakeningSubstitution s))} :
      Included m _ t -> Included m h (.blockL t)
  | cut {P G : _} {h : History S N P G} {l d b c} {t : Tree m h l b} {v : Tree m h (b :: d) c} :
      m = .full -> Included m h t -> Included m h v -> Included m h (.cut t v)

  | factL {P G : _} {h : History S N P G} {l c} (f : Equational.Fact S N G)
      {t : Tree m h l c} : Included m h t -> Included m h (.factL f t)
  | contractFact {P G : _} {h : History S N P G} {l c} (f : Equational.Fact S N G)
      {t : Tree m h (.fact f :: .fact f :: l) c} :
      Included m h t -> Included m h (.contractFact f t)

  | factR {P G : _} {h : History S N P G} {l f} (e : FactTree h.terms [] f)
      {t : Tree m h l (.fixed .one)} : e.check = true -> Included m h t -> Included m h (.factR e t)
  | facts {P G : _} {h : History S N P G} {fs f} (e : FactTree h.terms fs f) :
      e.check = true -> Included m h (.facts e)
  | absurdFacts {P G : _} {h : History S N P G} {fs} (l : Binding.Quantified.Context S N P G)
      (c : Binding.Formula S N P G) (e : ConflictTree h.terms fs) :
      e.check = true -> Included m h (.absurdFacts (g := l) (c := c) e)
  | rewrite {P G : _} {h : History S N P G} {fs l b c}
      (e : InstanceTree h fs b c) {t : Tree m h l b} :
      e.check = true -> Included m h t -> Included m h (.rewrite e t)

theorem encodeTree {t : Tree m h g a} (sub : Included m h t) :
    Check (Terms.signature S) (world m h) (data g) (data a) (data t) := by
  induction sub with
  | identity b => exact .identity (data b)
  | unitR => exact .unitR
  | unitL _ ih => exact .unitL _ _ _ ih
  | exchange w _ ih => exact .reorder _ _ _ _ _ (permEncode w) ih
  | @tensorR _ _ _ l r _ _ _ _ _ _ ih jh =>
    exact .tensorR _ _ _ _ _ _ _ ih jh (encodeJoin l r)
  | @tensorL _ _ _ l _ x y _ _ ih => exact .tensorL (data x) (data y) (data l) _ _ ih
  | @lolliR _ _ _ l x _ _ _ ih => exact .lolliR (data x) (data l) _ _ ih
  | @lolliL _ _ _ l r _ y _ _ _ _ _ ih jh =>
    exact .lolliL _ _ _ (data y) (data r) _ _ _ ih jh (encodeJoin l r)
  | withR _ _ ih jh => exact .withR _ _ _ _ _ ih jh
  | @withL1 _ _ _ l x _ y _ _ ih => exact .withL1 (data x) (data l) _ _ (data y) ih
  | @withL2 _ _ _ l y _ x _ _ ih => exact .withL2 (data y) (data l) _ _ (data x) ih
  | plusR1 y _ ih => exact .plusR1 _ _ _ (data y) ih
  | plusR2 x _ ih => exact .plusR2 _ _ _ (data x) ih
  | @plusL _ _ _ l x y _ _ _ _ _ ih jh => exact .plusL (data x) (data l) _ _ (data y) _ ih jh
  | topR l => exact .topR (data l)
  | zeroL l c => exact .zeroL (data l) (data c)
  | promote ok _ ih => exact .promote _ _ _ ((reuseData _).mpr ok) ih
  | @derelict _ _ _ l x _ _ _ ih => exact .derelict (data x) (data l) _ _ ih
  | weaken x _ ih => exact .weaken _ _ _ (data x) ih
  | @contract _ _ _ l x _ _ _ ih => exact .contract (data x) (data l) _ _ ih
  | @allR _ _ s _ l b _ _ ih =>
    exact .allR _ _ _ _ _ (data s) (data l) (data b) _ _
      (Traversal.Syntax.context (Action.weakening s) l) ih
  | @allL _ _ s _ l _ b x _ _ ih =>
    exact .allL _ _ _ _ _ (data s) (data l) (data b) _ _ _ _
      (Formulas.termProof x) (Traversal.Syntax.formula (Action.plug x) b) ih
  | @exR _ _ s _ l b x _ _ ih =>
    exact .exR _ _ _ _ _ (data s) (data l) (data b) _ _ _
      (Formulas.termProof x) (Traversal.Syntax.formula (Action.plug x) b) ih
  | @exL _ _ s _ l c b _ _ ih =>
    exact .exL _ _ _ _ _ (data s) (data l) (data b) (data c) _ _ _
      (Traversal.Syntax.context (Action.weakening s) l)
      (Traversal.Syntax.formula (Action.weakening s) c) ih
  | @allPredR _ _ k _ l b _ _ ih =>
    exact .allPredR _ _ _ _ _ (data k) (data l) (data b) _ _ (weakenSlots k l) ih
  | @allPredL _ G k _ l _ b x _ _ ih =>
    exact .allPredL _ _ _ _ _ (data k) (data l) (data b) _ _ _ _ _
      (encodeJoin k G) (Formulas.encode x) (Traversal.Syntax.instantiatePredicate b x) ih
  | @exPredR _ G k _ l b x _ _ ih =>
    exact .exPredR _ _ _ _ _ (data k) (data l) (data b) _ _ _ _
      (encodeJoin k G) (Formulas.encode x) (Traversal.Syntax.instantiatePredicate b x) ih
  | @exPredL _ _ k _ l c b _ _ ih =>
    exact .exPredL _ _ _ _ _ (data k) (data l) (data b) (data c) _ _ _
      (weakenSlots k l) (Traversal.Syntax.formula_rename (Traversal.Syntax.shiftRenames k) c) ih
  | @blockR _ _ s ok _ xs l b _ _ ih =>
    exact .blockR _ _ _ _ _ (data s) (data xs) (data l) (data b) _ _ _ _ _
      (Specification.Indexed.Mixed.allowed_iff.mpr (Mixed.member_iff.mpr (.intro s (.intro ok rfl))))
      (Formulas.encodeContext xs) (wrap ok xs) (encodeJoin (xs.map (Binding.Formula.nabla s ok)) l)
      (Traversal.Syntax.context (Action.weakening s) l) (encodeJoin xs (weakenTerm s l)) ih
  | @blockL _ _ s ok _ xs l c _ _ ih =>
    exact .blockL _ _ _ _ _ (data s) (data xs) (data l) (data c) _ _ _ _ _ _
      (Specification.Indexed.Mixed.allowed_iff.mpr (Mixed.member_iff.mpr (.intro s (.intro ok rfl))))
      (Formulas.encodeContext xs) (wrap ok xs) (encodeJoin (xs.map (Binding.Formula.nabla s ok)) l)
      (Traversal.Syntax.context (Action.weakening s) l) (encodeJoin xs (weakenTerm s l))
      (Traversal.Syntax.formula (Action.weakening s) c) ih
  | @cut _ _ _ l d b _ _ _ eq _ _ ih jh =>
    cases eq
    exact .cut _ _ _ _ _ _ _ _ _ _ _ (Formulas.encode b) (encodeJoin l d) ih jh

  | @factL P _ _ l _ f _ _ ih => exact .factL (data l) _ _ _ _ (quoteFact P f) ih
  | @contractFact P _ _ l _ f _ _ ih => exact .contractFact (data l) _ _ _ _ (quoteFact P f) ih

  | @factR P _ h l f e _ ok _ ih =>
    exact .factR _ _ _ _ _ (data l) _ _ _ _ _ (Freshness.eraseHistory h)
      (quoteFact P f) (Evidence.encode e ok) ih
  | @facts P _ h fs f e ok =>
    exact .facts _ _ _ _ _ _ _ _ _ _ _ (Freshness.eraseHistory h)
      (quoteFact P f) (packFacts P fs) (Evidence.encode e ok)
  | @absurdFacts P _ h fs l c e ok =>
    exact .absurdFacts _ _ _ _ _ _ (data l) (data c) _ _ _ _ (Freshness.eraseHistory h)
      (packFacts P fs) (encodeJoin (fs.map (Binding.Formula.fact (P := P))) l)
      (Evidence.encodeConflict e ok)
  | @rewrite P _ h fs l _ _ e _ ok _ ih =>
    exact .rewrite _ _ _ _ _ _ (data l) _ _ _ _ _ _ _ (Freshness.eraseHistory h)
      (packFacts P fs) (encodeJoin (fs.map (Binding.Formula.fact (P := P))) l)
      (Rewriting.encode e ok) ih

theorem includedAccepted {t : Tree m h g a} (sub : Included m h t) :
    t.check = true := by
  induction sub with
  | identity | unitR => rfl
  | unitL _ ih | exchange _ _ ih => exact ih

  | topR | zeroL => rfl
  | tensorR _ _ ih jh | lolliL _ _ ih jh | withR _ _ ih jh | plusL _ _ ih jh =>
    exact Bool.and_eq_true_iff.mpr (And.intro ih jh)
  | tensorL _ ih | lolliR _ ih | withL1 _ _ ih | withL2 _ _ ih | plusR1 _ _ ih
  | plusR2 _ _ ih | derelict _ ih | weaken _ _ ih | contract _ ih => exact ih
  | promote ok _ ih => exact Bool.and_eq_true_iff.mpr (And.intro ok ih)
  | allR _ ih | allL _ _ ih | exR _ _ ih | exL _ ih
  | allPredR _ ih | allPredL _ _ ih | exPredR _ _ ih | exPredL _ ih
  | blockR _ ih | blockL _ ih | factL _ _ ih | contractFact _ _ ih => exact ih
  | cut eq _ _ ih jh =>
    cases eq
    exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mpr (.intro rfl ih)) jh)


  | factR _ ok _ ih | rewrite _ ok _ ih => exact Bool.and_eq_true_iff.mpr (.intro ok ih)
  | facts _ ok | absurdFacts _ _ _ ok => exact ok

theorem key_inj {m n h p u m' n' h' p' u' : Bits}
    (e : key m n h p u = key m' n' h' p' u') :
    m = m' /\ n = n' /\ h = h' /\ p = p' /\ u = u' := by
  have a := Bits.pair.inj e
  have b := Bits.pair.inj a.2
  have c := Bits.pair.inj b.2
  exact .intro a.1 (.intro b.1 (.intro c.1 (Bits.pair.inj c.2)))

theorem wrap_unique {s g x y : Bits} (a : Wrap s g x) (b : Wrap s g y) : x = y := by
  induction a generalizing y with
  | nil => cases b; rfl
  | cons _ ih =>
    cases b with
    | cons t => rw [ih t]

theorem binder_inj {x y s b : Bits} {i : Nat}
    (e : binary i x y = binary i s b) : x = s /\ y = b := by
  have k := Bits.pair.inj (Bits.pair.inj e).2
  exact .intro (Bits.pair.inj k.1).2 k.2

open Specification.Indexed.Traversal (functional)

theorem recoverTree {z u v w : Bits} (p : Check (Terms.signature S) z u v w) :
    forall {N P G} (m : Logic.Mode) (h : History S N P G), z = world m h ->
    forall (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G),
    u = data g -> v = data a ->
    exists t : Tree m h g a, Included m h t /\ w = data t := by
  induction p with
  | identity b =>
    intro N P G m h keyEq g a ctx goal
    subst b
    have eq : [a] = g := data_inj ctx
    subst g
    exact Exists.intro .id (And.intro (.identity _) rfl)
  | unitR =>
    intro N P G m h keyEq g a ctx goal
    have eg : ([] : Binding.Quantified.Context S N P G) = g := data_inj ctx
    have ea : (.fixed .one : Binding.Formula S N P G) = a := data_inj goal
    subst g a
    exact Exists.intro .oneR (And.intro .unitR rfl)
  | unitL x c t _ ih =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i b k
    cases k; rename_i xs k
    have eq : (.fixed .one : Binding.Formula S N P G) = b := data_inj k.2.1
    cases ih m h keyEq xs a k.2.2 goal; rename_i child hc
    rw [k.1, <- eq, k.2.2, goal, hc.2]
    exact Exists.intro (.oneL child) (And.intro (.unitL hc.1) rfl)
  | reorder x y z c t perm _ ih =>
    intro N P G m h keyEq g a ctx goal
    cases permRecover perm g ctx; rename_i xs k
    cases k; rename_i witness hw
    cases ih m h keyEq xs a hw.1 goal; rename_i child hc
    rw [hw.1, hw.2, ctx, goal, hc.2]
    exact Exists.intro (.exchange witness child) (And.intro (.exchange witness hc.1) rfl)
  | tensorR gRaw aRaw tRaw dRaw bRaw uRaw kRaw _ _ side ih0 ih1 =>
    intro N P G m h keyEq g a ctx goal
    cases splitJoin side g ctx; rename_i l js
    cases js; rename_i r js
    cases unTensor goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 m h keyEq l x js.2.1 hxy.2.1; rename_i t0 ht0
    cases ih1 m h keyEq r y js.2.2 hxy.2.2; rename_i t1 ht1
    rw [js.1, js.2.1, js.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.tensorR t0 t1) (And.intro (.tensorR ht0.1 ht1.1) rfl)
  | tensorL aRaw bRaw gRaw cRaw tRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unTensor ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw (fork bRaw gRaw) = data (x :: y :: tail) := by
      rw [hxy.2.1, hxy.2.2, ch.2.2]; rfl
    cases ih0 m h keyEq (x :: y :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.tensorL t0) (And.intro (.tensorL ht0.1) rfl)
  | lolliR aRaw gRaw bRaw tRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases unLolli goal; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw gRaw = data (x :: g) := by
      rw [hxy.2.1, ctx]; rfl
    cases ih0 m h keyEq (x :: g) y childCtx hxy.2.2; rename_i t0 ht0
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.lolliR t0) (And.intro (.lolliR ht0.1) rfl)
  | lolliL gRaw aRaw tRaw bRaw dRaw cRaw uRaw kRaw _ _ side ih0 ih1 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases splitJoin side tail ch.2.2; rename_i l js
    cases js; rename_i r js
    cases unLolli ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 m h keyEq l x js.2.1 hxy.2.1; rename_i t0 ht0
    have childCtx : fork bRaw dRaw = data (y :: r) := by
      rw [hxy.2.2, js.2.2]; rfl
    cases ih1 m h keyEq (y :: r) a childCtx goal; rename_i t1 ht1
    rw [ch.1, goal, js.1, js.2.1, js.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.lolliL t0 t1) (And.intro (.lolliL ht0.1 ht1.1) rfl)
  | withR gRaw aRaw tRaw bRaw uRaw _ _ ih0 ih1 =>
    intro N P G m h keyEq g a ctx goal
    cases unConj goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 m h keyEq g x ctx hxy.2.1; rename_i t0 ht0
    cases ih1 m h keyEq g y ctx hxy.2.2; rename_i t1 ht1
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.withR t0 t1) (And.intro (.withR ht0.1 ht1.1) rfl)
  | withL1 aRaw gRaw cRaw tRaw bRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unConj ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw gRaw = data (x :: tail) := by
      rw [hxy.2.1, ch.2.2]; rfl
    cases ih0 m h keyEq (x :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.withL1 t0) (And.intro (.withL1 y ht0.1) rfl)
  | withL2 bRaw gRaw cRaw tRaw aRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unConj ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork bRaw gRaw = data (y :: tail) := by
      rw [hxy.2.2, ch.2.2]; rfl
    cases ih0 m h keyEq (y :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.withL2 t0) (And.intro (.withL2 x ht0.1) rfl)
  | plusR1 gRaw aRaw tRaw bRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases unPlus goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 m h keyEq g x ctx hxy.2.1; rename_i t0 ht0
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.plusR1 t0) (And.intro (.plusR1 y ht0.1) rfl)
  | plusR2 gRaw bRaw tRaw aRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases unPlus goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 m h keyEq g y ctx hxy.2.2; rename_i t0 ht0
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.plusR2 t0) (And.intro (.plusR2 x ht0.1) rfl)
  | plusL aRaw gRaw cRaw tRaw bRaw uRaw _ _ ih0 ih1 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unPlus ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw gRaw = data (x :: tail) := by
      rw [hxy.2.1, ch.2.2]; rfl
    cases ih0 m h keyEq (x :: tail) a childCtx goal; rename_i t0 ht0
    have childCtx : fork bRaw gRaw = data (y :: tail) := by
      rw [hxy.2.2, ch.2.2]; rfl
    cases ih1 m h keyEq (y :: tail) a childCtx goal; rename_i t1 ht1
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.plusL t0 t1) (And.intro (.plusL ht0.1 ht1.1) rfl)
  | topR gRaw =>
    intro N P G m h keyEq g a ctx goal
    have he : a = (.fixed .top : Binding.Formula S N P G) := Eq.symm (data_inj goal)
    rw [ctx, he]
    exact Exists.intro (.topR) (And.intro (.topR g) rfl)
  | zeroL gRaw cRaw =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    have he : head = (.fixed .zero : Binding.Formula S N P G) := Eq.symm (data_inj ch.2.1)
    rw [ch.1, goal, ch.2.2, he]
    exact Exists.intro (.zeroL) (And.intro (.zeroL tail a) rfl)
  | promote gRaw aRaw tRaw side _ ih1 =>
    intro N P G m h keyEq g a ctx goal
    cases unBox goal; rename_i x hxy
    cases ih1 m h keyEq g x ctx hxy.2; rename_i t1 ht1
    rw [ctx] at side
    rw [ctx, hxy.1, hxy.2, ht1.2]
    exact Exists.intro (.promote t1) (And.intro (.promote ((reuseData g).mp side) ht1.1) rfl)
  | derelict aRaw gRaw cRaw tRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unBox ch.2.1; rename_i x hxy
    have childCtx : fork aRaw gRaw = data (x :: tail) := by
      rw [hxy.2, ch.2.2]; rfl
    cases ih0 m h keyEq (x :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2, ht0.2]
    exact Exists.intro (.derelict t0) (And.intro (.derelict ht0.1) rfl)
  | weaken gRaw cRaw tRaw aRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unBox ch.2.1; rename_i x hxy
    cases ih0 m h keyEq tail a ch.2.2 goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2, ht0.2]
    exact Exists.intro (.weaken t0) (And.intro (.weaken x ht0.1) rfl)
  | contract aRaw gRaw cRaw tRaw _ ih0 =>
    intro N P G m h keyEq g a ctx goal
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unBox ch.2.1; rename_i x hxy
    have childCtx : fork (boxed aRaw) (fork (boxed aRaw) gRaw) = data (.bang x :: .bang x :: tail) := by
      rw [hxy.2, ch.2.2]; rfl
    cases ih0 m h keyEq (.bang x :: .bang x :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2, ht0.2]
    exact Exists.intro (.contract t0) (And.intro (.contract ht0.1) rfl)


  | allR rm rn rh rp ru rs rg ra rd rt shift _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    subst rg
    cases a with
    | all k b =>
      have e := binder_inj (i := 7) (s := data k) (b := data b) goal
      let .intro es eb := e
      subst rs ra
      have frame := functional shift (Traversal.Syntax.context (Action.weakening k) g)
      subst rd
      let .intro t (.intro ht et) := ih m (.ordinary k h) rfl
        (weakenTerm k g) b rfl rfl
      subst rt
      exact .intro (.allR t) (.intro (.allR ht) rfl)
    | _ => cases goal
  | allL rm rn rh rp ru rs rg ra rc rx rb rt ok act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    let .intro hd (.intro tail (.intro et (.intro eg ed))) := uncons ctx
    subst g rg rc
    cases hd with
    | all k b =>
      have e := binder_inj (i := 7) (s := data k) (b := data b) eg
      let .intro es eb := e
      subst rs ra
      let .intro x eq := Formulas.recoverTerm ok
      subst rx
      have child := functional act (Traversal.Syntax.formula (Action.plug x) b)
      subst rb
      let .intro t (.intro ht et) := ih m h rfl (b.instantiateTerm x :: tail) a rfl rfl
      subst rt
      exact .intro (.allL x t) (.intro (.allL x ht) rfl)
    | _ => cases eg
  | exR rm rn rh rp ru rs rg ra rx rb rt ok act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    subst rg
    cases a with
    | ex k b =>
      have e := binder_inj (i := 8) (s := data k) (b := data b) goal
      let .intro es eb := e
      subst rs ra
      let .intro x eq := Formulas.recoverTerm ok
      subst rx
      have child := functional act (Traversal.Syntax.formula (Action.plug x) b)
      subst rb
      let .intro t (.intro ht et) := ih m h rfl g (b.instantiateTerm x) rfl rfl
      subst rt
      exact .intro (.exR x t) (.intro (.exR x ht) rfl)
    | _ => cases goal
  | exL rm rn rh rp ru rs rg ra rc rd rb rt shift act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    let .intro hd (.intro tail (.intro et (.intro eg ed))) := uncons ctx
    subst g rg rc
    cases hd with
    | ex k b =>
      have e := binder_inj (i := 8) (s := data k) (b := data b) eg
      let .intro es eb := e
      subst rs ra
      have frame := functional shift (Traversal.Syntax.context (Action.weakening k) tail)
      subst rd
      have nextGoal := functional act (Traversal.Syntax.formula (Action.weakening k) a)
      subst rb
      let .intro t (.intro ht et) := ih m (.ordinary k h) rfl
        (b :: weakenTerm k tail) (a.substitute (weakeningSubstitution k)) rfl rfl
      subst rt
      exact .intro (.exL t) (.intro (.exL ht) rfl)
    | _ => cases eg
  | allPredR rm rn rh rp ru rs rg ra rd rt shift _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    subst rg
    cases a with
    | allPred k b =>
      have e := binder_inj (i := 10) (s := data k) (b := data b) goal
      let .intro es eb := e
      subst rs ra
      have frame := functional shift (weakenSlots k g)
      subst rd
      let .intro t (.intro ht et) := ih m (.predicate k h) rfl
        (weakenPredicate k g) b rfl rfl
      subst rt
      exact .intro (.allPredR t) (.intro (.allPredR ht) rfl)
    | _ => cases goal
  | allPredL rm rn rh rp ru rs rg ra rc rx rb rt rv join ok act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    let .intro hd (.intro tail (.intro et (.intro eg ed))) := uncons ctx
    subst g rg rc
    cases hd with
    | allPred k b =>
      have e := binder_inj (i := 10) (s := data k) (b := data b) eg
      let .intro es eb := e
      subst rs ra
      have scope := join_unique join (encodeJoin k G)
      subst rv
      let .intro x eq := Formulas.recover ok
      subst rx
      have child := functional act (Traversal.Syntax.instantiatePredicate b x)
      subst rb
      let .intro t (.intro ht et) := ih m h rfl (b.instantiatePredicate x :: tail) a rfl rfl
      subst rt
      exact .intro (.allPredL x t) (.intro (.allPredL x ht) rfl)
    | _ => cases eg
  | exPredR rm rn rh rp ru rs rg ra rx rb rt rv join ok act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    subst rg
    cases a with
    | exPred k b =>
      have e := binder_inj (i := 11) (s := data k) (b := data b) goal
      let .intro es eb := e
      subst rs ra
      have scope := join_unique join (encodeJoin k G)
      subst rv
      let .intro x eq := Formulas.recover ok
      subst rx
      have child := functional act (Traversal.Syntax.instantiatePredicate b x)
      subst rb
      let .intro t (.intro ht et) := ih m h rfl g (b.instantiatePredicate x) rfl rfl
      subst rt
      exact .intro (.exPredR x t) (.intro (.exPredR x ht) rfl)
    | _ => cases goal
  | exPredL rm rn rh rp ru rs rg ra rc rd rb rt shift act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    let .intro hd (.intro tail (.intro et (.intro eg ed))) := uncons ctx
    subst g rg rc
    cases hd with
    | exPred k b =>
      have e := binder_inj (i := 11) (s := data k) (b := data b) eg
      let .intro es eb := e
      subst rs ra
      have frame := functional shift (weakenSlots k tail)
      subst rd
      have nextGoal := functional act (Traversal.Syntax.formula_rename (Traversal.Syntax.shiftRenames k) a)
      subst rb
      let .intro t (.intro ht et) := ih m (.predicate k h) rfl
        (b :: weakenPredicate k tail) (a.rename (fun i => .there i)) rfl rfl
      subst rt
      exact .intro (.exPredL t) (.intro (.exPredL ht) rfl)
    | _ => cases eg
  | blockR rm rn rh rp ru rs rxs rg ra rt rys rk rd rl permitted formed wrapped outer shift inside _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    let .intro s (.intro ok es) := Mixed.member_iff.mp
      (Specification.Indexed.Mixed.allowed_iff.mp permitted)
    subst rs
    let .intro xs ex := Formulas.recoverContext (S := S) (N := N) (P := P) (G := s :: G) formed
    subst rxs
    have ey := wrap_unique wrapped (wrap ok xs)
    subst rys
    let .intro pre (.intro l (.intro eg (.intro ep el))) := splitJoin outer g ctx
    have pe := data_inj ep
    subst pre g rg
    have ed := functional shift (Traversal.Syntax.context (Action.weakening s) l)
    subst rd
    have ei := join_unique inside (encodeJoin xs (weakenTerm s l))
    subst rl
    cases a with
    | nabla k _ b =>
      have e := binder_inj (i := 9) (s := data k) (b := data b) goal
      cases data_inj e.1
      have eb := e.2
      subst ra
      let .intro t (.intro ht et) := ih m (.fresh s ok h) rfl
        (xs ++ weakenTerm s l) b rfl rfl
      subst rt
      exact .intro (.blockR t) (.intro (.blockR ht) rfl)
    | _ => cases goal
  | blockL rm rn rh rp ru rs rxs rg rc rt rys rk rd rl rb permitted formed wrapped outer shift inside act _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    let .intro s (.intro ok es) := Mixed.member_iff.mp
      (Specification.Indexed.Mixed.allowed_iff.mp permitted)
    subst rs
    let .intro xs ex := Formulas.recoverContext (S := S) (N := N) (P := P) (G := s :: G) formed
    subst rxs
    have ey := wrap_unique wrapped (wrap ok xs)
    subst rys
    let .intro pre (.intro l (.intro eg (.intro ep el))) := splitJoin outer g ctx
    have pe := data_inj ep
    subst pre g rg
    have ed := functional shift (Traversal.Syntax.context (Action.weakening s) l)
    subst rd
    have ei := join_unique inside (encodeJoin xs (weakenTerm s l))
    subst rl
    subst rc
    have eb := functional act (Traversal.Syntax.formula (Action.weakening s) a)
    subst rb
    let .intro t (.intro ht et) := ih m (.fresh s ok h) rfl
      (xs ++ weakenTerm s l) (a.substitute (weakeningSubstitution s)) rfl rfl
    subst rt
    exact .intro (.blockL t) (.intro (.blockL ht) rfl)
  | cut rn rh rp ru rg rd ra rc rt rv rk formed joined _ _ ih jh =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rn rh rp ru rc
    cases m with
    | free => cases em
    | full =>
      let .intro b eb := Formulas.recover formed
      let .intro l (.intro d (.intro eg (.intro el ed))) := splitJoin joined g ctx
      subst ra g rg rd
      let .intro t (.intro ht et) := ih .full h rfl l b rfl rfl
      let .intro v (.intro hv ev) := jh .full h rfl (b :: d) a rfl rfl
      subst rt rv
      exact .intro (.cut t v) (.intro (.cut rfl ht hv) rfl)

  | factL rg rc rf ra rt side _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro b (.intro l (.intro eg (.intro eb el))) := uncons ctx
    let .intro f (.intro ef e) := recoverFact side eb
    subst g b rg rc rf ra
    let .intro t (.intro ht et) := ih m h keyEq l a rfl rfl
    subst rt
    exact .intro (.factL f t) (.intro (.factL f ht) rfl)
  | contractFact rg rc rf ra rt side _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro b (.intro l (.intro eg (.intro eb el))) := uncons ctx
    let .intro f (.intro ef e) := recoverFact side eb
    subst g b rg rc rf ra
    let .intro t (.intro ht et) := ih m h keyEq (.fact f :: .fact f :: l) a rfl rfl
    subst rt
    exact .intro (.contractFact f t) (.intro (.contractFact f ht) rfl)

  | factR rm rn rh rp ru rg rf ra re rt rk erase side fact _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    have ek := Freshness.eraseUnique erase (Freshness.eraseHistory h)
    subst rk
    let .intro f (.intro ea ef) := recoverFact side goal
    let .intro b (.intro proof (.intro eb (.intro eq ok))) :=
      Evidence.recover fact h.terms [] rfl rfl rfl rfl
    cases data_inj (ef.symm.trans eb)
    let .intro t (.intro ht et) := ih m h rfl g (.fixed .one) ctx rfl
    subst_vars
    exact .intro (.factR proof t) (.intro (.factR proof ok ht) rfl)
  | facts rm rn rh rp ru rl rf ra re rd rk erase side pack fact =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    have ek := Freshness.eraseUnique erase (Freshness.eraseHistory h)
    subst rk
    let .intro f (.intro ea ef) := recoverFact side goal
    let .intro fs (.intro eg el) := unpackFacts pack g ctx
    let .intro b (.intro proof (.intro eb (.intro eq ok))) :=
      Evidence.recover fact h.terms fs rfl rfl rfl el
    cases data_inj (ef.symm.trans eb)
    subst_vars
    exact .intro (.facts proof) (.intro (.facts proof ok) rfl)
  | absurdFacts rm rn rh rp ru rl rg rc re rd rb rk erase pack join conflict =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    have ek := Freshness.eraseUnique erase (Freshness.eraseHistory h)
    subst rk
    let .intro pre (.intro tail (.intro eg (.intro ed el))) := splitJoin join g ctx
    let .intro fs (.intro e ef) := unpackFacts pack pre ed
    subst g pre rl rg rc
    let .intro proof (.intro eq ok) := Evidence.recoverConflict (h := h.terms) (fs := fs) conflict
    subst re
    exact .intro (.absurdFacts proof) (.intro (.absurdFacts tail a proof ok) rfl)
  | rewrite rm rn rh rp ru rl rg ra rc re rt rd rb rk erase pack join cert _ ih =>
    intro N P G m h keyEq g a ctx goal
    let .intro em (.intro en (.intro eh (.intro ep eu))) := key_inj keyEq
    subst rm rn rh rp ru
    have ek := Freshness.eraseUnique erase (Freshness.eraseHistory h)
    subst rk
    let .intro pre (.intro tail (.intro eg (.intro ed el))) := splitJoin join g ctx
    let .intro fs (.intro e ef) := unpackFacts pack pre ed
    subst g pre rl rg rc
    let .intro b (.intro c (.intro proof (.intro eb (.intro ec (.intro eq ok))))) :=
      Rewriting.recover h fs cert
    cases data_inj ec
    subst ra re
    let .intro t (.intro ht et) := ih m h rfl tail b rfl rfl
    subst rt
    exact .intro (.rewrite proof t) (.intro (.rewrite proof ok ht) rfl)

theorem raw_iff (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) (w : Bits) :
    Query (Terms.signature S) (node (world m h) (data g) (data a) w) <->
      exists t : Tree m h g a, Included m h t /\ w = data t := by
  rw [Specification.Indexed.Sequents.check_iff]
  constructor
  next => exact fun p => recoverTree p m h rfl g a rfl rfl
  next =>
    intro p
    cases p; rename_i t ht
    rw [ht.2]; exact encodeTree ht.1

theorem internal_iff (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) :
    Query (Terms.signature S) (derivable (world m h) (data g) (data a)) <->
      exists t : Tree m h g a, Included m h t := by
  unfold world
  rw [derivable_iff (Specification.Indexed.Mixed.well_iff.mpr (Mixed.encode h))
    (Formulas.encodeContext g) (Formulas.encode a)]
  constructor
  next =>
    intro p
    cases p; rename_i w hw
    cases recoverTree hw m h rfl g a rfl rfl; rename_i t ht
    exact Exists.intro t ht.1
  next =>
    intro p
    cases p; rename_i t ht
    exact Exists.intro (data t) (encodeTree ht)

/-- Even the scopes, history, context and goal may arrive as raw trees.
The permission list, mode and signature are the parameters of the query. -/
theorem untyped_iff (S : Logic.HigherOrder.Signature) (N : List (Ty S.arity))
    (m : Logic.Mode) (w p u l b : Bits) :
    Query (Terms.signature S) (derivable (key (tree (putMode m)) (data N) w p u) l b) <->
      exists P G, exists h : History S N P G, exists g a, exists t : Tree m h g a,
        p = data P /\ u = data G /\ w = data h /\ l = data g /\ b = data a /\ Included m h t := by
  constructor
  . intro d
    have hidden : Hidden (Terms.signature S) (key (tree (putMode m)) (data N) w p u) l b :=
      Theory.holds_iff.mp d _ (Specification.Indexed.Sequents.closed _)
        (fun _ => Specification.Indexed.Sequents.inputs _)
    cases hidden with
    | intro valid ctx goal checked =>
      let .intro P (.intro G (.intro h (.intro eh (.intro ep eu)))) :=
        (Mixed.raw_iff S N w p u).mp valid
      subst p u w
      let .intro g eg := Formulas.recoverContext ctx
      let .intro a ea := Formulas.recover goal
      let .intro t (.intro ht _) := recoverTree checked m h rfl g a eg ea
      exact .intro P (.intro G (.intro h (.intro g (.intro a (.intro t
        (.intro rfl (.intro rfl (.intro rfl (.intro eg (.intro ea ht))))))))))
  . intro r
    let .intro P (.intro G (.intro h (.intro g (.intro a (.intro t
      (.intro ep (.intro eu (.intro eh (.intro eg (.intro ea ht)))))))))) := r
    subst p u w l b
    exact (internal_iff m h g a).mpr (.intro t ht)

theorem includedSound (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G)
    (p : Query (Terms.signature S) (derivable (world m h) (data g) (data a))) :
    Binding.Quantified.Derives m h g a := by
  cases (internal_iff m h g a).mp p; rename_i t ht
  exact t.sound (includedAccepted ht)

theorem included_iff (t : Tree m h g a) :
    Included m h t <-> t.check = true := by
  refine Iff.intro includedAccepted ?_
  intro p
  induction t with
    | id => exact .identity _
    | oneR => exact .unitR
    | topR => exact .topR _
    | zeroL => exact .zeroL _ _
    | exchange w _ ih => exact .exchange w (ih p)
    | oneL _ ih => exact .unitL (ih p)
    | tensorL _ ih => exact .tensorL (ih p)
    | lolliR _ ih => exact .lolliR (ih p)
    | withL1 _ ih => exact .withL1 _ (ih p)
    | withL2 _ ih => exact .withL2 _ (ih p)
    | plusR1 _ ih => exact .plusR1 _ (ih p)
    | plusR2 _ ih => exact .plusR2 _ (ih p)
    | derelict _ ih => exact .derelict (ih p)
    | weaken _ ih => exact .weaken _ (ih p)
    | contract _ ih => exact .contract (ih p)
    | promote _ ih =>
      have k := Bool.and_eq_true_iff.mp p
      exact .promote k.1 (ih k.2)
    | tensorR _ _ ih jh =>
      have v := Bool.and_eq_true_iff.mp p
      exact .tensorR (ih v.1) (jh v.2)
    | lolliL _ _ ih jh =>
      have v := Bool.and_eq_true_iff.mp p
      exact .lolliL (ih v.1) (jh v.2)
    | withR _ _ ih jh =>
      have v := Bool.and_eq_true_iff.mp p
      exact .withR (ih v.1) (jh v.2)
    | plusL _ _ ih jh =>
      have v := Bool.and_eq_true_iff.mp p
      exact .plusL (ih v.1) (jh v.2)
    | allR _ ih => exact .allR (ih p)
    | allL x _ ih => exact .allL x (ih p)
    | exR x _ ih => exact .exR x (ih p)
    | exL _ ih => exact .exL (ih p)
    | allPredR _ ih => exact .allPredR (ih p)
    | allPredL x _ ih => exact .allPredL x (ih p)
    | exPredR x _ ih => exact .exPredR x (ih p)
    | exPredL _ ih => exact .exPredL (ih p)
    | blockR _ ih => exact .blockR (ih p)
    | blockL _ ih => exact .blockL (ih p)
    | cut _ _ ih jh =>
      have v := Bool.and_eq_true_iff.mp p
      have e := Bool.and_eq_true_iff.mp v.1
      exact .cut ((fullMode_iff m).mp e.1) (ih e.2) (jh v.2)
    | factL f _ ih => exact .factL f (ih p)
    | contractFact f _ ih => exact .contractFact f (ih p)
    | factR e _ ih =>
      have k := Bool.and_eq_true_iff.mp p
      exact .factR e k.1 (ih k.2)
    | facts e => exact .facts e p
    | absurdFacts e => exact .absurdFacts _ _ e p
    | rewrite e _ ih =>
      have k := Bool.and_eq_true_iff.mp p
      exact .rewrite e k.1 (ih k.2)

theorem checkTree_iff (t : Tree m h g a) :
    Query (Terms.signature S) (node (world m h) (data g) (data a) (data t)) <->
      t.check = true := by
  rw [raw_iff m h, <- included_iff]
  constructor
  next =>
    intro k
    cases k; rename_i u hu
    rw [data_inj hu.2]; exact hu.1
  next => exact fun p => Exists.intro t (And.intro p rfl)

/-- The query only contains the sequent, proof mode and world. A finite
selection of declarations comes from S. The witness for the proof is
bound by a clause of the R definition. -/
def holds (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) :=
  Query (Terms.signature S) (derivable (world m h) (data g) (data a))

theorem derives_iff (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) :
    holds m h g a <-> Binding.Quantified.Derives m h g a := by
  refine Iff.intro (includedSound m h g a) ?_
  intro d
  let .intro t ok := (accepted_iff h g a).mpr d
  exact (internal_iff m h g a).mpr (.intro t ((included_iff t).mpr ok))

/-- Expose the quantifier boundary. Only the finite selection of
signature declarations is existential here, outside higher-order R. -/
theorem correspondence (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) :
    (exists declarations, Theory.Legal (Input (Terms.signature S)) declarations /\
      Higher.Derives .free [] (Higher.Horn.ask (Theory.supply program declarations)
        (derivable (world m h) (data g) (data a)))) <->
    Binding.Quantified.Derives m h g a :=
  derives_iff m h g a

end Sequents

end Logic.Reasoning.Adequacy.Quantified
