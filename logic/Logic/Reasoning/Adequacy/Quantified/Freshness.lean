import Logic.Reasoning.Specification.Indexed.Freshness
import Logic.Reasoning.Adequacy.Quantified.History
import Logic.Reasoning.Adequacy.Quantified.Conversion

/-! Reconstruct legal scope maps from raw R evidence. The intermediate
history in a composition is existential. Recover it independently from
each half before using the map to transport a freshness witness. -/
namespace Logic.Reasoning.Adequacy.Quantified.Freshness
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Specification.Indexed Specification.Indexed.Freshness
open BinderTrial (Bits)
open Basics (data_inj)

variable {S : Logic.HigherOrder.Signature} {N G D : List (Ty S.arity)}
  {g : Scoped.History S N G} {h : Scoped.History S N D}
  {s t : Ty S.arity} {n u v b c e w a x y : Bits}
local notation "Tm" => Logic.HigherOrder.Term

set_option maxHeartbeats 1000000

theorem eraseHistory {P} (h : History S N P G) :
    Erasure (data N) (data h) (data h.terms) := by
  induction h with
  | empty => exact .empty
  | ordinary _ _ ih => exact .ordinary ih
  | fresh _ _ _ ih => exact .fresh ih
  | predicate _ _ ih => exact .predicate ih

theorem eraseUnique (p : Erasure n u v) (q : Erasure n u w) : v = w := by
  induction p generalizing w with
  | empty => cases q; rfl
  | ordinary _ ih => cases q with | ordinary h => rw [ih h]
  | fresh _ ih => cases q with | fresh h => rw [ih h]
  | predicate _ ih => cases q with | predicate h => exact ih h

theorem scope (h : Scoped.History S N G) :
    Specification.Indexed.Mixed.Well S.arity (data N) (data h) (leaf 0) (data G) := by
  induction h with
  | empty => exact .empty
  | ordinary s _ ih => exact .ordinary ih (Mixed.type_iff.mpr (.intro s rfl))
  | fresh s ok _ ih =>
    exact .fresh ih (Mixed.type_iff.mpr (.intro s rfl))
      (Mixed.member_iff.mpr (.intro s (.intro ok rfl)))

theorem restoreScope
    (p : Specification.Indexed.Mixed.Well S.arity (data N) u (leaf 0) v) :
    exists G, exists h : Scoped.History S N G, u = data h /\ v = data G := by
  let .intro P (.intro G (.intro h (.intro eh (.intro ep eg)))) := Mixed.reconstruct p
  have eq : ([] : List (List (Ty S.arity))) = P := data_inj ep
  subst P
  refine .intro G (.intro h.terms (.intro (eh.trans ?_) eg))
  suffices forall {P G} (h : History S N P G), P = [] -> data h = data h.terms from this h rfl
  intro P G h
  induction h with
  | empty => intro _; rfl
  | predicate => intro impossible; cases impossible
  | ordinary s h ih =>
    intro ep
    exact congrArg (Specification.Indexed.Mixed.decl 1 _ (data s)) (ih ep)
  | fresh s _ h ih =>
    intro ep
    exact congrArg (Specification.Indexed.Mixed.decl 2 _ (data s)) (ih ep)

theorem encodeMap (m : g.Map h) :
    exists e, Mapping (Terms.signature S) (data N) (data G) (data g) (data D) (data h) (data m) e /\
      Action.Realizes e m.terms := by
  induction m with
  | id g => exact .intro _ (.intro (.identity (scope g)) Action.empty)
  | assignVar x m ih =>
    let .intro e (.intro p q) := ih
    refine .intro _ (.intro (.assign p (Terms.encodeTerm x)) ?_)
    intro t i
    cases i with
    | here => exact .head
    | there i => exact .tail (q i)
  | dropOrdinary s g =>
    exact .intro _ (.intro (.dropOrdinary (scope g) (Mixed.type_iff.mpr (.intro s rfl))) (Action.weakening s))
  | dropFresh s ok g =>
    exact .intro _ (.intro (.dropFresh (scope g) (Mixed.type_iff.mpr (.intro s rfl))
      (Mixed.member_iff.mpr (.intro s (.intro ok rfl)))) (Action.weakening s))
  | liftOrdinary s _ ih =>
    let .intro e (.intro p q) := ih
    exact .intro _ (.intro (.liftOrdinary p (Mixed.type_iff.mpr (.intro s rfl))) (Action.lift q s))
  | liftFresh s ok _ ih =>
    let .intro e (.intro p q) := ih
    exact .intro _ (.intro (.liftFresh p (Mixed.type_iff.mpr (.intro s rfl))
      (Mixed.member_iff.mpr (.intro s (.intro ok rfl)))) (Action.lift q s))
  | comp _ _ ih jh =>
    let .intro e (.intro p q) := ih
    let .intro f (.intro r t) := jh
    exact .intro _ (.intro (.composeMaps p r) (Action.chain q t))

theorem recoverMap (p : Mapping (Terms.signature S) n u v b c w e) :
    forall N : List (Ty S.arity), n = data N ->
    exists G D, exists g : Scoped.History S N G, exists h : Scoped.History S N D,
      exists m : g.Map h, u = data G /\ v = data g /\ b = data D /\ c = data h /\
        w = data m /\ Action.Realizes e m.terms := by
  induction p with
  | identity ok =>
    intro N en
    subst_vars
    let .intro G (.intro g (.intro eg eh)) := restoreScope ok
    subst_vars
    exact .intro G (.intro G (.intro g (.intro g (.intro (.id g)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl Action.empty)))))))))
  | assign _ term ih =>
    intro N en
    let .intro G (.intro D (.intro g (.intro h (.intro m
      (.intro eg (.intro eh (.intro ed (.intro ek (.intro ew real))))))))) := ih N en
    subst_vars
    let .intro s (.intro x (.intro es ex)) := Terms.recoverTerm S term D rfl
    subst_vars
    refine .intro _ (.intro D (.intro (.ordinary s g) (.intro h (.intro (.assignVar x m)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl ?_)))))))))
    intro t i
    cases i with
    | here => exact .head
    | there i => exact .tail (real i)
  | dropOrdinary scopeOK ty =>
    intro N en
    subst_vars
    let .intro G (.intro g (.intro eg eh)) := restoreScope scopeOK
    let .intro s es := Mixed.type_iff.mp ty
    subst_vars
    exact .intro _ (.intro _ (.intro g (.intro (.ordinary s g) (.intro (.dropOrdinary s g)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (Action.weakening s))))))))))
  | dropFresh scopeOK ty member =>
    intro N en
    subst_vars
    let .intro G (.intro g (.intro eg eh)) := restoreScope scopeOK
    let .intro s es := Mixed.type_iff.mp ty
    subst_vars
    let .intro k (.intro perm ek') := Mixed.member_iff.mp member
    cases data_inj ek'
    exact .intro _ (.intro _ (.intro g (.intro (.fresh s perm g) (.intro (.dropFresh s perm g)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (Action.weakening s))))))))))
  | liftOrdinary _ ty ih =>
    intro N en
    let .intro G (.intro D (.intro g (.intro h (.intro m
      (.intro eg (.intro eh (.intro ed (.intro ek (.intro ew real))))))))) := ih N en
    let .intro s es := Mixed.type_iff.mp ty
    subst_vars
    exact .intro _ (.intro _ (.intro (.ordinary s g) (.intro (.ordinary s h) (.intro (.liftOrdinary s m)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (Action.lift real s))))))))))
  | liftFresh _ ty member ih =>
    intro N en
    let .intro G (.intro D (.intro g (.intro h (.intro m
      (.intro eg (.intro eh (.intro ed (.intro ek (.intro ew real))))))))) := ih N en
    let .intro s es := Mixed.type_iff.mp ty
    subst_vars
    let .intro k (.intro perm ek') := Mixed.member_iff.mp member
    cases data_inj ek'
    exact .intro _ (.intro _ (.intro (.fresh s perm g) (.intro (.fresh s perm h) (.intro (.liftFresh s perm m)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (Action.lift real s))))))))))
  | composeMaps _ _ ih jh =>
    intro N en
    let .intro G (.intro D (.intro g (.intro h (.intro m
      (.intro eg (.intro eh (.intro ed (.intro ek (.intro ew real))))))))) := ih N en
    let .intro J (.intro K (.intro j (.intro k (.intro z
      (.intro ej (.intro ev (.intro sk (.intro sh (.intro et next))))))))) := jh N en
    cases data_inj (ed.symm.trans ej)
    cases data_inj (ek.symm.trans ev)
    subst_vars
    exact .intro G (.intro K (.intro g (.intro k (.intro (.comp m z)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (Action.chain real next))))))))))

theorem maps_iff (g : Scoped.History S N G) (h : Scoped.History S N D) (w : Bits) :
    (exists e, Query (Terms.signature S) (maps (data N) (data G) (data g) (data D) (data h) w e)) <->
      exists m : g.Map h, w = data m := by
  constructor
  . intro p
    let .intro e q := p
    let .intro J (.intro K (.intro j (.intro k (.intro m
      (.intro ej (.intro ev (.intro sk (.intro sh (.intro et _))))))))) :=
      recoverMap (mapping_iff.mp q) N rfl
    cases data_inj ej
    cases data_inj sk
    cases data_inj ev
    cases data_inj sh
    exact .intro m et
  . intro p
    let .intro m eq := p
    let .intro e (.intro d _) := encodeMap m
    subst w
    exact .intro e (mapping_iff.mpr d)

theorem encode {ok : List.Mem s N} {x : Tm S G s} {y : Tm S G t}
    (p : ApartTree g ok x y) :
    Fresh (Terms.signature S) (data N) (data G) (data g) (data s) (data t) (data x) (data y) (data p) := by
  induction p with
  | @newest _ s _ ok h x =>
    exact .newest (scope h) (Mixed.type_iff.mpr (.intro s rfl))
      (Mixed.member_iff.mpr (.intro s (.intro ok rfl))) (Terms.encodeTerm x) (Action.shiftTerm s x)
  | @transport _ _ _ _ _ _ _ x y m _ ih =>
    let .intro e (.intro d r) := encodeMap m
    exact .transport d ih (Action.runTerm r x) (Action.runTerm r y)

theorem recover (p : Fresh (Terms.signature S) n u v a b x y w) :
    forall N : List (Ty S.arity), n = data N ->
    exists G, exists g : Scoped.History S N G, exists s t, exists ok : List.Mem s N,
    exists l : Tm S G s, exists r : Tm S G t, exists q : ApartTree g ok l r,
      u = data G /\ v = data g /\ a = data s /\ b = data t /\ x = data l /\ y = data r /\ w = data q := by
  induction p with
  | newest prior sortOK mem term run =>
    intro N en
    subst_vars
    let .intro G (.intro g (.intro eg eh)) := restoreScope prior
    let .intro s es := Mixed.type_iff.mp sortOK
    subst_vars
    let .intro k (.intro ok ek) := Mixed.member_iff.mp mem
    cases data_inj ek
    let .intro t (.intro x (.intro et ex)) := Terms.recoverTerm S term G rfl
    subst_vars
    have eq := Specification.Indexed.Action.functional run (Action.shiftTerm s x)
    subst_vars
    exact .intro _ (.intro (.fresh s ok g) (.intro s (.intro t (.intro ok
      (.intro (.var .here) (.intro (weaken s x) (.intro (.newest ok g x)
        (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl rfl)))))))))))))
  | transport map _ left right ih =>
    intro N en
    let .intro G (.intro g (.intro s (.intro t (.intro ok (.intro l (.intro r (.intro q
      (.intro eg (.intro eh (.intro es (.intro et (.intro ex (.intro ey ew))))))))))))) := ih N en
    let .intro J (.intro K (.intro j (.intro k (.intro m
      (.intro ej (.intro ev (.intro sk (.intro sh (.intro em real))))))))) := recoverMap map N en
    cases data_inj (eg.symm.trans ej)
    cases data_inj (eh.symm.trans ev)
    subst_vars
    have el := Specification.Indexed.Action.functional left (Action.runTerm real l)
    have er := Specification.Indexed.Action.functional right (Action.runTerm real r)
    subst_vars
    exact .intro K (.intro k (.intro s (.intro t (.intro ok
      (.intro (subst m.terms l) (.intro (subst m.terms r) (.intro (.transport m q)
        (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl rfl)))))))))))))

theorem apart_iff (g : Scoped.History S N G) (ok : List.Mem s N)
    (l : Tm S G s) (r : Tm S G t) (w : Bits) :
    Query (Terms.signature S) (apart (data N) (data G) (data g)
      (data s) (data t) (data l) (data r) w) <-> exists q : ApartTree g ok l r, w = data q := by
  rw [fresh_iff]
  constructor
  . intro p
    let .intro J (.intro j (.intro i (.intro k (.intro _ (.intro x (.intro y (.intro q
      (.intro eg (.intro eh (.intro es (.intro et (.intro ex (.intro ey ew))))))))))))) :=
      recover p N rfl
    cases data_inj eg
    cases data_inj eh
    cases data_inj es
    cases data_inj et
    cases data_inj ex
    cases data_inj ey
    exact .intro q ew
  . intro p
    let .intro q eq := p
    subst w
    exact encode q

end Logic.Reasoning.Adequacy.Quantified.Freshness
