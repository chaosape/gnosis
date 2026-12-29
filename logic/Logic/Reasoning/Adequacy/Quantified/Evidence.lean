import Logic.Reasoning.Specification.Indexed.Evidence
import Logic.Reasoning.Adequacy.Quantified.Freshness

/-! Exact pure proof reconstruction. The list of assumptions is fixed
throughout the proof, including both branches of transitivity. -/
namespace Logic.Reasoning.Adequacy.Quantified.Evidence
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Specification.Indexed Specification.Indexed.Evidence
open BinderTrial (Bits)
open Basics (data_inj uncons)

variable {S : Logic.HigherOrder.Signature} {N G : List (Ty S.arity)}
  {h : Scoped.History S N G} {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G}
  {n g k l s t x y w : Bits}
local notation "Tm" => Logic.HigherOrder.Term

set_option maxHeartbeats 1500000

theorem fork_inj {x y u v : Bits} (e : fork x y = fork u v) : x = u /\ y = v :=
  .intro (Bits.pair.inj (Bits.pair.inj e).1).2 (Bits.pair.inj e).2

theorem equalParts (eq : equal s x y = data f) :
    exists a, exists u v : Tm S G a, f = .equal u v /\ s = data a /\ x = data u /\ y = data v := by
  cases f with
  | equal u v =>
    have p := fork_inj (fork_inj eq).2
    exact .intro _ (.intro u (.intro v (.intro rfl (.intro p.1 (fork_inj p.2)))))
  | fresh => cases eq

theorem freshParts (eq : fresh s t x y = data f) :
    exists a b, exists ok : List.Mem a N, exists u : Tm S G a, exists v : Tm S G b,
      f = .fresh ok u v /\ s = data a /\ t = data b /\ x = data u /\ y = data v := by
  cases f with
  | equal => cases eq
  | fresh ok u v =>
    have p := fork_inj (fork_inj eq).2
    have q := fork_inj p.2
    exact .intro _ (.intro _ (.intro ok (.intro u (.intro v
      (.intro rfl (.intro p.1 (.intro q.1 (fork_inj q.2))))))))

theorem member {X : Type} [Codec X] [DecidableEq X] {a : X} {l : List X} (i : Member a l) :
    Position (data l) (data a) (data i) := by
  induction i with
  | head => exact .head
  | tail _ ih => exact .tail ih

theorem recoverMember {X : Type} [Codec X] [DecidableEq X] (p : Position l x w) :
    forall xs : List X, l = data xs -> exists a, exists i : Member a xs, x = data a /\ w = data i := by
  induction p with
  | head =>
    intro xs eq
    let .intro a (.intro ys (.intro e (.intro ea ey))) := uncons eq
    subst_vars
    exact .intro a (.intro .head (.intro rfl rfl))
  | tail _ ih =>
    intro xs eq
    let .intro b (.intro ys (.intro e (.intro eb ey))) := uncons eq
    let .intro a (.intro i (.intro ea ei)) := ih ys ey
    subst_vars
    exact .intro a (.intro (.tail i) (.intro rfl rfl))

theorem encode (p : FactTree h fs f) (ok : p.check = true) :
    Proof (Terms.signature S) (data N) (data G) (data h) (data fs) (data f) (data p) := by
  induction p with
  | hyp i => exact .hyp (member i)
  | @convert a u v =>
    exact .convert ((Terms.type_iff S.arity _).mpr (.intro a rfl))
      (Conversion.encode ((checkBetaEta_iff u v).mp ok))
  | symm _ ih => exact .symm (ih ok)
  | trans _ _ ih jh =>
    have e := Bool.and_eq_true_iff.mp ok
    exact .trans (ih e.1) (jh e.2)
  | @congr _ _ b u v _ ih =>
    exact .congr (ih ok) (Terms.encodeTerm b) (Action.runTerm (Action.plug u) b)
      (Action.runTerm (Action.plug v) b)
  | history d => exact .history (Freshness.encode d)
  | freshCongr _ _ _ ih jh kh =>
    have e := Bool.and_eq_true_iff.mp ok
    have d := Bool.and_eq_true_iff.mp e.1
    exact .freshCongr (ih d.1) (jh d.2) (kh e.2)

theorem recover (p : Proof (Terms.signature S) n g k l x w) :
    forall {N G} (h : Scoped.History S N G) (fs : List (Equational.Fact S N G)),
      n = data N -> g = data G -> k = data h -> l = data fs ->
      exists f, exists q : FactTree h fs f, x = data f /\ w = data q /\ q.check = true := by
  induction p with
  | hyp i =>
    intro N G h fs en eg ek el
    let .intro f (.intro pos (.intro ef ei)) := recoverMember i fs el
    subst_vars
    exact .intro f (.intro (.hyp pos) (.intro rfl (.intro rfl rfl)))
  | convert ty conv =>
    intro N G h fs en eg ek el
    let .intro a ea := (Terms.type_iff S.arity _).mp ty
    let .intro u (.intro v (.intro eu (.intro ev q))) := Conversion.recover conv G a eg ea
    subst_vars
    exact .intro _ (.intro (.convert u v) (.intro rfl (.intro rfl ((checkBetaEta_iff _ _).mpr q))))
  | symm _ ih =>
    intro N G h fs en eg ek el
    let .intro f (.intro q (.intro e (.intro ew ok))) := ih h fs en eg ek el
    let .intro a (.intro u (.intro v (.intro ef (.intro ea (.intro eu ev))))) := equalParts e
    subst_vars
    exact .intro _ (.intro (.symm q) (.intro rfl (.intro rfl ok)))
  | trans _ _ ih jh =>
    intro N G h fs en eg ek el
    let .intro f (.intro q (.intro e (.intro ew oq))) := ih h fs en eg ek el
    let .intro j (.intro r (.intro d (.intro er orr))) := jh h fs en eg ek el
    let .intro a (.intro u (.intro v (.intro ef (.intro ea (.intro eu ev))))) := equalParts e
    let .intro b (.intro i (.intro z (.intro ej (.intro eb (.intro ei ez))))) := equalParts d
    cases data_inj (ea.symm.trans eb)
    cases data_inj (ev.symm.trans ei)
    subst_vars
    exact .intro _ (.intro (.trans q r) (.intro rfl (.intro rfl (Bool.and_eq_true_iff.mpr (.intro oq orr)))))
  | congr _ typed left right ih =>
    intro N G h fs en eg ek el
    let .intro f (.intro q (.intro e (.intro ew ok))) := ih h fs en eg ek el
    let .intro a (.intro u (.intro v (.intro ef (.intro ea (.intro eu ev))))) := equalParts e
    subst_vars
    let .intro b (.intro body (.intro eb et)) := Terms.recoverTerm S typed (a :: G) rfl
    subst_vars
    have l := Specification.Indexed.Action.functional left (Action.runTerm (Action.plug u) body)
    have r := Specification.Indexed.Action.functional right (Action.runTerm (Action.plug v) body)
    subst_vars
    exact .intro _ (.intro (.congr body q) (.intro rfl (.intro rfl ok)))
  | history d =>
    intro N G h fs en eg ek el
    let .intro J (.intro j (.intro a (.intro b (.intro ok (.intro u (.intro v (.intro p
      (.intro eG (.intro eh (.intro es (.intro et (.intro ex (.intro ey ew))))))))))))) :=
      Freshness.recover d N en
    cases data_inj (eg.symm.trans eG)
    cases data_inj (ek.symm.trans eh)
    subst_vars
    exact .intro _ (.intro (.history p) (.intro rfl (.intro rfl rfl)))
  | freshCongr _ _ _ ih jh kh =>
    intro N G h fs en eg ek el
    let .intro f (.intro q (.intro e (.intro ew oq))) := ih h fs en eg ek el
    let .intro j (.intro r (.intro d (.intro er orr))) := jh h fs en eg ek el
    let .intro o (.intro p (.intro eh (.intro ep op))) := kh h fs en eg ek el
    let .intro a (.intro u (.intro v (.intro ef (.intro ea (.intro eu ev))))) := equalParts e
    let .intro b (.intro i (.intro z (.intro ej (.intro eb (.intro ei ez))))) := equalParts d
    let .intro c (.intro m (.intro ok (.intro y (.intro w
      (.intro eo (.intro ec (.intro em (.intro ey eW)))))))) := freshParts eh
    cases data_inj (ea.symm.trans ec)
    cases data_inj (eb.symm.trans em)
    cases data_inj (eu.symm.trans ey)
    cases data_inj (ei.symm.trans eW)
    subst_vars
    exact .intro _ (.intro (.freshCongr q r p) (.intro rfl (.intro rfl
      (Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mpr (.intro oq orr)) op)))))

theorem raw_iff (h : Scoped.History S N G) (fs : List (Equational.Fact S N G)) (x w : Bits) :
    Query (Terms.signature S) (proof (data N) (data G) (data h) (data fs) x w) <->
      exists f, exists q : FactTree h fs f, x = data f /\ w = data q /\ q.check = true := by
  rw [proof_iff]
  refine Iff.intro (fun p => recover p h fs rfl rfl rfl rfl) ?_
  intro r
  let .intro f (.intro q (.intro e (.intro ew ok))) := r
  subst x w
  exact encode q ok

theorem encodeConflict (p : ConflictTree h fs) (ok : p.check = true) :
    Conflict (Terms.signature S) (data N) (data G) (data h) (data fs) (data p) := by
  cases p with | mk _ _ _ q => exact .conflict (encode q ok)

theorem recoverConflict (p : Conflict (Terms.signature S) (data N) (data G) (data h) (data fs) w) :
    exists q : ConflictTree h fs, w = data q /\ q.check = true := by
  cases p with
  | conflict p =>
    let .intro f (.intro q (.intro eq (.intro ew oq))) := recover p h fs rfl rfl rfl rfl
    let .intro c (.intro m (.intro ok (.intro y (.intro w
      (.intro eo (.intro ec (.intro em (.intro ey eW)))))))) := freshParts eq
    cases data_inj (ec.symm.trans em)
    cases data_inj (ey.symm.trans eW)
    subst_vars
    exact .intro (.mk c ok y q) (.intro rfl oq)

end Logic.Reasoning.Adequacy.Quantified.Evidence
