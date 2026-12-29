import Logic.Reasoning.Adequacy.Quantified.Representation
import Logic.Reasoning.Specification.Indexed.Basics

/-! Reconstruct typed certificates from raw evidence *proved in R*.
The permutation lemma starts at the known conclusion, so the hidden
source of an exchange is justified before checking its child. -/

namespace Logic.Reasoning.Adequacy.Quantified

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

namespace Basics
open Specification.Indexed Specification.Indexed.Basics
open BinderTrial (Bits)
variable {X : Type} [Codec X]

theorem data_inj : Function.Injective (data (X := X)) := by
  intro x y h
  apply Option.some.inj
  rw [<- roundTrip x, <- roundTrip y]
  have k := congrArg recover h
  unfold data at k
  rw [recover_tree, recover_tree] at k
  rw [k]

theorem uncons {a g : Bits} {xs : List X} (eq : fork a g = data xs) :
    exists x : X, exists ys : List X, xs = x :: ys /\ a = data x /\ g = data ys := by
  cases xs with
  | nil => cases eq
  | cons x xs =>
    change Bits.pair (.pair .tip a) g = Bits.pair (.pair .tip (data x)) (data xs) at eq
    have h := Bits.pair.inj eq
    exact Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro (Bits.pair.inj h.1).2 h.2)))

theorem encodeJoin (xs ys : List X) : Join (data xs) (data ys) (data (xs ++ ys)) := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih => exact .cons _ _ _ (data x) ih

theorem join_unique {g d x y : Bits} (a : Specification.Indexed.Basics.Join g d x)
    (b : Specification.Indexed.Basics.Join g d y) : x = y := by
  induction a generalizing y with
  | nil => cases b; rfl
  | cons _ _ _ _ _ ih =>
    cases b with
    | cons _ _ _ _ t => rw [ih t]

theorem splitJoin {g d k : Bits} (p : Join g d k) (zs : List X) (eq : k = data zs) :
    exists xs ys : List X, zs = xs ++ ys /\ g = data xs /\ d = data ys := by
  induction p generalizing zs with
  | nil d => exact Exists.intro [] (Exists.intro zs (And.intro rfl (And.intro rfl eq)))
  | cons g d k a _ ih =>
    cases uncons eq; rename_i x h
    cases h; rename_i vs h
    cases ih vs h.2.2; rename_i xs q
    cases q; rename_i ys q
    rw [h.1, h.2.1, q.1, q.2.1, q.2.2]
    exact Exists.intro (x :: xs) (Exists.intro ys (And.intro rfl (And.intro rfl rfl)))

variable [DecidableEq X]

theorem permEncode {xs ys : List X} (p : Permutation xs ys) :
    Exchange (data xs) (data ys) (data p) := by
  induction p with
  | nil => exact .nil
  | cons a p ih => exact .keep _ _ _ (data a) ih
  | swap a b xs => exact .swap (data b) (data a) (data xs)
  | trans _ _ ih jh => exact .trans _ _ _ _ _ ih jh

theorem permRecover {g d w : Bits} (p : Exchange g d w) (ys : List X) (eq : d = data ys) :
    exists xs : List X, exists e : Permutation xs ys, g = data xs /\ w = data e := by
  induction p generalizing ys with
  | nil =>
    have k : ([] : List X) = ys := data_inj eq
    subst ys
    exact Exists.intro [] (Exists.intro .nil (And.intro rfl rfl))
  | keep g d w a _ ih =>
    cases uncons eq; rename_i x h
    cases h; rename_i vs h
    cases ih vs h.2.2; rename_i us k
    cases k; rename_i t ht
    rw [h.1, h.2.1, h.2.2, ht.1, ht.2]
    exact Exists.intro (x :: us) (Exists.intro (.cons x t) (And.intro rfl rfl))
  | swap b a g =>
    cases uncons eq; rename_i x h
    cases h; rename_i vs h
    cases uncons h.2.2; rename_i y k
    cases k; rename_i us k
    rw [h.1, h.2.1, k.1, k.2.1, k.2.2]
    exact Exists.intro _ (Exists.intro (.swap x y us) (And.intro rfl rfl))
  | trans g d u k v _ _ ih jh =>
    cases jh ys eq; rename_i mid h
    cases h; rename_i right hr
    cases ih mid hr.1; rename_i xs l
    cases l; rename_i left hl
    rw [hr.1, hr.2, hl.1, hl.2]
    exact Exists.intro _ (Exists.intro (.trans left right) (And.intro rfl rfl))

theorem permutation_iff {xs ys : List X} (w : Bits) :
    Specification.Indexed.Basics.Holds (exchange (data xs) (data ys) w) <->
      exists e : Permutation xs ys, w = data e := by
  rw [exchange_iff]
  constructor
  next =>
    intro h
    cases permRecover h ys rfl; rename_i zs hz
    cases hz; rename_i p hp
    have eq := data_inj hp.1
    subst zs
    exact Exists.intro _ hp.2
  next =>
    intro h
    cases h; rename_i p hp
    rw [hp]; exact permEncode p

variable {S : Logic.HigherOrder.Signature} {N : List (Ty S.arity)}
  {P : List (List (Ty S.arity))} {G : List (Ty S.arity)} {h : History S N P G}
  {m : Logic.Mode} {g : Binding.Quantified.Context S N P G} {a : Binding.Formula S N P G}

theorem unTensor {x y : Bits}
    (e : binary 2 x y = data a) :
    exists l r : Binding.Formula S N P G, a = .tensor l r /\ x = data l /\ y = data r := by
  cases a with
  | tensor l r =>
    change fork (leaf 2) (fork x y) = fork (leaf 2) (fork (data l) (data r)) at e
    have k := Bits.pair.inj (Bits.pair.inj e).2
    exact Exists.intro l (Exists.intro r (And.intro rfl (And.intro (Bits.pair.inj k.1).2 k.2)))
  | _ => cases e

theorem unLolli {x y : Bits}
    (e : binary 3 x y = data a) :
    exists l r : Binding.Formula S N P G, a = .lolli l r /\ x = data l /\ y = data r := by
  cases a with
  | lolli l r =>
    change fork (leaf 3) (fork x y) = fork (leaf 3) (fork (data l) (data r)) at e
    have k := Bits.pair.inj (Bits.pair.inj e).2
    exact Exists.intro l (Exists.intro r (And.intro rfl (And.intro (Bits.pair.inj k.1).2 k.2)))
  | _ => cases e

theorem unConj {x y : Bits}
    (e : binary 4 x y = data a) :
    exists l r : Binding.Formula S N P G, a = .conj l r /\ x = data l /\ y = data r := by
  cases a with
  | conj l r =>
    change fork (leaf 4) (fork x y) = fork (leaf 4) (fork (data l) (data r)) at e
    have k := Bits.pair.inj (Bits.pair.inj e).2
    exact Exists.intro l (Exists.intro r (And.intro rfl (And.intro (Bits.pair.inj k.1).2 k.2)))
  | _ => cases e

theorem unPlus {x y : Bits}
    (e : binary 5 x y = data a) :
    exists l r : Binding.Formula S N P G, a = .plus l r /\ x = data l /\ y = data r := by
  cases a with
  | plus l r =>
    change fork (leaf 5) (fork x y) = fork (leaf 5) (fork (data l) (data r)) at e
    have k := Bits.pair.inj (Bits.pair.inj e).2
    exact Exists.intro l (Exists.intro r (And.intro rfl (And.intro (Bits.pair.inj k.1).2 k.2)))
  | _ => cases e

theorem unBox {x : Bits} (e : boxed x = data a) :
    exists b : Binding.Formula S N P G, a = .bang b /\ x = data b := by
  cases a with
  | bang b => exact Exists.intro b (And.intro rfl (Bits.pair.inj e).2)
  | _ => cases e

theorem reuseData (xs : Binding.Quantified.Context S N P G) :
    Reuse (data xs) <-> reusable xs = true :=
  (Specification.Indexed.reuse_iff _).symm.trans ((reusableInR xs).trans (reusable_iff xs).symm)

inductive Included (m : Logic.Mode) (h : History S N P G) :
    {g : Binding.Quantified.Context S N P G} -> {a : Binding.Formula S N P G} ->
    Tree m h g a -> Prop where
  | identity (b : Binding.Formula S N P G) : Included m h (Tree.id (A := b))
  | unitR : Included m h Tree.oneR
  | unitL {l c} {t : Tree m h l c} : Included m h t -> Included m h (.oneL t)
  | exchange {l d c} (w : Permutation l d) {t : Tree m h l c} :
      Included m h t -> Included m h (.exchange w t)
  | tensorR {l r c b} {p : Tree m h l c} {q : Tree m h r b} :
      Included m h p -> Included m h q -> Included m h (.tensorR p q)
  | tensorL {l c x y} {p : Tree m h (x :: y :: l) c} :
      Included m h p -> Included m h (.tensorL p)
  | lolliR {l x y} {p : Tree m h (x :: l) y} : Included m h p -> Included m h (.lolliR p)
  | lolliL {l r x y c} {p : Tree m h l x} {q : Tree m h (y :: r) c} :
      Included m h p -> Included m h q -> Included m h (.lolliL p q)
  | withR {l x y} {p : Tree m h l x} {q : Tree m h l y} :
      Included m h p -> Included m h q -> Included m h (.withR p q)
  | withL1 {l x c} (y : Binding.Formula S N P G) {p : Tree m h (x :: l) c} :
      Included m h p -> Included m h (.withL1 (B := y) p)
  | withL2 {l y c} (x : Binding.Formula S N P G) {p : Tree m h (y :: l) c} :
      Included m h p -> Included m h (.withL2 (A := x) p)
  | plusR1 {l x} (y : Binding.Formula S N P G) {p : Tree m h l x} :
      Included m h p -> Included m h (.plusR1 (B := y) p)
  | plusR2 {l y} (x : Binding.Formula S N P G) {p : Tree m h l y} :
      Included m h p -> Included m h (.plusR2 (A := x) p)
  | plusL {l x y c} {p : Tree m h (x :: l) c} {q : Tree m h (y :: l) c} :
      Included m h p -> Included m h q -> Included m h (.plusL p q)
  | topR (l : Binding.Quantified.Context S N P G) : Included m h (.topR (Gamma := l))
  | zeroL (l : Binding.Quantified.Context S N P G) (c : Binding.Formula S N P G) :
      Included m h (.zeroL (Gamma := l) (C := c))
  | promote {l x} (ok : reusable l = true) {p : Tree m h l x} :
      Included m h p -> Included m h (.promote p)
  | derelict {l x c} {p : Tree m h (x :: l) c} : Included m h p -> Included m h (.derelict p)
  | weaken {l c} (x : Binding.Formula S N P G) {p : Tree m h l c} :
      Included m h p -> Included m h (.weaken (A := x) p)
  | contract {l x c} {p : Tree m h (.bang x :: .bang x :: l) c} :
      Included m h p -> Included m h (.contract p)

theorem encodeTree {t : Tree m h g a} (sub : Included m h t) :
    Check (data g) (data a) (data t) := by
  induction sub with
  | identity b => exact .identity (data b)
  | unitR => exact .unitR
  | unitL _ ih => exact .unitL _ _ _ ih
  | exchange w _ ih => exact .reorder _ _ _ _ _ (permEncode w) ih
  | @tensorR l r _ _ _ _ _ _ ih jh =>
    exact .tensorR _ _ _ _ _ _ _ ih jh (encodeJoin l r)
  | @tensorL l _ x y _ _ ih => exact .tensorL (data x) (data y) (data l) _ _ ih
  | @lolliR l x _ _ _ ih => exact .lolliR (data x) (data l) _ _ ih
  | @lolliL l r _ y _ _ _ _ _ ih jh =>
    exact .lolliL _ _ _ (data y) (data r) _ _ _ ih jh (encodeJoin l r)
  | withR _ _ ih jh => exact .withR _ _ _ _ _ ih jh
  | @withL1 l x _ y _ _ ih => exact .withL1 (data x) (data l) _ _ (data y) ih
  | @withL2 l y _ x _ _ ih => exact .withL2 (data y) (data l) _ _ (data x) ih
  | plusR1 y _ ih => exact .plusR1 _ _ _ (data y) ih
  | plusR2 x _ ih => exact .plusR2 _ _ _ (data x) ih
  | @plusL l x y _ _ _ _ _ ih jh => exact .plusL (data x) (data l) _ _ (data y) _ ih jh
  | topR l => exact .topR (data l)
  | zeroL l c => exact .zeroL (data l) (data c)
  | promote ok _ ih => exact .promote _ _ _ ((reuseData _).mpr ok) ih
  | @derelict l x _ _ _ ih => exact .derelict (data x) (data l) _ _ ih
  | weaken x _ ih => exact .weaken _ _ _ (data x) ih
  | @contract l x _ _ _ ih => exact .contract (data x) (data l) _ _ ih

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

theorem recoverTree (m : Logic.Mode) (h : History S N P G)
    {u v w : Bits} (p : Check u v w)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G)
    (ctx : u = data g) (goal : v = data a) :
    exists t : Tree m h g a, Included m h t /\ w = data t := by
  induction p generalizing g a with
  | identity b =>
    subst b
    have eq : [a] = g := data_inj ctx
    subst g
    exact Exists.intro .id (And.intro (.identity _) rfl)
  | unitR =>
    have eg : ([] : Binding.Quantified.Context S N P G) = g := data_inj ctx
    have ea : (.fixed .one : Binding.Formula S N P G) = a := data_inj goal
    subst g a
    exact Exists.intro .oneR (And.intro .unitR rfl)
  | unitL x c t _ ih =>
    cases uncons ctx; rename_i b k
    cases k; rename_i xs k
    have eq : (.fixed .one : Binding.Formula S N P G) = b := data_inj k.2.1
    cases ih xs a k.2.2 goal; rename_i child hc
    rw [k.1, <- eq, k.2.2, goal, hc.2]
    exact Exists.intro (.oneL child) (And.intro (.unitL hc.1) rfl)
  | reorder x y z c t perm _ ih =>
    cases permRecover perm g ctx; rename_i xs k
    cases k; rename_i witness hw
    cases ih xs a hw.1 goal; rename_i child hc
    rw [hw.1, hw.2, ctx, goal, hc.2]
    exact Exists.intro (.exchange witness child) (And.intro (.exchange witness hc.1) rfl)
  | tensorR gRaw aRaw tRaw dRaw bRaw uRaw kRaw _ _ side ih0 ih1 =>
    cases splitJoin side g ctx; rename_i l js
    cases js; rename_i r js
    cases unTensor goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 l x js.2.1 hxy.2.1; rename_i t0 ht0
    cases ih1 r y js.2.2 hxy.2.2; rename_i t1 ht1
    rw [js.1, js.2.1, js.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.tensorR t0 t1) (And.intro (.tensorR ht0.1 ht1.1) rfl)
  | tensorL aRaw bRaw gRaw cRaw tRaw _ ih0 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unTensor ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw (fork bRaw gRaw) = data (x :: y :: tail) := by
      rw [hxy.2.1, hxy.2.2, ch.2.2]; rfl
    cases ih0 (x :: y :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.tensorL t0) (And.intro (.tensorL ht0.1) rfl)
  | lolliR aRaw gRaw bRaw tRaw _ ih0 =>
    cases unLolli goal; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw gRaw = data (x :: g) := by
      rw [hxy.2.1, ctx]; rfl
    cases ih0 (x :: g) y childCtx hxy.2.2; rename_i t0 ht0
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.lolliR t0) (And.intro (.lolliR ht0.1) rfl)
  | lolliL gRaw aRaw tRaw bRaw dRaw cRaw uRaw kRaw _ _ side ih0 ih1 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases splitJoin side tail ch.2.2; rename_i l js
    cases js; rename_i r js
    cases unLolli ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 l x js.2.1 hxy.2.1; rename_i t0 ht0
    have childCtx : fork bRaw dRaw = data (y :: r) := by
      rw [hxy.2.2, js.2.2]; rfl
    cases ih1 (y :: r) a childCtx goal; rename_i t1 ht1
    rw [ch.1, goal, js.1, js.2.1, js.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.lolliL t0 t1) (And.intro (.lolliL ht0.1 ht1.1) rfl)
  | withR gRaw aRaw tRaw bRaw uRaw _ _ ih0 ih1 =>
    cases unConj goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 g x ctx hxy.2.1; rename_i t0 ht0
    cases ih1 g y ctx hxy.2.2; rename_i t1 ht1
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.withR t0 t1) (And.intro (.withR ht0.1 ht1.1) rfl)
  | withL1 aRaw gRaw cRaw tRaw bRaw _ ih0 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unConj ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw gRaw = data (x :: tail) := by
      rw [hxy.2.1, ch.2.2]; rfl
    cases ih0 (x :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.withL1 t0) (And.intro (.withL1 y ht0.1) rfl)
  | withL2 bRaw gRaw cRaw tRaw aRaw _ ih0 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unConj ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork bRaw gRaw = data (y :: tail) := by
      rw [hxy.2.2, ch.2.2]; rfl
    cases ih0 (y :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.withL2 t0) (And.intro (.withL2 x ht0.1) rfl)
  | plusR1 gRaw aRaw tRaw bRaw _ ih0 =>
    cases unPlus goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 g x ctx hxy.2.1; rename_i t0 ht0
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.plusR1 t0) (And.intro (.plusR1 y ht0.1) rfl)
  | plusR2 gRaw bRaw tRaw aRaw _ ih0 =>
    cases unPlus goal; rename_i x hxy
    cases hxy; rename_i y hxy
    cases ih0 g y ctx hxy.2.2; rename_i t0 ht0
    rw [ctx, hxy.1, hxy.2.1, hxy.2.2, ht0.2]
    exact Exists.intro (.plusR2 t0) (And.intro (.plusR2 x ht0.1) rfl)
  | plusL aRaw gRaw cRaw tRaw bRaw uRaw _ _ ih0 ih1 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unPlus ch.2.1; rename_i x hxy
    cases hxy; rename_i y hxy
    have childCtx : fork aRaw gRaw = data (x :: tail) := by
      rw [hxy.2.1, ch.2.2]; rfl
    cases ih0 (x :: tail) a childCtx goal; rename_i t0 ht0
    have childCtx : fork bRaw gRaw = data (y :: tail) := by
      rw [hxy.2.2, ch.2.2]; rfl
    cases ih1 (y :: tail) a childCtx goal; rename_i t1 ht1
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2.1, hxy.2.2, ht0.2, ht1.2]
    exact Exists.intro (.plusL t0 t1) (And.intro (.plusL ht0.1 ht1.1) rfl)
  | topR gRaw =>
    have he : a = (.fixed .top : Binding.Formula S N P G) := Eq.symm (data_inj goal)
    rw [ctx, he]
    exact Exists.intro (.topR) (And.intro (.topR g) rfl)
  | zeroL gRaw cRaw =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    have he : head = (.fixed .zero : Binding.Formula S N P G) := Eq.symm (data_inj ch.2.1)
    rw [ch.1, goal, ch.2.2, he]
    exact Exists.intro (.zeroL) (And.intro (.zeroL tail a) rfl)
  | promote gRaw aRaw tRaw side _ ih1 =>
    cases unBox goal; rename_i x hxy
    cases ih1 g x ctx hxy.2; rename_i t1 ht1
    rw [ctx] at side
    rw [ctx, hxy.1, hxy.2, ht1.2]
    exact Exists.intro (.promote t1) (And.intro (.promote ((reuseData g).mp side) ht1.1) rfl)
  | derelict aRaw gRaw cRaw tRaw _ ih0 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unBox ch.2.1; rename_i x hxy
    have childCtx : fork aRaw gRaw = data (x :: tail) := by
      rw [hxy.2, ch.2.2]; rfl
    cases ih0 (x :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2, ht0.2]
    exact Exists.intro (.derelict t0) (And.intro (.derelict ht0.1) rfl)
  | weaken gRaw cRaw tRaw aRaw _ ih0 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unBox ch.2.1; rename_i x hxy
    cases ih0 tail a ch.2.2 goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2, ht0.2]
    exact Exists.intro (.weaken t0) (And.intro (.weaken x ht0.1) rfl)
  | contract aRaw gRaw cRaw tRaw _ ih0 =>
    cases uncons ctx; rename_i head ch
    cases ch; rename_i tail ch
    cases unBox ch.2.1; rename_i x hxy
    have childCtx : fork (boxed aRaw) (fork (boxed aRaw) gRaw) = data (.bang x :: .bang x :: tail) := by
      rw [hxy.2, ch.2.2]; rfl
    cases ih0 (.bang x :: .bang x :: tail) a childCtx goal; rename_i t0 ht0
    rw [ch.1, goal, ch.2.2, hxy.1, hxy.2, ht0.2]
    exact Exists.intro (.contract t0) (And.intro (.contract ht0.1) rfl)

theorem raw_iff (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) (w : Bits) :
    Specification.Indexed.Basics.Holds (checks (data g) (data a) w) <->
      exists t : Tree m h g a, Included m h t /\ w = data t := by
  rw [checks_iff]
  constructor
  next => exact fun p => recoverTree m h p g a rfl rfl
  next =>
    intro p
    cases p; rename_i t ht
    rw [ht.2]; exact encodeTree ht.1

theorem internal_iff (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G) :
    Specification.Indexed.Basics.Holds (derivable (data g) (data a)) <->
      exists t : Tree m h g a, Included m h t := by
  rw [derivable_iff]
  constructor
  next =>
    intro p
    cases p; rename_i w hw
    cases recoverTree m h hw g a rfl rfl; rename_i t ht
    exact Exists.intro t ht.1
  next =>
    intro p
    cases p; rename_i t ht
    exact Exists.intro (data t) (encodeTree ht)

theorem includedSound (m : Logic.Mode) (h : History S N P G)
    (g : Binding.Quantified.Context S N P G) (a : Binding.Formula S N P G)
    (p : Specification.Indexed.Basics.Holds (derivable (data g) (data a))) :
    Binding.Quantified.Derives m h g a := by
  cases (internal_iff m h g a).mp p; rename_i t ht
  exact t.sound (includedAccepted ht)

/-- The scope of this first raw check is syntactic. It is determined
by every tag in the supplied tree, independently of its verdict. -/
def supported {m P G h g a} :
    Tree (S := S) (N := N) m (P := P) (G := G) h g a -> Bool
  | .id | .oneR | .topR | .zeroL => true
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p
  | .withL1 p | .withL2 p | .plusR1 p | .plusR2 p
  | .promote p | .derelict p | .weaken p | .contract p => supported p
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => supported p && supported q
  | _ => false

theorem included_iff (t : Tree m h g a) :
    Included m h t <-> supported t = true /\ t.check = true := by
  constructor
  next =>
    intro p
    refine And.intro ?_ (includedAccepted p)
    induction p with
    | identity | unitR | topR | zeroL => rfl
    | tensorR _ _ ih jh | lolliL _ _ ih jh | withR _ _ ih jh | plusL _ _ ih jh =>
      exact Bool.and_eq_true_iff.mpr (And.intro ih jh)
    | tensorL _ ih | lolliR _ ih | withL1 _ _ ih | withL2 _ _ ih | plusR1 _ _ ih
    | plusR2 _ _ ih | derelict _ ih | weaken _ _ ih | contract _ ih | unitL _ ih
    | exchange _ _ ih | promote _ _ ih => exact ih
  next =>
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
      have k := Bool.and_eq_true_iff.mp p.2
      exact .promote k.1 (ih (And.intro p.1 k.2))
    | tensorR _ _ ih jh =>
      have k := Bool.and_eq_true_iff.mp p.1
      have v := Bool.and_eq_true_iff.mp p.2
      exact .tensorR (ih (And.intro k.1 v.1)) (jh (And.intro k.2 v.2))
    | lolliL _ _ ih jh =>
      have k := Bool.and_eq_true_iff.mp p.1
      have v := Bool.and_eq_true_iff.mp p.2
      exact .lolliL (ih (And.intro k.1 v.1)) (jh (And.intro k.2 v.2))
    | withR _ _ ih jh =>
      have k := Bool.and_eq_true_iff.mp p.1
      have v := Bool.and_eq_true_iff.mp p.2
      exact .withR (ih (And.intro k.1 v.1)) (jh (And.intro k.2 v.2))
    | plusL _ _ ih jh =>
      have k := Bool.and_eq_true_iff.mp p.1
      have v := Bool.and_eq_true_iff.mp p.2
      exact .plusL (ih (And.intro k.1 v.1)) (jh (And.intro k.2 v.2))
    | _ => cases p.1

theorem checkTree_iff (t : Tree m h g a) :
    Specification.Indexed.Basics.Holds (checks (data g) (data a) (data t)) <->
      supported t = true /\ t.check = true := by
  rw [raw_iff m h, <- included_iff]
  constructor
  next =>
    intro k
    cases k; rename_i u hu
    rw [data_inj hu.2]; exact hu.1
  next => exact fun p => Exists.intro t (And.intro p rfl)

end Basics

end Logic.Reasoning.Adequacy.Quantified
