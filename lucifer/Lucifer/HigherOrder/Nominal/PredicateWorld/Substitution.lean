import Lucifer.HigherOrder.Nominal.PredicateWorld.History

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Slot Valuation valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q R : List (List (Ty S.arity))} {G H J : List (Ty S.arity)}

def dropTerm (M : Scoped.SupportedModel S N) (s : Ty S.arity) :
    Map (environmentSpace M P (s :: G)) (environmentSpace M P G) where
  toFun := fun x => (x.1,x.2.2)
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def headTerm (M : Scoped.SupportedModel S N) (s : Ty S.arity) :
    Map (environmentSpace M P (s :: G)) (M.types.interp s) where
  toFun := fun x => x.2.1
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def dropPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) :
    Map (environmentSpace M (K :: P) G) (environmentSpace M P G) :=
  ((predicateTail M).compose (Map.first _ _)).pair (Map.second _ _)

def headPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) :
    Map (environmentSpace M (K :: P) G) (predicateSpace M K) :=
  (Slot.project (predicateSpace M) .here).compose (Map.first _ _)

def liftTerm (M : Scoped.SupportedModel S N) (s : Ty S.arity)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    Map (environmentSpace M Q (s :: H)) (environmentSpace M P (s :: G)) :=
  let base := f.compose (dropTerm M s)
  ((Map.first _ _).compose base).pair ((headTerm M s).pair ((Map.second _ _).compose base))

def assignPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (f : Map (environmentSpace M Q H) (environmentSpace M P G))
    (v : Map (environmentSpace M Q H) (predicateSpace M K)) :
    Map (environmentSpace M Q H) (environmentSpace M (K :: P) G) :=
  ((predicateCons M).compose (v.pair ((Map.first _ _).compose f))).pair ((Map.second _ _).compose f)

def liftPredicate (M : Scoped.SupportedModel S N) (K : List (Ty S.arity))
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) :
    Map (environmentSpace M (K :: Q) H) (environmentSpace M (K :: P) G) :=
  assignPredicate M K (f.compose (dropPredicate M K)) (headPredicate M K)

/-- Preservation is a semantic property of a concrete environment map.
    The constructors below prove it, rather than adding new proof rules. -/
def Preserves (M : Scoped.SupportedModel S N) (h : History S N P G) (k : History S N Q H)
    (f : Map (environmentSpace M Q H) (environmentSpace M P G)) : Prop :=
  forall rho env, Legal M k rho env -> Legal M h (f.toFun (rho,env)).1 (f.toFun (rho,env)).2

theorem identityPreserves (M : Scoped.SupportedModel S N) (h : History S N P G) :
    Preserves M h h (Map.identity _) := fun _ _ h => h

theorem composePreserves (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    {f : Map (environmentSpace M Q H) (environmentSpace M P G)} {g : Map (environmentSpace M R J) (environmentSpace M Q H)}
    (hf : Preserves M h k f) (hg : Preserves M k l g) : Preserves M h l (f.compose g) :=
  fun rho env legal => hf _ _ (hg rho env legal)

theorem ordinaryDropPreserves (M : Scoped.SupportedModel S N) (h : History S N P G) (s : Ty S.arity) :
    Preserves M h (.ordinary s h) (dropTerm M s) := fun _ _ h => h

theorem freshDropPreserves (M : Scoped.SupportedModel S N) (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) :
    Preserves M h (.fresh s allowed h) (dropTerm M s) := fun _ _ h => h.1

theorem predicateDropPreserves (M : Scoped.SupportedModel S N) (h : History S N P G) (K : List (Ty S.arity)) :
    Preserves M h (.predicate K h) (dropPredicate M K) := fun _ _ h => h

theorem ordinaryLiftPreserves (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (s : Ty S.arity) {f : Map (environmentSpace M Q H) (environmentSpace M P G)} (hf : Preserves M h k f) :
    Preserves M (.ordinary s h) (.ordinary s k) (liftTerm M s f) := fun rho env legal => hf rho env.2 legal

theorem predicateAssignPreserves (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (K : List (Ty S.arity)) {f : Map (environmentSpace M Q H) (environmentSpace M P G)} (hf : Preserves M h k f)
    (v : Map (environmentSpace M Q H) (predicateSpace M K)) :
    Preserves M (.predicate K h) k (assignPredicate M K f v) := fun rho env legal => hf rho env legal

theorem predicateLiftPreserves (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (K : List (Ty S.arity)) {f : Map (environmentSpace M Q H) (environmentSpace M P G)} (hf : Preserves M h k f) :
    Preserves M (.predicate K h) (.predicate K k) (liftPredicate M K f) :=
  predicateAssignPreserves M K (composePreserves M hf (predicateDropPreserves M k K)) _

/-- A name fresh for an input remains fresh for its image when it also
    avoids the map's declared support. Finite support alone is insufficient. -/
theorem supportedMapFresh {X Y : Space} (f : Map X Y) {E : List Lucifer.Nominal.Name}
    (support : (functionAction X Y).Supports E f.toFun) {a : Lucifer.Nominal.Name} {x : X.Carrier}
    (outside : Lucifer.Nominal.Outside a E) (fresh : Fresh X a x) : Fresh Y a (f.toFun x) := by
  apply freshApplication _ fresh
  exact .intro E (.intro (fun p hp => Map.ext (support p hp)) outside)

theorem freshLiftPreserves (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (s : Ty S.arity) (allowed : List.Mem s N) {f : Map (environmentSpace M Q H) (environmentSpace M P G)}
    (hf : Preserves M h k f)
    (support : (functionAction (environmentSpace M Q H) (environmentSpace M P G)).Supports M.parameters f.toFun) :
    Preserves M (.fresh s allowed h) (.fresh s allowed k) (liftTerm M s f) := by
  intro rho env legal
  let .intro prev (.intro a (.intro same (.intro outside fresh))) := legal
  exact .intro (hf rho env.2 prev) (.intro a (.intro same (.intro outside (supportedMapFresh f support outside fresh))))

/-- For a general supported replacement, avoid its finite support as well
    as the entire target environment. This gives a common cofinite choice,
    not an unrestricted fresh-lifting rule at a preselected name. -/
theorem cofiniteLift (M : Scoped.SupportedModel S N) {h : History S N P G} {k : History S N Q H}
    (s : Ty S.arity) (allowed : List.Mem s N) (f : Map (environmentSpace M Q H) (environmentSpace M P G))
    (hf : Preserves M h k f) (rho : Valuation M Q) (env : Environment M.toModel H) (legal : Legal M k rho env) :
    Lucifer.Nominal.Cofinite (fun a =>
      Legal M (.fresh s allowed k) rho ((M.domain s allowed).atom a,env) /\
      Legal M (.fresh s allowed h) (f.toFun (rho,env)).1 ((M.domain s allowed).atom a,(f.toFun (rho,env)).2)) := by
  let .intro E support := freshCofinite
    (((environmentSpace M Q H).arrow (environmentSpace M P G)).product (environmentSpace M Q H)) (f,(rho,env))
  refine .intro (M.parameters ++ E) (fun a ha => ?_)
  have both := Lucifer.Nominal.outsideAppend.mp ha
  have fresh := freshProduct.mp (support a both.2)
  exact .intro (.intro legal (.intro a (.intro rfl (.intro both.1 fresh.2))))
    (.intro (hf rho env legal) (.intro a (.intro rfl (.intro both.1 (freshApplication fresh.1 fresh.2)))))

end Lucifer.HigherOrder.Nominal.PredicateWorld
