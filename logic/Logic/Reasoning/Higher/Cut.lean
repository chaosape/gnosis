import Logic.Reasoning.Higher.Substitution

/-! Elimination of explicit proof composition by simultaneous substitution
of free proofs. Neither semantic validity nor the SL calculus is used.
A generic branch keeps its observations as local hypotheses. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst

variable {H J : Context V} {A B : Formula V} {mode : RMode}

namespace Inclusion

abbrev Map (H J : Context V) :=
  forall {C}, List.Mem C H -> List.Mem C J

theorem cons (h : Map H J) : Map (A :: H) (A :: J) := by
  intro _ m
  cases m with
  | head => exact .head _
  | tail _ k => exact .tail _ (h k)

theorem under (s : Ty) (h : Map H J) : Map (raise s H) (raise s J) := by
  intro _ m
  cases List.mem_map.mp m
  rename_i x hx
  rw [<- hx.2]
  exact List.mem_map_of_mem (h hx.1)

theorem watch (L : List (Watch V)) (h : Map H J) :
    Map (assumeFresh L H) (assumeFresh L J) := by
  intro _ m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (under .name h))

theorem transport (p : Derives mode H A) (h : Map H J) :
    Derives mode J A := by
  induction p with
  | hyp A member => exact .hyp A (h member)
  | absurd C _ h0 => exact .absurd C (h0 h)
  | pair A B _ _ h0 h1 => exact .pair A B (h0 h) (h1 h)
  | first A B _ h0 => exact .first A B (h0 h)
  | second A B _ h0 => exact .second A B (h0 h)
  | inl A B _ h0 => exact .inl A B (h0 h)
  | inr A B _ h0 => exact .inr A B (h0 h)
  | casesOnSum A B C _ _ _ h0 h1 h2 => exact .casesOnSum A B C (h0 h) (h1 (cons h)) (h2 (cons h))
  | introImp A B _ h0 => exact .introImp A B (h0 (cons h))
  | applyImp A B _ _ h0 h1 => exact .applyImp A B (h0 h) (h1 h)
  | allI s D _ h0 => exact .allI s D (h0 (under s h))
  | allE s D x _ h0 => exact .allE s D x (h0 h)
  | exI s D x _ h0 => exact .exI s D x (h0 h)
  | exE s D C _ _ h0 h1 => exact .exE s D C (h0 h) (h1 (cons (under s h)))
  | genericI L N _ h0 => exact .genericI L N (h0 (watch L h))
  | genericE L N C _ _ h0 h1 => exact .genericE L N C (h0 h) (h1 (cons (watch L h)))
  | same s x => exact .same s x
  | replace s x y D _ _ h0 h1 => exact .replace s x y D (h0 h) (h1 h)
  | beta s a t x => exact .beta s a t x
  | eta s a f => exact .eta s a f
  | distinct n m ne => exact .distinct n m ne
  | clash u v _ _ h0 h1 => exact .clash u v (h0 h) (h1 h)
  | principle r => exact .principle r
  | cut A C allowed _ _ h0 h1 => exact .cut A C allowed (h0 h) (h1 (cons h))

end Inclusion

namespace Providers

abbrev Map (H J : Context V) :=
  forall {C}, List.Mem C H -> Derives .free J C

theorem provideHead (p : Derives .free J A) (h : Map H J) :
    Map (A :: H) J := by
  intro _ m
  cases m with
  | head => exact p
  | tail _ k => exact h k

theorem cons (h : Map H J) : Map (A :: H) (A :: J) :=
  provideHead (.hyp A (.head _)) (fun {_} m =>
    Inclusion.transport (h m) (fun {_} k => .tail _ k))

theorem under (s : Ty) (h : Map H J) : Map (raise s H) (raise s J) := by
  intro _ m
  cases List.mem_map.mp m
  rename_i x hx
  rw [<- hx.2]
  exact (h hx.1).sub (wk s)

theorem watch (L : List (Watch V)) (h : Map H J) :
    Map (assumeFresh L H) (assumeFresh L J) := by
  intro _ m
  cases List.mem_append.mp m with
  | inl k => exact .hyp _ (List.mem_append_left _ k)
  | inr k => exact Inclusion.transport (under .name h k) (fun {_} j => List.mem_append_right _ j)

theorem substitute (p : Derives mode H A) (h : Map H J) :
    Derives .free J A := by
  induction p with
  | hyp A member => exact h member
  | absurd C _ h0 => exact .absurd C (h0 h)
  | pair A B _ _ h0 h1 => exact .pair A B (h0 h) (h1 h)
  | first A B _ h0 => exact .first A B (h0 h)
  | second A B _ h0 => exact .second A B (h0 h)
  | inl A B _ h0 => exact .inl A B (h0 h)
  | inr A B _ h0 => exact .inr A B (h0 h)
  | casesOnSum A B C _ _ _ h0 h1 h2 => exact .casesOnSum A B C (h0 h) (h1 (cons h)) (h2 (cons h))
  | introImp A B _ h0 => exact .introImp A B (h0 (cons h))
  | applyImp A B _ _ h0 h1 => exact .applyImp A B (h0 h) (h1 h)
  | allI s D _ h0 => exact .allI s D (h0 (under s h))
  | allE s D x _ h0 => exact .allE s D x (h0 h)
  | exI s D x _ h0 => exact .exI s D x (h0 h)
  | exE s D C _ _ h0 h1 => exact .exE s D C (h0 h) (h1 (cons (under s h)))
  | genericI L N _ h0 => exact .genericI L N (h0 (watch L h))
  | genericE L N C _ _ h0 h1 => exact .genericE L N C (h0 h) (h1 (cons (watch L h)))
  | same s x => exact .same s x
  | replace s x y D _ _ h0 h1 => exact .replace s x y D (h0 h) (h1 h)
  | beta s a t x => exact .beta s a t x
  | eta s a f => exact .eta s a f
  | distinct n m ne => exact .distinct n m ne
  | clash u v _ _ h0 h1 => exact .clash u v (h0 h) (h1 h)
  | principle r => exact .principle r
  | cut A C allowed _ _ h0 h1 => exact h1 (provideHead (h0 h) h)

end Providers

theorem Derives.admissible (producer : Derives .free H A)
    (consumer : Derives .free (A :: H) B) : Derives .free H B :=
  Providers.substitute consumer (Providers.provideHead producer (fun {_} k => .hyp _ k))

theorem Derives.eliminateCuts (proof : Derives mode H A) : Derives .free H A :=
  Providers.substitute proof (fun {_} k => .hyp _ k)

end Logic.Reasoning.Higher
