import Logic.Reasoning.Higher.Derivation

/-! Substitution on actual higher-order R derivations. All older
observations are transported before entering a new generic scope. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst

theorem sub_raise (s : Ty) (f : Subst V W) (H : Context V) :
    (raise s H).map (Formula.sub (lift s f)) = raise s (H.map (Formula.sub f)) := by
  simp only [raise, List.map_map, Function.comp_def, Formula.sub_up]

theorem sub_assume (f : Subst V W) (L : List (Watch V)) (H : Context V) :
    (assumeFresh L H).map (Formula.sub (lift .name f)) =
      assumeFresh (L.map (Watch.sub f)) (H.map (Formula.sub f)) := by
  unfold assumeFresh
  rw [List.map_append, sub_raise, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  cases t with
  | term x =>
    simp only [Function.comp_apply, Watch.fact, Watch.sub, Formula.sub, image_wk, image_lift]
    rfl

theorem Derives.sub {mode : RMode} {H : Context V} {A : Formula V}
    (p : Derives mode H A) (sigma : Subst V W) :
    Derives mode (H.map (Formula.sub sigma)) (A.sub sigma) := by
  induction p generalizing W with
  | hyp A member => exact .hyp (A.sub sigma) (List.mem_map_of_mem member)
  | absurd C _ h0 => exact .absurd (C.sub sigma) (h0 sigma)
  | pair A B _ _ h0 h1 => exact .pair (A.sub sigma) (B.sub sigma) (h0 sigma) (h1 sigma)
  | first A B _ h0 => exact .first (A.sub sigma) (B.sub sigma) (h0 sigma)
  | second A B _ h0 => exact .second (A.sub sigma) (B.sub sigma) (h0 sigma)
  | inl A B _ h0 => exact .inl (A.sub sigma) (B.sub sigma) (h0 sigma)
  | inr A B _ h0 => exact .inr (A.sub sigma) (B.sub sigma) (h0 sigma)
  | casesOnSum A B C _ _ _ h0 h1 h2 => exact .casesOnSum (A.sub sigma) (B.sub sigma) (C.sub sigma) (h0 sigma) (h1 sigma) (h2 sigma)
  | introImp A B _ h0 => exact .introImp (A.sub sigma) (B.sub sigma) (h0 sigma)
  | applyImp A B _ _ h0 h1 => exact .applyImp (A.sub sigma) (B.sub sigma) (h0 sigma) (h1 sigma)
  | allI s D _ h0 =>
    have last := h0 (lift s sigma)
    rw [sub_raise] at last
    exact .allI s (D.sub (lift s sigma)) last
  | allE s D x _ h0 =>
    rw [Formula.sub_open]
    exact .allE s (D.sub (lift s sigma)) (image sigma x) (h0 sigma)
  | exI s D x _ h0 =>
    have last := h0 sigma
    rw [Formula.sub_open] at last
    exact .exI s (D.sub (lift s sigma)) (image sigma x) last
  | exE s D C _ _ h0 h1 =>
    have last := h1 (lift s sigma)
    rw [List.map_cons, sub_raise, Formula.sub_up] at last
    exact .exE s (D.sub (lift s sigma)) (C.sub sigma) (h0 sigma) last
  | genericI L N _ h0 =>
    have last := h0 (lift .name sigma)
    rw [sub_assume] at last
    exact .genericI (L.map (Watch.sub sigma)) (N.sub (lift .name sigma)) last
  | genericE L N C _ _ h0 h1 =>
    have last := h1 (lift .name sigma)
    rw [List.map_cons, sub_assume, Formula.sub_up] at last
    exact .genericE (L.map (Watch.sub sigma)) (N.sub (lift .name sigma)) (C.sub sigma) (h0 sigma) last
  | same s x => exact .same s (image sigma x)
  | replace s x y D _ _ h0 h1 =>
    rw [Formula.sub_open]
    have last := h1 sigma
    rw [Formula.sub_open] at last
    exact .replace s (image sigma x) (image sigma y) (D.sub (lift s sigma)) (h0 sigma) last
  | beta s a t x =>
    rw [Formula.sub]
    change Derives mode _ (.eq (.app (.lam (image (lift s sigma) t)) (image sigma x))
      ((Action.ordinary sigma).act ((Action.plug x).act t)))
    rw [Action.act_plug]
    exact .beta s a (image (lift s sigma) t) (image sigma x)
  | eta s a f =>
    rw [Formula.sub]
    simp only [image, Action.act, Action.act_weaken]
    exact .eta s a (image sigma f)
  | distinct n m ne => exact .distinct n m ne
  | clash u v _ _ h0 h1 => exact .clash (image sigma u) (image sigma v) (h0 sigma) (h1 sigma)
  | principle r =>
    rw [Formula.sub_closed]
    exact .principle r
  | cut A C allowed _ _ h0 h1 => exact .cut (A.sub sigma) (C.sub sigma) allowed (h0 sigma) (h1 sigma)

end Logic.Reasoning.Higher
