import Lucifer.FirstOrder.Certificate.Check

namespace Lucifer.FirstOrder.Certificate

inductive Aligned : List Tree -> List Sequent -> Prop where
  | nil : Aligned [] []
  | cons {c s cs ss} : accepts c s = true -> Aligned cs ss -> Aligned (c :: cs) (s :: ss)

theorem nodeAccepted {H} (r : Rule H) (children : List Tree) (allowed : r.allowed = true)
    (aligned : Aligned children r.premises) :
    accepts (.node r children) r.conclusion = true := by
  have pair : children.map Tree.conclusion = r.premises /\ children.all Tree.check = true := by
    generalize eq : r.premises = expected at aligned |-
    clear eq
    induction aligned with
    | nil => exact .intro rfl rfl
    | @cons c s cs ss h _ ih =>
      have h' : c.conclusion = s /\ c.check = true := by
        simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
      simp only [List.map_cons, List.all_cons, h'.1, h'.2, ih.1, ih.2]
      exact .intro trivial rfl
  simp only [accepts, Tree.conclusion, Tree.check, allowed, pair.1, pair.2, decide_true, Bool.true_and]

/-- Every derivation in either proof mode has an accepted finite certificate. -/
theorem completeWithMode {m H G A} (p : Derives m (G := H) G A) :
    Exists fun c => accepts c (.mk H G A) = true /\ (m = .free -> c.hasCut = false) := by
  induction p with
  | @id H A =>
    refine .intro (.node (H := H) (.identity A) []) (.intro (nodeAccepted (H := H) (.identity A) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @exchange H G D C perm _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.exchange G D C) [c]) (.intro (nodeAccepted (H := H) (.exchange G D C) [c] (by exact decide_eq_true perm) (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @oneR H =>
    refine .intro (.node (H := H) .oneR []) (.intro (nodeAccepted (H := H) .oneR [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @oneL H G C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.oneL G C) [c]) (.intro (nodeAccepted (H := H) (.oneL G C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @tensorR H G D A B _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (H := H) (.tensorR G D A B) [c,d]) (.intro (nodeAccepted (H := H) (.tensorR G D A B) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @tensorL H G A B C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.tensorL G A B C) [c]) (.intro (nodeAccepted (H := H) (.tensorL G A B C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @lolliR H G A B _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.lolliR G A B) [c]) (.intro (nodeAccepted (H := H) (.lolliR G A B) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @lolliL H G D A B C _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (H := H) (.lolliL G D A B C) [c,d]) (.intro (nodeAccepted (H := H) (.lolliL G D A B C) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @withR H G A B _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (H := H) (.withR G A B) [c,d]) (.intro (nodeAccepted (H := H) (.withR G A B) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @withL1 H G A B C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.withL1 G A B C) [c]) (.intro (nodeAccepted (H := H) (.withL1 G A B C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @withL2 H G A B C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.withL2 G A B C) [c]) (.intro (nodeAccepted (H := H) (.withL2 G A B C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @plusR1 H G A B _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.plusR1 G A B) [c]) (.intro (nodeAccepted (H := H) (.plusR1 G A B) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @plusR2 H G A B _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.plusR2 G A B) [c]) (.intro (nodeAccepted (H := H) (.plusR2 G A B) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @plusL H G A B C _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (H := H) (.plusL G A B C) [c,d]) (.intro (nodeAccepted (H := H) (.plusL G A B C) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @topR H G =>
    refine .intro (.node (H := H) (.topR G) []) (.intro (nodeAccepted (H := H) (.topR G) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @zeroL H G C =>
    refine .intro (.node (H := H) (.zeroL G C) []) (.intro (nodeAccepted (H := H) (.zeroL G C) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @promote H G A reusable _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.promote G A) [c]) (.intro (nodeAccepted (H := H) (.promote G A) [c] ((reusableCheck G).mpr reusable) (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @derelict H G A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.derelict G A C) [c]) (.intro (nodeAccepted (H := H) (.derelict G A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @weaken H G A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.weaken G A C) [c]) (.intro (nodeAccepted (H := H) (.weaken G A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @contract H G A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.contract G A C) [c]) (.intro (nodeAccepted (H := H) (.contract G A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @allR H G s A _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.allR G s A) [c])
      (.intro (nodeAccepted (.allR G s A) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @allL H G s A t C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.allL G s A t C) [c])
      (.intro (nodeAccepted (.allL G s A t C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @exR H G s A t _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.exR G s A t) [c])
      (.intro (nodeAccepted (.exR G s A t) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @exL H G s A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (H := H) (.exL G s A C) [c])
      (.intro (nodeAccepted (.exL G s A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @cut H G D A C full _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (H := H) (.cut G D A C) [c,d]) (.intro (nodeAccepted (H := H) (.cut G D A C) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro free
    cases full.symm.trans free

theorem complete {m H G A} (p : Derives m (G := H) G A) : Exists fun c => accepts c (.mk H G A) = true :=
  (completeWithMode p).elim (fun c h => .intro c h.1)

/-- Every theorem has a certificate containing no primitive cut. This is an
    existence result; it does not implement normalization on certificate data. -/
theorem existsCutFreeCertificate {H G A} (p : Provable (G := H) G A) :
    Exists fun c => accepts c (.mk H G A) = true /\ c.hasCut = false :=
  (completeWithMode (cutElimination p)).elim (fun c h => .intro c (.intro h.1 (h.2 rfl)))

theorem existsCertificate_iff {H G A} : (Exists fun c => accepts c (.mk H G A) = true) <-> Provable G A :=
  .intro (fun h => h.elim (fun _ yes => sound yes)) complete

end Lucifer.FirstOrder.Certificate
