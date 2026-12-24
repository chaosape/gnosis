import Lucifer.Certificate.Check

namespace Lucifer.Certificate
open Formula

inductive Aligned : List Tree -> List Sequent -> Prop where
  | nil : Aligned [] []
  | cons {c s cs ss} : accepts c s = true -> Aligned cs ss -> Aligned (c :: cs) (s :: ss)

theorem nodeAccepted (r : Rule) (children : List Tree) (allowed : r.allowed = true)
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
theorem completeWithMode {m G A} (p : Derives m G A) :
    Exists fun c => accepts c (G,A) = true /\ (m = .free -> c.hasCut = false) := by
  induction p with
  | @id A =>
    refine .intro (.node (.identity A) []) (.intro (nodeAccepted (.identity A) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @exchange G D C perm _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.exchange G D C) [c]) (.intro (nodeAccepted (.exchange G D C) [c] (by exact decide_eq_true perm) (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @oneR  =>
    refine .intro (.node (.oneR) []) (.intro (nodeAccepted (.oneR) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @oneL G C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.oneL G C) [c]) (.intro (nodeAccepted (.oneL G C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @tensorR G D A B _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (.tensorR G D A B) [c,d]) (.intro (nodeAccepted (.tensorR G D A B) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @tensorL G A B C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.tensorL G A B C) [c]) (.intro (nodeAccepted (.tensorL G A B C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @lolliR G A B _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.lolliR G A B) [c]) (.intro (nodeAccepted (.lolliR G A B) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @lolliL G D A B C _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (.lolliL G D A B C) [c,d]) (.intro (nodeAccepted (.lolliL G D A B C) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @withR G A B _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (.withR G A B) [c,d]) (.intro (nodeAccepted (.withR G A B) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @withL1 G A B C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.withL1 G A B C) [c]) (.intro (nodeAccepted (.withL1 G A B C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @withL2 G A B C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.withL2 G A B C) [c]) (.intro (nodeAccepted (.withL2 G A B C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @plusR1 G A B _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.plusR1 G A B) [c]) (.intro (nodeAccepted (.plusR1 G A B) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @plusR2 G A B _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.plusR2 G A B) [c]) (.intro (nodeAccepted (.plusR2 G A B) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @plusL G A B C _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (.plusL G A B C) [c,d]) (.intro (nodeAccepted (.plusL G A B C) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, freeD h, Bool.false_or]
  | @topR G =>
    refine .intro (.node (.topR G) []) (.intro (nodeAccepted (.topR G) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @zeroL G C =>
    refine .intro (.node (.zeroL G C) []) (.intro (nodeAccepted (.zeroL G C) [] rfl .nil) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_nil, Bool.false_or]
  | @promote G A reusable _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.promote G A) [c]) (.intro (nodeAccepted (.promote G A) [c] ((reusableCheck G).mpr reusable) (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @derelict G A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.derelict G A C) [c]) (.intro (nodeAccepted (.derelict G A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @weaken G A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.weaken G A C) [c]) (.intro (nodeAccepted (.weaken G A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @contract G A C _ ih =>
    let .intro c (.intro hc freeC) := ih
    refine .intro (.node (.contract G A C) [c]) (.intro (nodeAccepted (.contract G A C) [c] rfl (.cons hc .nil)) ?_)
    intro h
    simp only [Tree.hasCut, Rule.isCut, List.any_cons, List.any_nil, freeC h, Bool.false_or]
  | @cut G D A C full _ _ ih jh =>
    let .intro c (.intro hc freeC) := ih
    let .intro d (.intro hd freeD) := jh
    refine .intro (.node (.cut G D A C) [c,d]) (.intro (nodeAccepted (.cut G D A C) [c,d] rfl (.cons hc (.cons hd .nil))) ?_)
    intro free
    cases full.symm.trans free

theorem complete {m G A} (p : Derives m G A) : Exists fun c => accepts c (G,A) = true :=
  (completeWithMode p).elim (fun c h => .intro c h.1)

/-- Every theorem has a certificate containing no primitive cut. This is an
    existence result; it does not implement normalization on certificate data. -/
theorem existsCutFreeCertificate {G A} (p : Provable G A) :
    Exists fun c => accepts c (G,A) = true /\ c.hasCut = false :=
  (completeWithMode (cutElimination p)).elim (fun c h => .intro c (.intro h.1 (h.2 rfl)))

theorem existsCertificate_iff {G A} : (Exists fun c => accepts c (G,A) = true) <-> Provable G A :=
  .intro (fun h => h.elim (fun _ yes => sound yes)) complete

end Lucifer.Certificate
