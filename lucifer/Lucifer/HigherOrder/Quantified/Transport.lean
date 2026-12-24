import Lucifer.HigherOrder.Quantified.Cut

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G H : List (Ty S.arity)}

/-- Existing higher-order propositional formulas embed without changing atoms. -/
def embed : Linear.Formula S p G -> Formula S p G
  | .atom a => .atom a
  | .one => .one
  | .tensor A B => .tensor (embed A) (embed B)
  | .lolli A B => .lolli (embed A) (embed B)
  | .conj A B => .conj (embed A) (embed B)
  | .plus A B => .plus (embed A) (embed B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (embed A)

theorem embedReusable {V : Linear.Context S p G} (h : Labelled.Reusable V) :
    Reusable (V.map embed) := by
  intro A mem
  let .intro B (.intro hb eq) := List.mem_map.mp mem
  subst A
  let .intro C eq := h hb
  subst B
  exact .intro (embed C) rfl

theorem embedDerivation {m : Mode} {V : Linear.Context S p G} {A : Linear.Formula S p G}
    (h : Linear.Derives m V A) : Derives m (V.map embed) (embed A) := by
  induction h with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map embed) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, embed] using Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, List.cons_append, embed] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (embedReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | cut eq _ _ ih jh => simpa only [List.map_append] using Derives.cut eq ih jh

/-- Applying an open theorem retains both the theorem's assumptions and the
    argument's assumptions; the result has no primitive cuts. -/
theorem applyTheorem {V D : Context S p G} {A B : Formula S p G}
    (lemma : Provable V (.lolli A B)) (argument : Provable D A) : CutFree (V ++ D) B := by
  apply cutElimination
  apply Derives.cut rfl lemma
  simpa only [List.append_nil] using Derives.lolliL (Delta := []) argument (.id (A := B))

theorem applyTheoremAt {V : Context S p G} {D : Context S p H} {A B : Formula S p G}
    (lemma : Provable V (.lolli A B)) (sigma : Substitution S G H)
    (argument : Provable D (substituteFormula sigma A)) :
    CutFree (substituteContext sigma V ++ D) (substituteFormula sigma B) :=
  applyTheorem (substituteDerivation lemma sigma) argument

end Lucifer.HigherOrder.Quantified
