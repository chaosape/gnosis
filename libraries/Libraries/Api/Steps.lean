import Libraries.Api.HeapLaws

/-! Invert the actual service clauses once. The output is arbitrary data,
so the typed trace proof can recover each intermediate state. -/
namespace Gnosis.Libraries.Services

open Api Object

local macro "unpack_service" : tactic =>
  `(tactic| simp [exists3, exists4, exists5, exists6, exists7, exists8, exists9, exists11,
    Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke, Run.unit,
    Expr.get, Expr.getLit, leaf, fork, quote, pair, cons, nil, pack3, pack4, quad,
    stateTerm, tagTerm, event, nonnegativeInt, negativeInt, some,
    valueNode, readyNode, rawNode, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
    Api.bind, single, triple, state, taggedCode, and_assoc])

variable (h u n r o t : Data)

theorem openShape (a b : Data) :
    Holds program openStepSlot (triple (state h u n r o) (taggedCode 0 (.fork a b)) t) <->
      (exists x, r = .leaf /\ a = .fork .leaf x /\ b = .fork .leaf (.fork .leaf x) /\
        t = state h u n (.fork .leaf (.fork .leaf x)) o) \/
      (exists x, r = .leaf /\ a = .fork (.fork .leaf .leaf) x /\ b = .leaf /\
        t = state h u n .leaf o) := by
  change Run program (single _) openStepBody <-> _
  unfold openStepBody
  unpack_service

theorem allocShape (a : Data) :
    Holds program allocStepSlot (triple (state h u n r o) (taggedCode 1 a) t) <->
      (a = .leaf /\ t = state h u n r o) \/
      (a = .fork .leaf n /\ t = state (.fork (.fork n .leaf) h)
        (.fork n u) (.fork .leaf n) r o) := by
  change Run program (single _) allocStepBody <-> _
  unfold allocStepBody
  unpack_service

theorem drawShape (a b : Data) :
    Holds program drawStepSlot (triple (state h u n r o) (taggedCode 2 (.fork a b)) t) <->
      r = .fork .leaf a /\ t = state h u n (.fork .leaf a) o := by
  change Run program (single _) drawStepBody <-> _
  unfold drawStepBody
  unpack_service
  grind

theorem storeValueShape (a b : Data) :
    Holds program storeValueStepSlot (triple (state h u n r o) (taggedCode 3 (.fork a b)) t) <->
      exists next, t = state next u n r o /\
        Holds program updateValueSlot (quad h a b next) := by
  change Run program (single _) storeValueStepBody <-> _
  unfold storeValueStepBody
  unpack_service

theorem storeNextShape (a b : Data) :
    Holds program storeNextStepSlot (triple (state h u n r o) (taggedCode 4 (.fork a b)) t) <->
      exists next, t = state next u n r o /\
        Holds program updateNextSlot (quad h a b next) := by
  change Run program (single _) storeNextStepBody <-> _
  unfold storeNextStepBody
  unpack_service

theorem loadValueShape (a b : Data) :
    Holds program loadValueStepSlot (triple (state h u n r o) (taggedCode 5 (.fork a b)) t) <->
      (t = state h u n r o /\ Holds program lookupSlot (triple h a (.fork .leaf b))) \/
      (exists z, t = state h u n r o /\ Holds program lookupSlot
        (triple h a (.fork (.fork .leaf .leaf) (.fork b z)))) := by
  change Run program (single _) loadValueStepBody <-> _
  unfold loadValueStepBody
  unpack_service

theorem loadNextShape (a b : Data) :
    Holds program loadNextStepSlot (triple (state h u n r o) (taggedCode 6 (.fork a b)) t) <->
      exists z, t = state h u n r o /\ Holds program lookupSlot
        (triple h a (.fork (.fork .leaf .leaf) (.fork z b))) := by
  change Run program (single _) loadNextStepBody <-> _
  unfold loadNextStepBody
  unpack_service

theorem releaseShape (a : Data) :
    Holds program releaseStepSlot (triple (state h u n r o) (taggedCode 7 a) t) <->
      exists next, t = state next u n r o /\ Holds program removeSlot (triple h a next) := by
  change Run program (single _) releaseStepBody <-> _
  unfold releaseStepBody
  unpack_service

theorem closeShape (a b : Data) :
    Holds program closeStepSlot (triple (state h u n r o) (taggedCode 8 (.fork a b)) t) <->
      r = .fork .leaf a /\ t = state h u n .leaf o := by
  change Run program (single _) closeStepBody <-> _
  unfold closeStepBody
  unpack_service
  grind

theorem writeShape (a b : Data) :
    Holds program writeStepSlot (triple (state h u n r o) (taggedCode 9 (.fork a b)) t) <->
      (exists k pre next, b = .fork .leaf k /\ t = state h u n r next /\
        (exists x xs, a = .fork x xs) /\ Holds program takeSlot (triple a k pre) /\
        Holds program appendSlot (triple o pre next)) \/
      (exists k, b = .fork (.fork .leaf .leaf) k /\ t = state h u n r o /\
        exists x xs, a = .fork x xs) := by
  change Run program (single _) writeStepBody <-> _
  unfold writeStepBody
  unpack_service

private theorem openTag (s t tag payload : Data)
    (q : Holds program openStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 0 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) openStepBody at q
  unfold openStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem allocTag (s t tag payload : Data)
    (q : Holds program allocStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 1 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) allocStepBody at q
  unfold allocStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem drawTag (s t tag payload : Data)
    (q : Holds program drawStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 2 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) drawStepBody at q
  unfold drawStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem storeValueTag (s t tag payload : Data)
    (q : Holds program storeValueStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 3 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) storeValueStepBody at q
  unfold storeValueStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem storeNextTag (s t tag payload : Data)
    (q : Holds program storeNextStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 4 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) storeNextStepBody at q
  unfold storeNextStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem loadValueTag (s t tag payload : Data)
    (q : Holds program loadValueStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 5 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) loadValueStepBody at q
  unfold loadValueStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem loadNextTag (s t tag payload : Data)
    (q : Holds program loadNextStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 6 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) loadNextStepBody at q
  unfold loadNextStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem releaseTag (s t tag payload : Data)
    (q : Holds program releaseStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 7 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) releaseStepBody at q
  unfold releaseStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem closeTag (s t tag payload : Data)
    (q : Holds program closeStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 8 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) closeStepBody at q
  unfold closeStepBody at q
  revert q
  unpack_service
  simp [ne]

private theorem writeTag (s t tag payload : Data)
    (q : Holds program writeStepSlot (triple s (.fork tag payload) t)) :
    tag = tagCode 9 := by
  apply Decidable.byContradiction
  intro ne
  change Run program (single _) writeStepBody at q
  unfold writeStepBody at q
  revert q
  unpack_service
  simp [ne]

theorem dispatch (s t tag payload : Data) :
    Holds program stepSlot (triple s (.fork tag payload) t) <->
    (tag = tagCode 0 /\ Holds program openStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 1 /\ Holds program allocStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 2 /\ Holds program drawStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 3 /\ Holds program storeValueStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 4 /\ Holds program storeNextStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 5 /\ Holds program loadValueStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 6 /\ Holds program loadNextStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 7 /\ Holds program releaseStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 8 /\ Holds program closeStepSlot (triple s (.fork tag payload) t)) \/
    (tag = tagCode 9 /\ Holds program writeStepSlot (triple s (.fork tag payload) t)) := by
  change Run program (single _) stepBody <-> _
  simp only [stepBody, Run.choice, Run.invoke, v0, Expr.get, single]
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (openTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (allocTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (drawTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (storeValueTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (storeNextTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (loadValueTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (loadNextTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (releaseTag _ _ _ _ h) h) And.right
  refine or_congr ?_ ?_
  . exact Iff.intro (fun h => .intro (closeTag _ _ _ _ h) h) And.right
  exact Iff.intro (fun h => .intro (writeTag _ _ _ _ h) h) And.right

theorem trace_nil (s t : Data) :
    Holds program traceSlot (triple s .leaf t) <-> t = s := by
  change Run program (single _) traceBody <-> _
  unfold traceBody
  unpack_service

theorem trace_cons (s e es t : Data) :
    Holds program traceSlot (triple s (.fork e es) t) <->
      exists mid, Holds program stepSlot (triple s e mid) /\
        Holds program traceSlot (triple mid es t) := by
  change Run program (single _) traceBody <-> _
  unfold traceBody
  unpack_service

end Gnosis.Libraries.Services
