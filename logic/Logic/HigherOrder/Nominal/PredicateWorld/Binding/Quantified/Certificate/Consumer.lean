import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Generic
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureCut

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Only a promotion or a pure prefix supplies its reusable context directly.
    Other producers commute first. Testing their context alone makes the
    strategy depend on whether substitution happened to reveal a box. -/
def Tree.readyForPromotion {P G} {h : History S N P G} {g a} :
    Tree .full h g a -> Bool
  | .promote _ | .facts _ => true
  | _ => false

def Tree.routeTensor {P G} {h : History S N P G} {g a xs ys aa bb rest}
    (p : Tree .full h g a) (q : Tree .full h xs aa) (r : Tree .full h ys bb)
    (leftStep : {rem : Context S N P G} -> Focus a xs rem ->
      ReductionResult h (g ++ rem) aa (p.check && q.check))
    (rightStep : {rem : Context S N P G} -> Focus a ys rem ->
      ReductionResult h (g ++ rem) bb (p.check && r.check))
    (part : Focus.Split a xs ys rest) :
    ReductionResult h (g ++ rest) (.tensor aa bb) (p.check && (q.check && r.check)) := by
  match part with
  | .left (rest := rem) f =>
    let left := leftStep f
    have out : ReductionResult h ((g ++ rem) ++ ys) _ (p.check && (q.check && r.check)) :=
      .mk (.tensorR left.tree r) (by
        simp only [Tree.check, Bool.and_eq_true]
        exact fun ok => .intro (left.acceptance (by rw [ok.1, ok.2.1]; rfl)) ok.2.2)
    exact out.castContext (List.append_assoc g rem ys)
  | .right f =>
    let right := rightStep f
    exact .mk (.exchange (Permutation.swapPrefix xs g _) (.tensorR q right.tree)) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro ok.2.1 (right.acceptance (by rw [ok.1, ok.2.2]; rfl)))

def Tree.routeLolli {P G} {h : History S N P G} {g a xs ys aa bb rest c}
    (p : Tree .full h g a) (q : Tree .full h xs aa) (r : Tree .full h (bb :: ys) c)
    (leftStep : {rem : Context S N P G} -> Focus a xs rem ->
      ReductionResult h (g ++ rem) aa (p.check && q.check))
    (rightStep : {rem : Context S N P G} -> Focus a ys rem ->
      ReductionResult h (g ++ (bb :: rem)) c (p.check && r.check))
    (part : Focus.Split a xs ys rest) :
    ReductionResult h (g ++ (.lolli aa bb :: rest)) c (p.check && (q.check && r.check)) := by
  match part with
  | .left (rest := rem) f =>
    let left := leftStep f
    have out : ReductionResult h ((Formula.lolli aa bb :: (g ++ rem)) ++ ys) _
        (p.check && (q.check && r.check)) := .mk (.lolliL left.tree r) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.acceptance (by rw [ok.1, ok.2.1]; rfl)) ok.2.2)
    let adjusted := out.castContext (List.append_assoc (Formula.lolli aa bb :: g) rem ys)
    exact adjusted.exchange (Permutation.pullFront _ g (rem ++ ys)).reverse
  | .right (rest := rem) f =>
    let right := rightStep f
    let exposed := right.exchange (Permutation.pullFront bb g rem)
    exact .mk (.exchange (Permutation.swapPrefix (Formula.lolli aa bb :: xs) g rem)
      (.lolliL q exposed.tree)) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro ok.2.1 (exposed.acceptance (by rw [ok.1, ok.2.2]; rfl)))

def Tree.routePromotion {P G} {h : History S N P G} {g a rest}
    (p : Tree .full h g a) {ds c} (q : Tree .full h ds c) (f : Focus a ds rest)
    (next : ReductionResult h (g ++ rest) c (p.check && q.check)) :
    ReductionResult h (g ++ rest) (.bang c) (p.check && (reusable ds && q.check)) := by
  if ready : (p.readyForPromotion && reusable g) = true then
    have canPromote := (Bool.and_eq_true_iff.mp ready).2
    let r := next
    exact .mk (.promote r.tree) (by
      simp only [Tree.check, Bool.and_eq_true]
      intro ok
      refine .intro ?_ (r.acceptance (by rw [ok.1, ok.2.2]; rfl))
      simp only [reusable, List.all_append, Bool.and_eq_true]
      exact .intro canPromote (f.allRest reusableFormula ok.2.1))
  else exact p.producerCut (.exchange f.front (.promote q))

def Tree.routeRewrite {P G} {h : History S N P G} {g a rest}
    (p : Tree .full h g a) {fs side b c} (evidence : InstanceTree h fs b c)
    (q : Tree .full h side b)
    (next : {rem : Context S N P G} -> Focus a side rem ->
      ReductionResult h (g ++ rem) b (p.check && q.check))
    (part : Focus.Split a (fs.map Formula.fact) side rest) :
    ReductionResult h (g ++ rest) c (p.check && (evidence.check && q.check)) := by
  match part with
  | .left selected =>
    match selected.unmap Formula.fact fs with
    | .found original eq => exact p.pureCut (.rewrite evidence q) original eq.symm
  | .right f =>
    let r := next f
    exact .mk (.exchange (Permutation.swapPrefix (fs.map Formula.fact) g _)
      (.rewrite evidence r.tree)) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro ok.2.1 (r.acceptance (by rw [ok.1, ok.2.2]; rfl)))

def Tree.routeAbsurd {P G} {h : History S N P G} {g a rest}
    (p : Tree .full h g a) {fs side c} (evidence : ConflictTree h.terms fs)
    (part : Focus.Split a (fs.map Formula.fact) side rest) :
    ReductionResult h (g ++ rest) c (p.check && evidence.check) := by
  match part with
  | .left selected =>
    match selected.unmap Formula.fact fs with
    | .found original eq => exact p.pureCut (.absurd evidence) original eq.symm
  | .right _ =>
    exact .mk (.exchange (Permutation.swapPrefix (fs.map Formula.fact) g _)
      (.absurdFacts evidence)) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => ok.2)

def Tree.routeBlockR {P G} {h : History S N P G} {g a rest}
    (p : Tree .full h g a) {s} {allowed : List.Mem s N}
    {bodies : Context S N P (s :: G)} {side : Context S N P G} {c : Formula S N P (s :: G)}
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s side)
      c)
    (next : {rem : Context S N P G} -> Focus a side rem ->
      ReductionResult (.fresh s allowed h) (weakenTerm s g ++ (bodies ++ weakenTerm s rem))
        c ((p.enterFresh s allowed).tree.check && q.check))
    (part : Focus.Split a (bodies.map (Formula.nabla s allowed)) side rest) :
    ReductionResult h (g ++ rest) (.nabla s allowed c) (p.check && q.check) := by
  match part with
  | .left selected =>
    match selected.unmap (Formula.nabla s allowed) bodies with
    | .found original eq =>
      cases eq
      exact p.genericRightCut q original
  | .right (rest := rem) f =>
    let lifted := p.enterFresh s allowed
    let r := next f
    let exposed := r.exchange (Permutation.swapPrefix (weakenTerm s g) bodies (weakenTerm s rem))
    let adjusted := exposed.castContext (show
        bodies ++ (weakenTerm s g ++ weakenTerm s rem) = bodies ++ weakenTerm s (g ++ rem) from by
      simp only [weakenTerm, List.map_append])
    let out := Tree.blockR (bodies := bodies) (g := g ++ rem) adjusted.tree
    exact .mk (.exchange (Permutation.swapPrefix (bodies.map (.nabla s allowed)) g rem) out) (by
      simp only [out, Tree.check, Bool.and_eq_true]
      exact fun ok => adjusted.acceptance (by rw [lifted.acceptance ok.1, ok.2]; rfl))

def Tree.routeBlockL {P G} {h : History S N P G} {g a rest}
    (p : Tree .full h g a) {s} {allowed : List.Mem s N}
    {bodies : Context S N P (s :: G)} {side : Context S N P G} {c : Formula S N P G}
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s side)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (next : {rem : Context S N P G} -> Focus a side rem ->
      ReductionResult (.fresh s allowed h) (weakenTerm s g ++ (bodies ++ weakenTerm s rem))
        (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)) ((p.enterFresh s allowed).tree.check && q.check))
    (part : Focus.Split a (bodies.map (Formula.nabla s allowed)) side rest) :
    ReductionResult h (g ++ rest) c (p.check && q.check) := by
  match part with
  | .left selected =>
    match selected.unmap (Formula.nabla s allowed) bodies with
    | .found original eq =>
      cases eq
      exact p.genericLeftCut q original
  | .right (rest := rem) f =>
    let lifted := p.enterFresh s allowed
    let r := next f
    let exposed := r.exchange (Permutation.swapPrefix (weakenTerm s g) bodies (weakenTerm s rem))
    let adjusted := exposed.castContext (show
        bodies ++ (weakenTerm s g ++ weakenTerm s rem) = bodies ++ weakenTerm s (g ++ rem) from by
      simp only [weakenTerm, List.map_append])
    let out := Tree.blockL (bodies := bodies) (g := g ++ rem) adjusted.tree
    exact .mk (.exchange (Permutation.swapPrefix (bodies.map (.nabla s allowed)) g rem) out) (by
      simp only [out, Tree.check, Bool.and_eq_true]
      exact fun ok => adjusted.acceptance (by rw [lifted.acceptance ok.1, ok.2]; rfl))

def Tree.routeFacts {P G} {h : History S N P G} {g a rest}
    (p : Tree .full h g a) {fs f} (evidence : FactTree h.terms fs f)
    (view : Focus.Mapped Formula.fact a fs rest) :
    ReductionResult h (g ++ rest) (.fact f) (p.check && evidence.check) := by
  match view with
  | .found original eq =>
    let result := p.pureCut (.facts evidence) original eq.symm
    exact result.castContext (by rw [List.append_nil])

/-- Push a cut through consumer rules, following one selected occurrence.
    Recursion is on the original consumer; generated cuts are not traversed.
    Unsupported principal cases retain an explicit cut. -/
def Tree.consumerCut {P G} {h : History S N P G} {g ds rest a c}
    (p : Tree .full h g a) (q : Tree .full h ds c) (f : Focus a ds rest) :
    ReductionResult h (g ++ rest) c (p.check && q.check) := by
  match q, f with
  | .exchange perm q, f =>
    let pulled := perm.pullback f
    exact (p.consumerCut q pulled.selected).exchange (pulled.exchange.appendLeft g)
  | .topR, _ => exact .mk .topR (fun _ => rfl)
  | .zeroL, .tail f =>
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse .zeroL) (fun _ => rfl)
  | .lolliR q, f =>
    let r := p.consumerCut q (.tail f)
    exact .mk (.lolliR (.exchange (Permutation.pullFront _ g _) r.tree)) r.acceptance
  | .plusR1 q, f =>
    let r := p.consumerCut q f
    exact .mk (.plusR1 r.tree) r.acceptance
  | .plusR2 q, f =>
    let r := p.consumerCut q f
    exact .mk (.plusR2 r.tree) r.acceptance
  | .exR value q, f =>
    let r := p.consumerCut q f
    exact .mk (.exR value r.tree) r.acceptance
  | .exPredR value q, f =>
    let r := p.consumerCut q f
    exact .mk (.exPredR value r.tree) r.acceptance
  | .withL1 (B := other) q, .tail f =>
    let r := p.consumerCut q (.tail f)
    let out := Tree.withL1 (B := other) (Tree.exchange (Permutation.pullFront _ g _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .withL2 (A := other) q, .tail f =>
    let r := p.consumerCut q (.tail f)
    let out := Tree.withL2 (A := other) (Tree.exchange (Permutation.pullFront _ g _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .derelict q, .tail f =>
    let r := p.consumerCut q (.tail f)
    let out := Tree.derelict (Tree.exchange (Permutation.pullFront _ g _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .allL (a := body) value q, .tail f =>
    let r := p.consumerCut q (.tail f)
    let out := Tree.allL (a := body) value (Tree.exchange (Permutation.pullFront _ g _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .allPredL (a := body) value q, .tail f =>
    let r := p.consumerCut q (.tail f)
    let out := Tree.allPredL (a := body) value (Tree.exchange (Permutation.pullFront _ g _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .oneL q, .tail f =>
    let r := p.consumerCut q f
    let out := Tree.oneL r.tree
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .weaken (A := other) q, .tail f =>
    let r := p.consumerCut q f
    let out := Tree.weaken (A := other) r.tree
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .factL value q, .tail f =>
    let r := p.consumerCut q f
    let out := Tree.factL value r.tree
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .tensorL q, .tail f =>
    let r := p.consumerCut q (.tail (.tail f))
    let out := Tree.tensorL (Tree.exchange (Permutation.swapPrefix g [_, _] _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .contract q, .tail f =>
    let r := p.consumerCut q (.tail (.tail f))
    let out := Tree.contract (Tree.exchange (Permutation.swapPrefix g [_, _] _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .contractFact value q, .tail f =>
    let r := p.consumerCut q (.tail (.tail f))
    let out := Tree.contractFact value (Tree.exchange (Permutation.swapPrefix g [_, _] _) r.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) r.acceptance
  | .withR q r, f =>
    let left := p.consumerCut q f
    let right := p.consumerCut r f
    exact .mk (.withR left.tree right.tree) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.acceptance (by rw [ok.1, ok.2.1]; rfl))
        (right.acceptance (by rw [ok.1, ok.2.2]; rfl)))
  | .plusL q r, .tail f =>
    let left := p.consumerCut q (.tail f)
    let right := p.consumerCut r (.tail f)
    let out := Tree.plusL (Tree.exchange (Permutation.pullFront _ g _) left.tree)
      (Tree.exchange (Permutation.pullFront _ g _) right.tree)
    exact .mk (.exchange (Permutation.pullFront _ g _).reverse out) (by
      simp only [out, Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.acceptance (by rw [ok.1, ok.2.1]; rfl))
        (right.acceptance (by rw [ok.1, ok.2.2]; rfl)))
  | .tensorR (Gamma := xs) (Delta := ys) q r, f =>
    exact p.routeTensor q r (fun f => p.consumerCut q f)
      (fun f => p.consumerCut r f) (f.split xs ys)
  | .lolliL (Gamma := xs) (Delta := ys) q r, .tail f =>
    exact p.routeLolli q r (fun f => p.consumerCut q f)
      (fun f => p.consumerCut r (.tail f)) (f.split xs ys)
  | .promote q, f =>
    exact p.routePromotion q f (p.consumerCut q f)
  | .allR (s := s) q, f =>
    let lifted := p.enterOrdinary s
    let r := lifted.tree.consumerCut q (f.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    let adjusted := r.castContext (show weakenTerm s g ++ weakenTerm s rest = weakenTerm s (g ++ rest) from by
      simp only [weakenTerm, List.map_append])
    exact .mk (.allR adjusted.tree) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => adjusted.acceptance (by rw [lifted.acceptance ok.1, ok.2]; rfl))
  | .allPredR (K := K) q, f =>
    let lifted := p.enterPredicate K
    let r := lifted.tree.consumerCut q (f.map (Formula.rename (fun i => .there (b := K) i)))
    let adjusted := r.castContext (show weakenPredicate K g ++ weakenPredicate K rest = weakenPredicate K (g ++ rest) from by
      simp only [weakenPredicate, List.map_append])
    exact .mk (.allPredR adjusted.tree) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => adjusted.acceptance (by rw [lifted.acceptance ok.1, ok.2]; rfl))
  | .exL (s := s) (a := body) q, .tail (rest := rem) f =>
    let lifted := p.enterOrdinary s
    let r := lifted.tree.consumerCut q (.tail (f.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))))
    let exposed := r.exchange (Permutation.pullFront body (weakenTerm s g) (weakenTerm s rem))
    let adjusted := exposed.castContext (show
        body :: (weakenTerm s g ++ weakenTerm s rem) = body :: weakenTerm s (g ++ rem) from by
      simp only [weakenTerm, List.map_append])
    let out := Tree.exL adjusted.tree
    exact .mk (.exchange (Permutation.pullFront _ g rem).reverse out) (by
      simp only [out, Tree.check, Bool.and_eq_true]
      exact fun ok => adjusted.acceptance (by rw [lifted.acceptance ok.1, ok.2]; rfl))
  | .exPredL (K := K) (a := body) q, .tail (rest := rem) f =>
    let lifted := p.enterPredicate K
    let r := lifted.tree.consumerCut q (.tail (f.map (Formula.rename (fun i => .there (b := K) i))))
    let exposed := r.exchange (Permutation.pullFront body (weakenPredicate K g) (weakenPredicate K rem))
    let adjusted := exposed.castContext (show
        body :: (weakenPredicate K g ++ weakenPredicate K rem) = body :: weakenPredicate K (g ++ rem) from by
      simp only [weakenPredicate, List.map_append])
    let out := Tree.exPredL adjusted.tree
    exact .mk (.exchange (Permutation.pullFront _ g rem).reverse out) (by
      simp only [out, Tree.check, Bool.and_eq_true]
      exact fun ok => adjusted.acceptance (by rw [lifted.acceptance ok.1, ok.2]; rfl))
  | .rewrite (fs := fs) (g := side) evidence q, f =>
    exact p.routeRewrite evidence q (fun i => p.consumerCut q i)
      (f.split (fs.map Formula.fact) side)
  | .absurdFacts (fs := fs) (g := side) evidence, f =>
    exact p.routeAbsurd evidence (f.split (fs.map Formula.fact) side)
  | .blockR (s := s) (allowed := allowed) (bodies := bodies) (g := side) q, f =>
    exact p.routeBlockR (bodies := bodies) (side := side) q
      (fun i => (p.enterFresh s allowed).tree.consumerCut q
        ((i.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies))
      (f.split (bodies.map (Formula.nabla s allowed)) side)
  | .blockL (s := s) (allowed := allowed) (bodies := bodies) (g := side) q, f =>
    exact p.routeBlockL (bodies := bodies) (side := side) q
      (fun i => (p.enterFresh s allowed).tree.consumerCut q
        ((i.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies))
      (f.split (bodies.map (Formula.nabla s allowed)) side)
  | .facts (fs := fs) evidence, f =>
    exact p.routeFacts evidence (f.unmap Formula.fact fs)
  | .factR fact q, f =>
    let r := p.consumerCut q f
    exact .mk (.factR fact r.tree) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro ok.2.1 (r.acceptance (by rw [ok.1, ok.2.2]; rfl)))
  | q, .head => exact p.pureStructuralCut q rfl
  | q, f => exact p.producerCut (.exchange f.front q)
termination_by structural q

/-- Commuting through the consumer must retain the identity equation even
    when the producer is an equality rewrite. This equation is independent
    of acceptance, the producer's formula shape and its cut content. -/
theorem Tree.consumerIdentity {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) :
    (p.consumerCut .id .head).tree =
      Eq.ndrec (motive := fun ctx => Tree .full h ctx a) p (List.append_nil g).symm := by
  exact ReductionResult.castContextTree (ok := p.check && true)
    (.mk p (by intro accepted; simpa only [Bool.and_true] using accepted)) (List.append_nil g).symm

theorem Tree.consumerCutAccepted {P G} {h : History S N P G} {g ds rest a c}
    (p : Tree .full h g a) (q : Tree .full h ds c) (f : Focus a ds rest)
    (hp : p.check = true) (hq : q.check = true) :
    (p.consumerCut q f).tree.check = true :=
  (p.consumerCut q f).acceptance (by simp only [hp, hq, Bool.and_self])

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
