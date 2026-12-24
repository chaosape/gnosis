import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateJudgment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G Q H} {k : History S N Q H} {s : Ty S.arity}

theorem interpretationWeakenFresh (allowed : List.Mem s N) (a : Formula S N P G) (e : Assignment k P G) :
    (interpretation (a.substitute (weakeningSubstitution s))).eval (e.fresh s allowed) =
      (interpretation a).eval (e.transport (Action.ofMap (.dropFresh k s allowed))) := by
  rw [Assignment.freshAsTerm, interpretationWeakenTerm]

theorem contextWeakenFresh (allowed : List.Mem s N) (e : Assignment k P G) (g : Context S N P G) :
    @Eq (Predicate (.fresh s allowed k)) (context (e.fresh s allowed) (weakenTerm s g))
      (context (e.transport (Action.ofMap (.dropFresh k s allowed))) g) := by
  rw [Assignment.freshAsTerm, contextWeakenTerm]

/-- Closure inherits block discharge directly from the cut-free block rule.
    It never assigns an arbitrary term to a fresh declaration. -/
theorem dischargeFresh {T J} {l : History S N T J} {x : Predicate k}
    (cx : Closed x) (nx : Natural x) (allowed : List.Mem s N) (m : Action k l)
    {bodies : Context S N T (s :: J)} {d : Context S N T J}
    (member : x (.fresh s allowed l) (m.compose (Action.ofMap (.dropFresh l s allowed)))
      (bodies ++ weakenTerm s d)) : x l m (bodies.map (.nabla s allowed) ++ d) := by
  apply cx
  intro R L v n e c test
  have value := nx _ (n.liftFresh s allowed) _ member
  rw [Action.associative, Action.freshSquare, <- Action.associative] at value
  have transported : Tests x (.fresh s allowed v) ((m.compose n).compose (Action.ofMap (.dropFresh v s allowed)))
      ((Action.ofMap (.dropFresh v s allowed)).context e) ((Action.ofMap (.dropFresh v s allowed)).apply c) :=
    test.transport (Action.ofMap (.dropFresh v s allowed))
  have result := transported.here value
  rw [Action.freshContext, Action.freshApply, Action.contextAppend, Action.liftFreshContext] at result
  have proof := Derives.blockL (bodies := (n.liftFresh s allowed).context bodies)
    (g := n.context d ++ e) (c := c)
    (by simpa only [weakenTerm, List.map_append, List.append_assoc] using result)
  simpa only [Action.context, List.map_append, List.map_map, Function.comp_def, Action.applyNabla,
    List.append_assoc] using proof

theorem blockProduct (allowed : List.Mem s N) (f g : Expression S N P (s :: G)) (e : Assignment k P G) :
    Included (product (block s allowed f e) (block s allowed g e)) ((f.tensor g).nabla s allowed |>.eval e |>.predicate) := by
  intro R J l m input member
  let .intro d (.intro t (.intro eq (.intro hd ht))) := member
  let .intro b (.intro r (.intro eqd hb)) := hd
  let .intro c (.intro v (.intro eqt hc)) := ht
  subst input d t
  have combined : ((f.tensor g).eval ((e.transport m).fresh s allowed)).predicate (.fresh s allowed l) (Action.identity _)
      ((b ++ weakenTerm s r) ++ (c ++ weakenTerm s v)) :=
    tensorIntro (f.eval _).natural (g.eval _).natural hb hc
  have opened : ((f.tensor g).eval ((e.transport m).fresh s allowed)).predicate (.fresh s allowed l) (Action.identity _)
      ((b ++ c) ++ weakenTerm s (r ++ v)) := by
    refine @closedPerm S N R (s :: J) (.fresh s allowed l)
      ((f.tensor g).eval ((e.transport m).fresh s allowed)).predicate
      ((f.tensor g).eval _).closed ((f.tensor g).eval _).natural R (s :: J) (.fresh s allowed l) (Action.identity _)
      _ _ ?_ @combined
    simp only [weakenTerm, List.map_append, List.append_assoc]
    exact List.Perm.append_left b (by
      simpa only [List.append_assoc, weakenTerm] using
        (@List.perm_append_comm _ (weakenTerm s r) c).append_right (weakenTerm s v))
  refine @closedPerm S N Q H k (close (block s allowed (f.tensor g) e)) (closeClosed _) (closeNatural _)
    R J l m _ _ ?_
    (@enter S N Q H k (block s allowed (f.tensor g) e) (blockNatural s allowed _ e) R J l m _
      (.intro (b ++ c) (.intro (r ++ v) (.intro rfl @opened))))
  simp only [List.map_append, List.append_assoc]
  exact List.Perm.append_left _ (by
    simpa only [List.append_assoc] using (@List.perm_append_comm _ (c.map (.nabla s allowed)) r).append_right v)

theorem nablaMul (allowed : List.Mem s N) (f g : Expression S N P (s :: G)) (e : Assignment k P G) :
    Included (tensor ((f.nabla s allowed).eval e).predicate ((g.nabla s allowed).eval e).predicate)
      (((f.tensor g).nabla s allowed).eval e).predicate := by
  apply tensorElim (closeClosed _)
  intro R J l m d t hd ht
  refine @appendBoth S N Q H k (block s allowed f e) (block s allowed g e)
    (((f.tensor g).nabla s allowed).eval e).predicate (closeClosed _) (closeNatural _) R J l m d t ?_
    (blockNatural s allowed f e) hd ht
  intro T L v n r u hr hu
  exact blockProduct allowed f g e v _ _ (.intro r (.intro u (.intro rfl (.intro hr hu))))

theorem nablaMono (allowed : List.Mem s N) {f g : Expression S N P (s :: G)}
    (below : forall {Q H} {k : History S N Q H} (e : Assignment k P (s :: G)), Included (f.eval e).predicate (g.eval e).predicate)
    (e : Assignment k P G) : Included ((f.nabla s allowed).eval e).predicate ((g.nabla s allowed).eval e).predicate := by
  apply closeMono
  intro R J l m input member
  let .intro bodies (.intro d (.intro eq hb)) := member
  exact .intro bodies (.intro d (.intro eq (below _ _ _ _ hb)))

theorem contextNabla (allowed : List.Mem s N) (bodies : Context S N P (s :: G)) (e : Assignment k P G) :
    Included (context e (bodies.map (.nabla s allowed))) (((contextExpression bodies).nabla s allowed).eval e).predicate := by
  induction bodies with
  | nil =>
    apply closeLeast (closeClosed _)
    intro R J l m d eq
    subst d
    exact @enter S N Q H k (block s allowed (contextExpression []) e) (blockNatural s allowed _ e) R J l m []
      (.intro [] (.intro [] (.intro rfl (enter emptyNatural _ _ [] rfl))))
  | cons a bodies ih =>
    intro R J l m d hd
    exact nablaMul allowed (interpretation a) (contextExpression bodies) e l m d
      (tensorMono (fun _ _ _ x => x) ih l m d hd)

theorem contextNablaWeaken (allowed : List.Mem s N) (g : Context S N P G) (e : Assignment k P G) :
    Included (context e g) (((contextExpression (weakenTerm s g)).nabla s allowed).eval e).predicate := by
  intro R J l m d hd
  apply enter (blockNatural s allowed _ e)
  refine .intro [] (.intro d (.intro rfl ?_))
  change context ((e.transport m).fresh s allowed) (weakenTerm s g) _ (Action.identity _) (weakenTerm s d)
  rw [predicateEq (contextWeakenFresh allowed _ g), contextHere]
  have value := contextNatural (e.transport m) g (Action.identity l) (Action.ofMap (.dropFresh l s allowed)) d
    ((contextHere e m g d).mpr hd)
  simpa only [Action.leftIdentity, Action.freshContext] using value

theorem contextBlock (allowed : List.Mem s N) (bodies : Context S N P (s :: G)) (g : Context S N P G) (e : Assignment k P G) :
    Included (context e (bodies.map (.nabla s allowed) ++ g))
      (((contextExpression (bodies ++ weakenTerm s g)).nabla s allowed).eval e).predicate := by
  intro R J l m d hd
  rw [predicateEq (contextAppend e _ _)] at hd
  have value : (((contextExpression bodies).tensor (contextExpression (weakenTerm s g)) |>.nabla s allowed).eval e).predicate l m d :=
    nablaMul allowed _ _ e l m d (tensorMono (contextNabla allowed bodies e) (contextNablaWeaken allowed g e) l m d hd)
  have inclusion : Included
      ((Expression.nabla s allowed ((contextExpression bodies).tensor (contextExpression (weakenTerm s g)))).eval e).predicate
      (((contextExpression (bodies ++ weakenTerm s g)).nabla s allowed).eval e).predicate := by
    apply nablaMono allowed
    intro T L v ev U V z n r hr
    change context ev (bodies ++ weakenTerm s g) z n r
    rw [predicateEq (contextAppend ev bodies (weakenTerm s g))]
    exact hr
  exact @inclusion R J l m d @value

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
