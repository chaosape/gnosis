import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutElimination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ContextBundle

variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}
variable {m : Mode} {h : History S N P G} {g d : Context S N P G} {a b c : Formula S N P G}

/-- One formula denoting a finite tensor of occurrences in a single world. -/
def bundle (g : Context S N P G) : Formula S N P G :=
  g.foldr Formula.tensor (.fixed .one)

theorem introduce (g : Context S N P G) : Derives m h g (bundle g) := by
  induction g with
  | nil => exact .oneR
  | cons a g ih =>
    exact Derives.tensorR (Gamma := [a]) .id ih

theorem collect (g : Context S N P G) (p : Derives m h (g ++ d) c) :
    Derives m h (bundle g :: d) c := by
  induction g generalizing d with
  | nil => exact .oneL p
  | cons a g ih =>
    have rest : Derives m h (g ++ (a :: d)) c := .exchange List.perm_middle.symm p
    exact .tensorL (.exchange (.swap _ _ _) (ih rest))

private theorem compose (p : Derives m h g a) (q : Derives m h (a :: d) c) :
    Derives m h (g ++ d) c := by
  cases m with
  | full => exact .cut rfl p q
  | free => exact cutAdmissible p q

/-- Bundling and unbundling preserve every goal with the same residual
    context, history and mode. Unbundling in free mode uses admissible cut. -/
theorem derive_iff (g d : Context S N P G) (c : Formula S N P G) :
    Derives m h (g ++ d) c <-> Derives m h (bundle g :: d) c :=
  .intro (collect g) (compose (introduce g))

/-- A logical frame can be carried unchanged by identity and tensor.
    This makes no claim about the transitions of an executing program. -/
theorem frame (p : Derives m h [a] b) (r : Formula S N P G) :
    Derives m h [.tensor a r] (.tensor b r) :=
  .tensorL (Derives.tensorR (Gamma := [a]) (Delta := [r]) p .id)

private theorem emptyFrame (p : Derives m h [a] (.tensor b (.fixed .one))) :
    Derives m h [a] b :=
  compose (d := []) p (.tensorL (.exchange (.swap _ _ _) (.oneL .id)))

/-- Testing all single-formula frames suffices to test every finite
    context frame, even when there are repeated equal occurrences. -/
theorem frames_iff (a b : Formula S N P G) :
    (forall r, Derives m h [.tensor a r] (.tensor b r)) <->
    (forall g, Derives m h (a :: g) (.tensor b (bundle g))) := by
  constructor
  . intro tests g
    have p := tests (bundle g)
    have arg : Derives m h (a :: g) (.tensor a (bundle g)) :=
      Derives.tensorR (Gamma := [a]) .id (introduce g)
    simpa only [List.append_nil] using compose (d := []) arg p
  . intro tests r
    exact frame (emptyFrame (tests [])) r

/-- Object binder with a nullary predicate slot as the unknown resource. -/
private def frameBody (a b : Formula S N P G) : Formula S N ([] :: P) G :=
  let r : Formula S N ([] :: P) G := .pred .here (formalArguments [] G)
  .lolli (.tensor (a.rename (fun i => .there i)) r)
    (.tensor (b.rename (fun i => .there i)) r)

def allFrames (a b : Formula S N P G) : Formula S N P G :=
  .allPred [] (frameBody a b)

private theorem enter (h : History S N P G) (a : Formula S N P G) :
    (WorldMap.dropPredicate h []).apply a = a.rename (fun i => .there i) := by
  change (a.substitute (Logic.HigherOrder.Quantified.identitySubstitution G)).replace
    (Replacement.rename (fun i => .there i) (Replacement.identity P G)) = _
  rw [Formula.substituteIdentity, <- Formula.replaceRename, Formula.replaceIdentity]

theorem allFramesIntro (p : Derives m h [a] b) : Derives m h [] (allFrames a b) := by
  have lifted := p.substitute (.dropPredicate h [])
  simp only [mapContext, List.map_cons, List.map_nil, enter] at lifted
  exact .allPredR (.lolliR (frame lifted _))

private theorem instanceBody (a b r : Formula S N P G) :
    (frameBody a b).instantiatePredicate (K := []) r = .lolli (.tensor a r) (.tensor b r) := by
  let slot : Formula S N ([] :: P) G := .pred .here (formalArguments [] G)
  have value : slot.instantiatePredicate (K := []) r = r := Formula.substituteIdentity r
  change Formula.lolli
    (.tensor ((a.rename (fun i => .there i)).instantiatePredicate (K := []) r)
      (slot.instantiatePredicate (K := []) r))
    (.tensor ((b.rename (fun i => .there i)).instantiatePredicate (K := []) r)
      (slot.instantiatePredicate (K := []) r)) = _
  rw [value, Formula.instantiatePredicateWeaken, Formula.instantiatePredicateWeaken]

theorem allFramesUse (p : Derives m h [] (allFrames a b)) (r : Formula S N P G) :
    Derives m h [.tensor a r] (.tensor b r) := by
  have elim : Derives m h [allFrames a b, .tensor a r] (.tensor b r) := by
    apply Derives.allPredL (K := []) (a := frameBody a b) r
    rw [instanceBody]
    exact Derives.lolliL (Gamma := [.tensor a r]) (Delta := []) .id .id
  exact compose (g := []) (d := [.tensor a r]) p elim

/-- For this particular schema the object quantifier suffices for all
    finite residual contexts. It never inspects their shape. -/
theorem allFrames_iff (a b : Formula S N P G) :
    Derives m h [] (allFrames a b) <->
    (forall g, Derives m h (a :: g) (.tensor b (bundle g))) := by
  rw [<- frames_iff]
  constructor
  . exact allFramesUse
  . intro tests
    exact allFramesIntro (emptyFrame ((frames_iff a b).mp tests []))

/-- These contexts have identical derivability observations in every
    surrounding context, but disagree on both length and promotion eligibility. -/
theorem shapeSeparation (m : Mode) (h : History S N P G) (a b : Formula S N P G) :
    let x := [a.bang, b.bang]
    let y := [Formula.tensor a.bang b.bang]
    (forall d c, Derives m h (x ++ d) c <-> Derives m h (y ++ d) c) /\
      Not (x.length = y.length) /\ Reusable x /\ Not (Reusable y) := by
  refine .intro (fun d c => .intro Derives.tensorL (fun p => ?_)) ?_
  . exact compose (g := [a.bang, b.bang]) (d := d)
      (Derives.tensorR (Gamma := [a.bang]) (Delta := [b.bang]) .id .id) p
  . refine .intro (by change Not (2 = 1); decide) (.intro ?_ ?_)
    . intro t member
      cases member with
      | head => exact .inl (.intro a rfl)
      | tail _ member =>
        cases member with
        | head => exact .inl (.intro b rfl)
        | tail _ member => cases member
    . intro legal
      cases legal _ (.head _) with
      | inl boxed =>
        let .intro _ eq := boxed
        cases eq
      | inr pure =>
        let .intro f eq := pure
        cases f <;> cases eq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ContextBundle
