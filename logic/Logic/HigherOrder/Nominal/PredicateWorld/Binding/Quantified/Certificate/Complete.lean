import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Check

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Coverage is an existence theorem in Prop, not an executable extraction
    from a proof erased by Lean. All 37 derivation constructors are covered. -/
theorem complete {m P G h g c}
    (p : Derives (S := S) (N := N) m (P := P) (G := G) h g c) :
    Exists fun q : Tree m h g c => q.check = true := by
  induction p with
  | id => exact .intro .id rfl
  | oneR => exact .intro .oneR rfl
  | topR => exact .intro .topR rfl
  | zeroL => exact .intro .zeroL rfl
  | oneL p ih =>
    let .intro q hq := ih
    exact .intro (.oneL q) hq
  | tensorL p ih =>
    let .intro q hq := ih
    exact .intro (.tensorL q) hq
  | lolliR p ih =>
    let .intro q hq := ih
    exact .intro (.lolliR q) hq
  | withL1 p ih =>
    let .intro q hq := ih
    exact .intro (.withL1 q) hq
  | withL2 p ih =>
    let .intro q hq := ih
    exact .intro (.withL2 q) hq
  | plusR1 p ih =>
    let .intro q hq := ih
    exact .intro (.plusR1 q) hq
  | plusR2 p ih =>
    let .intro q hq := ih
    exact .intro (.plusR2 q) hq
  | derelict p ih =>
    let .intro q hq := ih
    exact .intro (.derelict q) hq
  | weaken p ih =>
    let .intro q hq := ih
    exact .intro (.weaken q) hq
  | contract p ih =>
    let .intro q hq := ih
    exact .intro (.contract q) hq
  | allR p ih =>
    let .intro q hq := ih
    exact .intro (.allR q) hq
  | exL p ih =>
    let .intro q hq := ih
    exact .intro (.exL q) hq
  | allPredR p ih =>
    let .intro q hq := ih
    exact .intro (.allPredR q) hq
  | exPredL p ih =>
    let .intro q hq := ih
    exact .intro (.exPredL q) hq
  | blockR p ih =>
    let .intro q hq := ih
    exact .intro (.blockR q) hq
  | blockL p ih =>
    let .intro q hq := ih
    exact .intro (.blockL q) hq
  | allL value p ih =>
    let .intro q hq := ih
    exact .intro (.allL value q) hq
  | exR value p ih =>
    let .intro q hq := ih
    exact .intro (.exR value q) hq
  | allPredL value p ih =>
    let .intro q hq := ih
    exact .intro (.allPredL value q) hq
  | exPredR value p ih =>
    let .intro q hq := ih
    exact .intro (.exPredR value q) hq
  | factL value p ih =>
    let .intro q hq := ih
    exact .intro (.factL value q) hq
  | contractFact value p ih =>
    let .intro q hq := ih
    exact .intro (.contractFact value q) hq
  | tensorR p q ih jh =>
    let .intro a ha := ih
    let .intro b hb := jh
    exact .intro (.tensorR a b) (by simp only [Tree.check, ha, hb, Bool.and_self])
  | lolliL p q ih jh =>
    let .intro a ha := ih
    let .intro b hb := jh
    exact .intro (.lolliL a b) (by simp only [Tree.check, ha, hb, Bool.and_self])
  | withR p q ih jh =>
    let .intro a ha := ih
    let .intro b hb := jh
    exact .intro (.withR a b) (by simp only [Tree.check, ha, hb, Bool.and_self])
  | plusL p q ih jh =>
    let .intro a ha := ih
    let .intro b hb := jh
    exact .intro (.plusL a b) (by simp only [Tree.check, ha, hb, Bool.and_self])
  | exchange perm p ih =>
    let .intro q hq := ih
    let .intro order := Permutation.complete perm
    exact .intro (.exchange order q) hq
  | promote reusable p ih =>
    let .intro q hq := ih
    exact .intro (.promote q) (by simp only [Tree.check, (reusable_iff _).mpr reusable, hq, Bool.and_self])
  | cut mode p q ih jh =>
    let .intro a ha := ih
    let .intro b hb := jh
    exact .intro (.cut a b) (by simp only [Tree.check, (fullMode_iff _).mpr mode, ha, hb, Bool.and_self])
  | factR fact p ih =>
    let .intro q hq := ih
    let .intro f hf := FactTree.complete fact
    exact .intro (.factR f q) (by simp only [Tree.check, hf, hq, Bool.and_self])
  | facts fact =>
    let .intro f hf := FactTree.complete fact
    exact .intro (.facts f) hf
  | absurdFacts conflict =>
    let .intro f hf := ConflictTree.complete conflict
    exact .intro (.absurdFacts f) hf
  | rewrite eq p ih =>
    let .intro q hq := ih
    let .intro e he := InstanceTree.complete eq
    exact .intro (.rewrite e q) (by simp only [Tree.check, he, hq, Bool.and_self])

theorem accepted_iff {m P G} (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) :
    (Exists fun p : Tree m h g c => p.check = true) <-> Derives m h g c :=
  .intro (fun p => p.elim (fun q hq => q.sound hq)) complete

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
