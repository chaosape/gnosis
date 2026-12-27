import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Tree
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derivation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Acceptance justifies every core rule, including side conditions. This
    proof uses neither object soundness nor cut elimination. -/
theorem Tree.sound {m P G h g c}
    (p : Tree (S := S) (N := N) m (P := P) (G := G) h g c) (ok : p.check = true) :
    Derives m h g c := by
  induction p with
  | id => exact .id
  | exchange perm p ih => exact .exchange perm.sound (ih ok)
  | oneR => exact .oneR
  | oneL p ih => exact .oneL (ih ok)
  | tensorR p q ih jh =>
    simp only [check, Bool.and_eq_true] at ok
    exact .tensorR (ih ok.1) (jh ok.2)
  | tensorL p ih => exact .tensorL (ih ok)
  | lolliR p ih => exact .lolliR (ih ok)
  | lolliL p q ih jh =>
    simp only [check, Bool.and_eq_true] at ok
    exact .lolliL (ih ok.1) (jh ok.2)
  | withR p q ih jh =>
    simp only [check, Bool.and_eq_true] at ok
    exact .withR (ih ok.1) (jh ok.2)
  | withL1 p ih => exact .withL1 (ih ok)
  | withL2 p ih => exact .withL2 (ih ok)
  | plusR1 p ih => exact .plusR1 (ih ok)
  | plusR2 p ih => exact .plusR2 (ih ok)
  | plusL p q ih jh =>
    simp only [check, Bool.and_eq_true] at ok
    exact .plusL (ih ok.1) (jh ok.2)
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote p ih =>
    simp only [check, Bool.and_eq_true] at ok
    exact .promote ((reusable_iff _).mp ok.1) (ih ok.2)
  | derelict p ih => exact .derelict (ih ok)
  | weaken p ih => exact .weaken (ih ok)
  | contract p ih => exact .contract (ih ok)
  | allR p ih => exact .allR (ih ok)
  | allL t p ih => exact .allL t (ih ok)
  | exR t p ih => exact .exR t (ih ok)
  | exL p ih => exact .exL (ih ok)
  | allPredR p ih => exact .allPredR (ih ok)
  | allPredL value p ih => exact .allPredL value (ih ok)
  | exPredR value p ih => exact .exPredR value (ih ok)
  | exPredL p ih => exact .exPredL (ih ok)
  | blockR p ih => exact .blockR (ih ok)
  | blockL p ih => exact .blockL (ih ok)
  | cut p q ih jh =>
    simp only [check, Bool.and_eq_true] at ok
    exact .cut ((fullMode_iff _).mp ok.1.1) (ih ok.1.2) (jh ok.2)
  | factR f p ih =>
    simp only [check, Bool.and_eq_true] at ok
    exact .factR (f.sound ok.1) (ih ok.2)
  | factL f p ih => exact .factL f (ih ok)
  | contractFact f p ih => exact .contractFact f (ih ok)
  | facts f => exact .facts (f.sound ok)
  | absurdFacts f => exact .absurdFacts (f.sound ok)
  | rewrite eq p ih =>
    simp only [check, Bool.and_eq_true] at ok
    exact .rewrite (eq.sound ok.1) (ih ok.2)

/-- A rejected tree says nothing about alternative proofs of its sequent. -/
theorem Tree.rejectsUnderivable {m P G h g c}
    (p : Tree (S := S) (N := N) m (P := P) (G := G) h g c)
    (impossible : Not (Derives m h g c)) : p.check = false := by
  cases eq : p.check with
  | false => rfl
  | true => exact False.elim (impossible (p.sound eq))

theorem Tree.freeHasNoCut {P G h g c}
    (p : Tree (S := S) (N := N) .free (P := P) (G := G) h g c)
    (ok : p.check = true) : p.hasCut = false := by
  induction p <;> simp_all only [check, hasCut, fullMode, Bool.and_eq_true,
    Bool.false_eq_true, Bool.false_and, Bool.false_or]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
