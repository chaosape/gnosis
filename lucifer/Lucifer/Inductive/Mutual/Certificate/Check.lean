import Lucifer.Inductive.Mutual.Proof
import Lucifer.Certificate.Check
import Lucifer.FirstOrder.Certificate.Check

namespace Lucifer.Mutual.Certificate
open FirstOrder (Ty)
open Positive (Declaration)

/-- Certificates are checked relative to an independently supplied datatype
    family and result sort. Finite tuples supply one obligation per constructor. -/
inductive Tree {G : List Ty} {d : Declaration G} (f : Family d) (s : Fin f.sorts) where
  | inductionFamily (D : Context) (C : Formula)
      (I : Fin f.sorts -> Formula) (F : Fin d.constructors.length -> Formula)
      (facts : Fin d.constructors.length -> FirstOrder.Certificate.Tree)
      (steps : Fin d.constructors.length -> Lucifer.Certificate.Tree)
      (use : Lucifer.Certificate.Tree)
  | cut (V D : Context) (A C : Formula) (producer consumer : Tree f s)

def Tree.conclusion {G d} {f : Family (G := G) d} {s} : Tree f s -> Lucifer.Certificate.Sequent
  | .inductionFamily D C _ _ _ _ _ => (D,C)
  | .cut V D _ C _ _ => (V ++ D,C)

def Tree.check {G d} {f : Family (G := G) d} {s} : Tree f s -> Bool
  | .inductionFamily D C I F facts steps use =>
    (List.finRange d.constructors.length).all (fun k => FirstOrder.Certificate.accepts (facts k)
      (.mk _ [] (Finitary.interpretFO (Positive.observation d k) (F k)))) &&
    (List.finRange d.constructors.length).all (fun k => Lucifer.Certificate.accepts (steps k)
      (Positive.branchPremises d.constructors[k] (slots f k (F k) I),
       Finitary.replace (Positive.unfoldAtom d k) (I (f.result k)))) &&
    Lucifer.Certificate.accepts use (I s :: D,C)
  | .cut V D A C p q =>
    (decide (p.conclusion = (V,A)) && p.check) &&
    (decide (q.conclusion = (A :: D,C)) && q.check)

def Tree.hasCut {G d} {f : Family (G := G) d} {s} : Tree f s -> Bool
  | .inductionFamily _ _ _ _ facts steps use =>
    (List.finRange d.constructors.length).any (fun k => (facts k).hasCut) ||
    (List.finRange d.constructors.length).any (fun k => (steps k).hasCut) || use.hasCut
  | .cut _ _ _ _ _ _ => true

def accepts {G d} {f : Family (G := G) d} {s} (t : Tree f s)
    (claim : Lucifer.Certificate.Sequent) : Bool := decide (t.conclusion = claim) && t.check

theorem Tree.sound {G d} {f : Family (G := G) d} {s} (t : Tree f s) (h : t.check = true) :
    Derivation f .full s t.conclusion.1 t.conclusion.2 := by
  induction t with
  | inductionFamily D C I F facts steps use =>
    simp only [Tree.check, Bool.and_eq_true, List.all_eq_true] at h
    apply Derivation.inductionFamily I F
    . intro k
      exact FirstOrder.Certificate.sound (h.1.1 k (by simp))
    . intro k
      exact Lucifer.Certificate.sound (h.1.2 k (by simp))
    . exact Lucifer.Certificate.sound h.2
  | cut V D A C p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := ih h.1.2
    have hq := jh h.2.2
    rw [h.1.1] at hp
    rw [h.2.1] at hq
    exact .cut rfl hp hq

theorem sound {G d} {f : Family (G := G) d} {s t claim}
    (h : accepts (f := f) (s := s) t claim = true) : Derivation f .full s claim.1 claim.2 := by
  have checks : t.conclusion = claim /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have p := t.sound checks.2
  rw [checks.1] at p
  exact p

theorem cutFree {G d} {f : Family (G := G) d} {s t claim}
    (h : accepts (f := f) (s := s) t claim = true) : Derivation f .free s claim.1 claim.2 :=
  cutElimination (sound h)

theorem positiveSound {G} {d : Declaration G} {t claim}
    (h : accepts (f := singleSort d) (s := 0) t claim = true) :
    Positive.Derivation d .full claim.1 claim.2 := singleSortIff.mp (sound h)

end Lucifer.Mutual.Certificate
