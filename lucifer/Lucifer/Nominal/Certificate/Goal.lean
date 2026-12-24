import Lucifer.Nominal.Certificate.Freshness
import Lucifer.FirstOrder.Certificate.Check

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

abbrev Claim (k : Ty) (G : List Ty) := Prod (FirstOrder.Context G) (Goal k G)

inductive Tree {k : Ty} : {G : List Ty} -> History k G -> Type where
  | fo {G} {g : History k G} (D : FirstOrder.Context G) (A : FirstOrder.Formula G)
      (proof : FirstOrder.Certificate.Tree) : Tree g
  | freshR {G s} {g : History k G} (D : FirstOrder.Context G) (n : Term G k) (t : Term G s)
      (evidence : FreshTree g) (payment : FirstOrder.Certificate.Tree) : Tree g
  | reflR {G s} {g : History k G} (D : FirstOrder.Context G) (t : Term G s)
      (payment : FirstOrder.Certificate.Tree) : Tree g
  | nablaR {G} {g : History k G} (D : FirstOrder.Context G) (B : Goal k (k :: G))
      (body : Tree (.fresh g)) : Tree g
  | cut {G} {g : History k G} (V D : FirstOrder.Context G) (A : FirstOrder.Formula G) (B : Goal k G)
      (producer : FirstOrder.Certificate.Tree) (consumer : Tree g) : Tree g

def Tree.conclusion {k G} {g : History k G} : Tree g -> Claim k G
  | .fo D A _ => (D,.fo A)
  | .freshR D n t _ _ => (D,.fresh n t)
  | .reflR D t _ => (D,.equal t t)
  | .nablaR D B _ => (D,.nabla B)
  | .cut V D _ B _ _ => (V ++ D,B)

def Tree.check {k G} {g : History k G} : Tree g -> Bool
  | .fo D A p => FirstOrder.Certificate.accepts p (.mk G D A)
  | .freshR D n t e p => e.accepts (.mk _ n t) && FirstOrder.Certificate.accepts p (.mk G D .one)
  | .reflR D _ p => FirstOrder.Certificate.accepts p (.mk G D .one)
  | .nablaR D B p => decide (p.conclusion = (weakenContext k D,B)) && p.check
  | .cut V D A B p q => FirstOrder.Certificate.accepts p (.mk G V A) &&
      (decide (q.conclusion = (A :: D,B)) && q.check)

def Tree.hasCut {k G} {g : History k G} : Tree g -> Bool
  | .fo _ _ p | .freshR _ _ _ _ p | .reflR _ _ p => p.hasCut
  | .nablaR _ _ p => p.hasCut
  | .cut _ _ _ _ _ _ => true

def accepts {k G} {g : History k G} (t : Tree g) (claim : Claim k G) : Bool :=
  decide (t.conclusion = claim) && t.check

theorem Tree.sound {k G} {g : History k G} (t : Tree g) (h : t.check = true) :
    Derivation .full g t.conclusion.1 t.conclusion.2 := by
  induction t with
  | fo D A p => exact .fo (FirstOrder.Certificate.sound h)
  | freshR D n t e p =>
    have checks : e.accepts (.mk _ n t) = true /\ FirstOrder.Certificate.accepts p (.mk _ D .one) = true := by
      simpa only [check, Bool.and_eq_true] using h
    exact .freshR (e.acceptedSound checks.1) (FirstOrder.Certificate.sound checks.2)
  | reflR D t p => exact .reflR t (FirstOrder.Certificate.sound h)
  | nablaR D B p ih =>
    have checks : p.conclusion = (weakenContext _ D,B) /\ p.check = true := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
    have child := ih checks.2
    rw [checks.1] at child
    exact .nablaR child
  | cut V D A B p q ih =>
    have checks : FirstOrder.Certificate.accepts p (.mk _ V A) = true /\
        (q.conclusion = (A :: D,B) /\ q.check = true) := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
    have child := ih checks.2.2
    rw [checks.2.1] at child
    exact .cut rfl (FirstOrder.Certificate.sound checks.1) child

theorem sound {k G} {g : History k G} {t : Tree g} {claim} (h : accepts t claim = true) :
    Derivation .full g claim.1 claim.2 := by
  have checks : t.conclusion = claim /\ t.check = true := by
    simpa only [accepts, Bool.and_eq_true, decide_eq_true_eq] using h
  have p := t.sound checks.2
  rw [checks.1] at p
  exact p

theorem cutFree {k G} {g : History k G} {t : Tree g} {claim} (h : accepts t claim = true) :
    Derivation .free g claim.1 claim.2 := cutElimination (sound h)

end Lucifer.Nominal.Prefix.Certificate
