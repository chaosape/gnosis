import Logic.Reasoning.Higher.Substitution

/-! Derived component rules. The premises of induction and coinduction
cover the entire heterogeneous block, even when only one conclusion
is requested. These are ordinary R proofs in either mode. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst

variable {S : List Ty} {mode : RMode} {H : Context V}

theorem closed_id (A : Formula []) : A.closed (V := []) = A := by
  have eq : (empty : Subst [] []) = Assignment.identity [] := by funext _ i; cases i
  unfold Formula.closed
  rw [eq, Formula.sub_id]

theorem Derives.law (r : Principle) : Derives mode (V := []) [] r.law := by
  rw [<- closed_id r.law]
  exact .principle r

theorem Derives.component {A B : Family S}
    (h : Derives mode H (Formula.closed (entails A B))) (i : Var S a) :
    Derives mode H (Formula.closed (.all a (.imp (A a i) (B a i)))) := by
  induction i with
  | head => exact .first _ _ h
  | tail s i ih =>
    exact ih (A := fun b j => A b (.tail s j)) (B := fun b j => B b (.tail s j))
      (.second _ _ h)

def instanceAt (A : Formula [a]) (t : Tm V a) := A.sub (push t empty)

theorem open_closed (A : Formula [a]) (t : Tm V a) :
    Formula.openAt t (A.sub (lift a (empty : Subst [] V))) = instanceAt A t := by
  unfold Formula.openAt instanceAt
  rw [Formula.sub_comp]
  apply congrArg (fun f => A.sub f)
  funext s i
  cases i with
  | head => rfl
  | tail _ j => cases j

theorem Derives.specialize {A B : Family S}
    (h : Derives mode H (Formula.closed (entails A B))) (i : Var S a) (t : Tm V a) :
    Derives mode H (.imp (instanceAt (A a i) t) (instanceAt (B a i) t)) := by
  have component := h.component i
  have result := Derives.allE a (Formula.sub (lift a empty) (.imp (A a i) (B a i)))
    t component
  rw [open_closed] at result
  exact result

theorem Derives.fold (k : Kind) (d : Block S) (i : Var S a) (t : Tm V a)
    (h : Derives mode H (instanceAt ((d.get i).fill (point k d)) t)) :
    Derives mode H (.fix k d i t) :=
  .applyImp _ _ (specialize (A := equations d (point k d)) (B := point k d)
    (.principle (.fold k d)) i t) h

theorem Derives.unfoldAt (k : Kind) (d : Block S) (i : Var S a) (t : Tm V a)
    (h : Derives mode H (.fix k d i t)) :
    Derives mode H (instanceAt ((d.get i).fill (point k d)) t) :=
  .applyImp _ _ (specialize (A := point k d) (B := equations d (point k d))
    (.principle (.unfoldAt k d)) i t) h

theorem Derives.inductAt (d : Block S) (I : Invariants S) (i : Var S a) (t : Tm V a)
    (steps : Derives mode H (Formula.closed (entails (equations d (family I)) (family I))))
    (h : Derives mode H (.fix .least d i t)) :
    Derives mode H (instanceAt (I.get i) t) := by
  have all : Derives mode H (Formula.closed (entails (point .least d) (family I))) :=
    .applyImp _ _ (.principle (.induction d I)) steps
  exact .applyImp _ _ (all.specialize i t) h

theorem Derives.coinductAt (d : Block S) (I : Invariants S) (i : Var S a) (t : Tm V a)
    (steps : Derives mode H (Formula.closed (entails (family I) (equations d (family I)))))
    (h : Derives mode H (instanceAt (I.get i) t)) :
    Derives mode H (.fix .greatest d i t) := by
  have all : Derives mode H (Formula.closed (entails (family I) (point .greatest d))) :=
    .applyImp _ _ (.principle (.coinduction d I)) steps
  exact .applyImp _ _ (all.specialize i t) h

end Logic.Reasoning.Higher
