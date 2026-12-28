import Logic.Reasoning.Higher.Derivation

/-! Executable typed R evidence. A tree only fixes its free term scope.
It carries no derivation, equality proof, hypothesis membership or
flag certifying admissibility. Each node checks the expected conclusion,
side conditions and every premise at its required context. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst

inductive Tree : List Ty -> Type where
  | hyp {V : List Ty} (A : Formula V) : Tree V
  | absurd {V : List Ty} (C : Formula V)
      (d0 : Tree V) : Tree V
  | pair {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V)
      (d1 : Tree V) : Tree V
  | first {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V) : Tree V
  | second {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V) : Tree V
  | inl {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V) : Tree V
  | inr {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V) : Tree V
  | casesOnSum {V : List Ty} (A : Formula V) (B : Formula V) (C : Formula V)
      (d0 : Tree V)
      (d1 : Tree V)
      (d2 : Tree V) : Tree V
  | introImp {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V) : Tree V
  | applyImp {V : List Ty} (A : Formula V) (B : Formula V)
      (d0 : Tree V)
      (d1 : Tree V) : Tree V
  | allI {V : List Ty} (s : Ty) (D : Formula (s :: V))
      (d0 : Tree (s :: V)) : Tree V
  | allE {V : List Ty} (s : Ty) (D : Formula (s :: V)) (x : Tm V s)
      (d0 : Tree V) : Tree V
  | exI {V : List Ty} (s : Ty) (D : Formula (s :: V)) (x : Tm V s)
      (d0 : Tree V) : Tree V
  | exE {V : List Ty} (s : Ty) (D : Formula (s :: V)) (C : Formula V)
      (d0 : Tree V)
      (d1 : Tree (s :: V)) : Tree V
  | genericI {V : List Ty} (L : List (Watch V)) (N : Formula (.name :: V))
      (d0 : Tree (.name :: V)) : Tree V
  | genericE {V : List Ty} (L : List (Watch V)) (N : Formula (.name :: V)) (C : Formula V)
      (d0 : Tree V)
      (d1 : Tree (.name :: V)) : Tree V
  | same {V : List Ty} (s : Ty) (x : Tm V s) : Tree V
  | replace {V : List Ty} (s : Ty) (x : Tm V s) (y : Tm V s) (D : Formula (s :: V))
      (d0 : Tree V)
      (d1 : Tree V) : Tree V
  | beta {V : List Ty} (s : Ty) (a : Ty) (t : Tm (s :: V) a) (x : Tm V s) : Tree V
  | eta {V : List Ty} (s : Ty) (a : Ty) (f : Tm V (.arr s a)) : Tree V
  | distinct {V : List Ty} (n : Nat) (m : Nat) : Tree V
  | clash {V : List Ty} (u : Tm V .name) (v : Tm V .name)
      (d0 : Tree V)
      (d1 : Tree V) : Tree V
  | principle {V : List Ty} (r : Principle) : Tree V
  | cut {V : List Ty} (A : Formula V) (C : Formula V)
      (d0 : Tree V)
      (d1 : Tree V) : Tree V

namespace Tree

def check (mode : RMode) {V : List Ty} (H : Context V) (goal : Formula V) : Tree V -> Bool
  | .hyp A =>
      decide ((A : Formula V) = goal) &&
      (decide (Membership.mem H A))
  | .absurd C d0 =>
      decide ((C : Formula V) = goal) &&
      (check mode H (.bot) d0)
  | .pair A B d0 d1 =>
      decide ((.conj A B : Formula V) = goal) &&
      (check mode H (A) d0 &&
      (check mode H (B) d1))
  | .first A B d0 =>
      decide ((A : Formula V) = goal) &&
      (check mode H (.conj A B) d0)
  | .second A B d0 =>
      decide ((B : Formula V) = goal) &&
      (check mode H (.conj A B) d0)
  | .inl A B d0 =>
      decide ((.disj A B : Formula V) = goal) &&
      (check mode H (A) d0)
  | .inr A B d0 =>
      decide ((.disj A B : Formula V) = goal) &&
      (check mode H (B) d0)
  | .casesOnSum A B C d0 d1 d2 =>
      decide ((C : Formula V) = goal) &&
      (check mode H (.disj A B) d0 &&
      (check mode (A :: H) (C) d1 &&
      (check mode (B :: H) (C) d2)))
  | .introImp A B d0 =>
      decide ((.imp A B : Formula V) = goal) &&
      (check mode (A :: H) (B) d0)
  | .applyImp A B d0 d1 =>
      decide ((B : Formula V) = goal) &&
      (check mode H (.imp A B) d0 &&
      (check mode H (A) d1))
  | .allI s D d0 =>
      decide ((.all s D : Formula V) = goal) &&
      (check mode (raise s H) (D) d0)
  | .allE s D x d0 =>
      decide ((Formula.openAt x D : Formula V) = goal) &&
      (check mode H (.all s D) d0)
  | .exI s D x d0 =>
      decide ((.ex s D : Formula V) = goal) &&
      (check mode H (Formula.openAt x D) d0)
  | .exE s D C d0 d1 =>
      decide ((C : Formula V) = goal) &&
      (check mode H (.ex s D) d0 &&
      (check mode (D :: raise s H) (Formula.up s C) d1))
  | .genericI L N d0 =>
      decide ((.nabla N : Formula V) = goal) &&
      (check mode (assumeFresh L H) (N) d0)
  | .genericE L N C d0 d1 =>
      decide ((C : Formula V) = goal) &&
      (check mode H (.nabla N) d0 &&
      (check mode (N :: assumeFresh L H) (Formula.up .name C) d1))
  | .same _ x =>
      decide ((.eq x x : Formula V) = goal)
  | .replace _ x y D d0 d1 =>
      decide ((Formula.openAt y D : Formula V) = goal) &&
      (check mode H (.eq x y) d0 &&
      (check mode H (Formula.openAt x D) d1))
  | .beta _ _ t x =>
      decide ((.eq (.app (.lam t) x) ((Action.plug x).act t) : Formula V) = goal)
  | .eta s _ f =>
      decide ((.eq (.lam (.app (f.rename (Ren.weaken s)) (.var (.head s)))) f : Formula V) = goal)
  | .distinct n m =>
      decide ((.fresh (.atom n) (.atom m) : Formula V) = goal) &&
      (decide (Not (n = m)))
  | .clash u v d0 d1 =>
      decide ((.bot : Formula V) = goal) &&
      (check mode H (.fresh u v) d0 &&
      (check mode H (.eq u v) d1))
  | .principle r =>
      decide ((Formula.closed r.law : Formula V) = goal)
  | .cut A C d0 d1 =>
      decide ((C : Formula V) = goal) &&
      (decide (mode = RMode.full) &&
      (check mode H (A) d0 &&
      (check mode (A :: H) (C) d1)))

variable {mode : RMode} {H : Context V} {goal : Formula V}

theorem sound (t : Tree V) (ok : check mode H goal t = true) :
    Derives mode H goal := by
  induction t with
  | hyp A =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .hyp A ok.2
  | absurd C d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .absurd C (h0 ok.2)
  | pair A B d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .pair A B (h0 ok.2.1) (h1 ok.2.2)
  | first A B d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .first A B (h0 ok.2)
  | second A B d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .second A B (h0 ok.2)
  | inl A B d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .inl A B (h0 ok.2)
  | inr A B d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .inr A B (h0 ok.2)
  | casesOnSum A B C d0 d1 d2 h0 h1 h2 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .casesOnSum A B C (h0 ok.2.1) (h1 ok.2.2.1) (h2 ok.2.2.2)
  | introImp A B d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .introImp A B (h0 ok.2)
  | applyImp A B d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .applyImp A B (h0 ok.2.1) (h1 ok.2.2)
  | allI s D d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .allI s D (h0 ok.2)
  | allE s D x d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .allE s D x (h0 ok.2)
  | exI s D x d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .exI s D x (h0 ok.2)
  | exE s D C d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .exE s D C (h0 ok.2.1) (h1 ok.2.2)
  | genericI L N d0 h0 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .genericI L N (h0 ok.2)
  | genericE L N C d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .genericE L N C (h0 ok.2.1) (h1 ok.2.2)
  | same s x =>
    simp only [check, decide_eq_true_eq] at ok
    subst goal
    exact .same s x
  | replace s x y D d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .replace s x y D (h0 ok.2.1) (h1 ok.2.2)
  | beta s a t x =>
    simp only [check, decide_eq_true_eq] at ok
    subst goal
    exact .beta s a t x
  | eta s a f =>
    simp only [check, decide_eq_true_eq] at ok
    subst goal
    exact .eta s a f
  | distinct n m =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .distinct n m ok.2
  | clash u v d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    exact .clash u v (h0 ok.2.1) (h1 ok.2.2)
  | principle r =>
    simp only [check, decide_eq_true_eq] at ok
    subst goal
    exact .principle r
  | cut A C d0 d1 h0 h1 =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [<- ok.1]
    have fullMode := ok.2.1
    exact .cut A C (by subst mode; exact .full) (h0 ok.2.2.1) (h1 ok.2.2.2)

theorem complete (p : Derives mode H goal) : exists t, check mode H goal t = true := by
  induction p with
  | hyp A member =>
    refine Exists.intro (.hyp A) ?_
    simp [check]
    exact member
  | absurd C _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.absurd C d0) ?_
    simp [check, valid0]
  | pair A B _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    refine Exists.intro (.pair A B d0 d1) ?_
    simp [check, valid0, valid1]
  | first A B _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.first A B d0) ?_
    simp [check, valid0]
  | second A B _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.second A B d0) ?_
    simp [check, valid0]
  | inl A B _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.inl A B d0) ?_
    simp [check, valid0]
  | inr A B _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.inr A B d0) ?_
    simp [check, valid0]
  | casesOnSum A B C _ _ _ h0 h1 h2 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    cases h2; rename_i d2 valid2
    refine Exists.intro (.casesOnSum A B C d0 d1 d2) ?_
    simp [check, valid0, valid1, valid2]
  | introImp A B _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.introImp A B d0) ?_
    simp [check, valid0]
  | applyImp A B _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    refine Exists.intro (.applyImp A B d0 d1) ?_
    simp [check, valid0, valid1]
  | allI s D _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.allI s D d0) ?_
    simp [check, valid0]
  | allE s D x _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.allE s D x d0) ?_
    simp [check, valid0]
  | exI s D x _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.exI s D x d0) ?_
    simp [check, valid0]
  | exE s D C _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    refine Exists.intro (.exE s D C d0 d1) ?_
    simp [check, valid0, valid1]
  | genericI L N _ h0 =>
    cases h0; rename_i d0 valid0
    refine Exists.intro (.genericI L N d0) ?_
    simp [check, valid0]
  | genericE L N C _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    refine Exists.intro (.genericE L N C d0 d1) ?_
    simp [check, valid0, valid1]
  | same s x =>
    refine Exists.intro (.same s x) ?_
    simp [check]
  | replace s x y D _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    refine Exists.intro (.replace s x y D d0 d1) ?_
    simp [check, valid0, valid1]
  | beta s a t x =>
    refine Exists.intro (.beta s a t x) ?_
    simp [check]
  | eta s a f =>
    refine Exists.intro (.eta s a f) ?_
    simp [check]
  | distinct n m ne =>
    refine Exists.intro (.distinct n m) ?_
    simp [check, ne]
  | clash u v _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    refine Exists.intro (.clash u v d0 d1) ?_
    simp [check, valid0, valid1]
  | principle r =>
    refine Exists.intro (.principle r) ?_
    simp [check]
  | cut A C allowed _ _ h0 h1 =>
    cases h0; rename_i d0 valid0
    cases h1; rename_i d1 valid1
    cases allowed
    refine Exists.intro (.cut A C d0 d1) ?_
    simp [check, valid0, valid1]

theorem accepted_iff : (exists t, check mode H goal t = true) <-> Derives mode H goal :=
  Iff.intro (fun h => h.elim sound) complete

end Tree
end Logic.Reasoning.Higher
