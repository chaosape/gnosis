import Logic.Reasoning.GeneratedBridge

/-! Transport the actual existential permutation judgment. Use each
generated formula tree as an opaque key. Only equality of keys matters
to this relation. The representation preserves duplicate occurrences. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory
open Logic.Reasoning.GeneratedBridge (term pack pack_inj)

abbrev Key := grammar.Carrier item

def keys := foldContext ([] : List Key) (fun a _ xs => a :: xs)

theorem keys_nil : keys treeNil = [] := by unfold keys; rw [foldContext]

theorem keys_cons (x : Key) (xs : grammar.Carrier ctx) :
    keys (treeCons x xs) = x :: keys xs := by unfold keys; rw [foldContext]

theorem branch_eq {x y z t : grammar.Carrier ctx} {p q u v : grammar.Carrier .joins}
    (h : treeBranch x y p q = treeBranch z t u v) :
    x = z /\ y = t /\ p = u /\ q = v := by
  have h' := eq_of_heq (Data.Tree.node.inj h).2
  exact And.intro (congrFun h' 0) (And.intro (congrFun h' 1)
    (And.intro (congrFun h' 2) (congrFun h' 3)))

theorem treePerm (w : grammar.Carrier .witness)
    (ok : (evalTree w).actual = (evalTree w).expected) :
    (keys (evalTree w).source).Perm (keys (evalTree w).target) := by
  cases hw : w with
  | node c ts =>
    rw [hw] at ok
    cases c; rename_i c e
    cases c with
    | empty => rw [evalTree_empty]
    | keep =>
      rw [evalTree_keep] at *
      change (keys (treeCons _ _)).Perm (keys (treeCons _ _))
      rw [keys_cons, keys_cons]
      exact .cons _ (treePerm (ts (1 : Fin 2)) ok)
    | swap =>
      rw [evalTree_swap] at *
      change (keys (treeCons _ _)).Perm (keys (treeCons _ _))
      rw [keys_cons, keys_cons, keys_cons, keys_cons]
      exact List.Perm.trans (List.Perm.swap _ _ _)
        (.cons _ (.cons _ (treePerm (ts (2 : Fin 3)) ok)))
    | trans =>
      rw [evalTree_trans] at *
      have k := branch_eq ok
      have l := treePerm (ts (1 : Fin 3)) k.2.2.1
      have r := treePerm (ts (2 : Fin 3)) k.2.2.2
      rw [k.1] at l
      rw [k.2.1] at r
      exact l.trans r
    | original s => cases s <;> cases e
    | _ => cases e
termination_by treeSize w
decreasing_by
  all_goals rw [hw]
  all_goals first
    | exact treeSize_child_lt { val := .keep, property := rfl } ts (1 : Fin 2)
    | exact treeSize_child_lt { val := .swap, property := rfl } ts (2 : Fin 3)
    | exact treeSize_child_lt { val := .trans, property := rfl } ts (1 : Fin 3)
    | exact treeSize_child_lt { val := .trans, property := rfl } ts (2 : Fin 3)

def listTerm : List Key -> Expr [] ctx
  | [] => nil
  | x :: xs => cons (term x) (listTerm xs)

theorem listTerm_eval (xs : List Key) :
    keys (Term.eval (Env.empty treeModel) (listTerm xs)) = xs := by
  induction xs with
  | nil =>
    have k : Term.eval (Env.empty treeModel) (listTerm []) = treeNil := by
      rw [listTerm, nil, Term.eval]
      apply congrArg (Data.Tree.node _)
      funext i; exact Fin.elim0 i
    rw [k]; exact keys_nil
  | cons a xs ih =>
    have k : Term.eval (Env.empty treeModel) (listTerm (a :: xs)) =
        treeCons (Term.eval (Env.empty treeModel) (term a))
          (Term.eval (Env.empty treeModel) (listTerm xs)) := by
      rw [listTerm, cons, Term.eval]
      apply congrArg (Data.Tree.node _)
      funext i
      change Fin 2 at i
      match i with
      | 0 | 1 => rfl
    rw [k]
    have eq : Term.eval (Env.empty treeModel) (term a) = a :=
      GeneratedBridge.term_eval treeData a
    exact (keys_cons _ _).trans (congr (congrArg List.cons eq) ih)

theorem jointPermIff (xs ys : List Key) :
    JointDerives permutationFamily .free [] (perm (listTerm xs) (listTerm ys)) <->
      xs.Perm ys := by
  constructor
  next =>
    intro proof
    have p := proof.soundness treeModel permutationJoint () (Env.empty treeModel)
      (by intro _ h; cases h)
    change exists w : grammar.Carrier .witness,
      Form.Forces treeModel () (Env.extend (sort := Kind.witness) (Env.empty treeModel) w)
        (valid (.var (.head _)) (Term.rename (Ren.weaken .witness) (listTerm xs))
          (Term.rename (Ren.weaken .witness) (listTerm ys))) at p
    cases p; rename_i w hw
    unfold valid at hw
    simp only [Form.Forces] at hw
    have eq : (evalTree w).source = Term.eval (Env.empty treeModel) (listTerm xs) :=
      hw.1.trans (Term.eval_extend_rename_weaken (sort := Kind.witness) (Env.empty treeModel) w _)
    have eq' : (evalTree w).target = Term.eval (Env.empty treeModel) (listTerm ys) :=
      hw.2.1.trans (Term.eval_extend_rename_weaken (sort := Kind.witness) (Env.empty treeModel) w _)
    have k := treePerm w hw.2.2
    rw [eq, eq'] at k
    rwa [listTerm_eval, listTerm_eval] at k
  next =>
    intro h
    induction h with
    | nil => exact jointEmptyPerm
    | cons a _ ih => exact jointKeepApply (term a) _ _ ih
    | swap a b xs => exact jointSwapApply (term b) (term a) _ _ (jointReflexive (listTerm xs))
    | trans _ _ l r => exact jointTransApply l r

def keyFormula : BinderTrial.Bits -> FormulaCode
  | .tip => .one
  | .pair l r => .tensor (keyFormula l) (keyFormula r)

theorem keyFormula_inj : Function.Injective keyFormula := by
  intro x y
  induction x generalizing y with
  | tip => cases y <;> intro h <;> first | rfl | cases h
  | pair l r ih jh =>
    cases y with
    | tip => intro h; cases h
    | pair a b =>
      intro h
      have eq := FormulaCode.tensor.inj h
      exact congr (congrArg BinderTrial.Bits.pair (ih eq.1)) (jh eq.2)

def asKey (x : Key) := keyFormula (pack x)

theorem reflectPerm {A B : Type} (f : A -> B) (inj : Function.Injective f)
    {xs ys : List A} (p : List.Perm (xs.map f) (ys.map f)) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h := p.length_eq
    simp at h
    rw [List.length_eq_zero_iff.mp h.symm]
  | cons a xs ih =>
    rw [List.map_cons] at p
    have m := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    cases m; rename_i b hb
    have eq := inj hb.2
    subst b
    cases List.append_of_mem hb.1; rename_i l hl
    cases hl; rename_i r e
    subst ys
    have mid : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
    have q := p.trans (mid.map f)
    rw [List.map_cons] at q
    exact (List.Perm.cons a (ih (List.Perm.cons_inv q))).trans mid.symm

theorem permTransfer (xs ys : List Key) :
    JointDerives permutationFamily .free [] (perm (listTerm xs) (listTerm ys)) <->
      exists w, Internal.Holds
        (Internal.perm (Internal.context (xs.map asKey)) (Internal.context (ys.map asKey)) w) := by
  rw [jointPermIff, Internal.perm_iff]
  exact Iff.intro (List.Perm.map asKey) (reflectPerm asKey (fun _ _ h =>
    pack_inj (keyFormula_inj h)))

end Logic.Reasoning.Specification.Propositional.PermutationTheory
