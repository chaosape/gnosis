import Logic.Reasoning.Declarations.Data

/-! Executable equality for generated finite trees. The test is structural
and compares constructor identifiers before comparing fields. It is proved
equal to propositional tree equality, so a positive and negative result is
justified rather than assumed. This is equality on generated data only; it
is not a decision procedure for arbitrary reasoning propositions. -/

namespace Logic.Reasoning.Data

variable {Kind : Type} (grammar : Grammar Kind)

private def allFin (n : Nat) (test : Fin n -> Bool) : Bool :=
  match n with
  | 0 => true
  | n + 1 => test 0 && allFin n (fun index => test index.succ)

private theorem allFin_eq_true_iff (n : Nat) (test : Fin n -> Bool) :
    allFin n test = true <-> forall index : Fin n, test index = true := by
  induction n with
  | zero =>
      constructor
      case mp =>
        intro _ index
        exact Fin.elim0 index
      case mpr =>
        intro _
        rfl
  | succ previous induction =>
      rw [allFin]
      simp only [Bool.and_eq_true]
      constructor
      case mp =>
        intro both index
        cases index with
        | mk value bound =>
            cases value with
            | zero => exact both.1
            | succ older =>
                exact (induction (fun i => test i.succ)).mp both.2
                  (Fin.mk older (Nat.lt_of_succ_lt_succ bound))
      case mpr =>
        intro all
        constructor
        exact all 0
        exact (induction (fun i => test i.succ)).mpr
            (fun index => all index.succ)

/-- Structural equality on generated trees. -/
def Tree.equal {sort : Kind} :
    Tree grammar sort -> Tree grammar sort -> Bool :=
  Tree.fold grammar (fun current => Tree grammar current -> Bool)
    (fun constructor childEqual other =>
      match other with
      | .node otherConstructor otherChildren =>
          if sameId : grammar.constructorId constructor =
              grammar.constructorId otherConstructor then
            let same := grammar.constructorId_injective sameId
            let transported :
                (index : Fin (grammar.fields constructor).length) ->
                  Tree grammar (grammar.fields constructor)[index] :=
              Eq.ndrec
                (motive := fun current =>
                  (index : Fin (grammar.fields current).length) ->
                    Tree grammar (grammar.fields current)[index])
                otherChildren same.symm
            allFin _ (fun index =>
              childEqual index (transported index))
          else
            false)

/-- The executable equality test accepts exactly equal generated trees. -/
theorem Tree.equal_iff {sort : Kind}
    (left right : Tree grammar sort) :
    Tree.equal grammar left right = true <-> left = right := by
  induction left using Tree.rec with
  | node constructor children induction =>
      cases right with
      | node otherConstructor otherChildren =>
          rw [Tree.equal, Tree.fold_node]
          dsimp only
          by_cases sameId : grammar.constructorId constructor =
              grammar.constructorId otherConstructor
          case pos =>
            have same : constructor = otherConstructor :=
                grammar.constructorId_injective sameId
            subst otherConstructor
            cases sameId
            rw [dite_eq_left rfl]
            rw [allFin_eq_true_iff]
            constructor
            case mp =>
              intro all
              congr 1
              funext index
              exact (induction index (otherChildren index)).mp (all index)
            case mpr =>
              intro equal
              cases equal
              intro index
              exact (induction index (children index)).mpr rfl
          case neg =>
            rw [dite_eq_right sameId]
            constructor
            case mp =>
              intro impossible
              cases impossible
            case mpr =>
              intro equal
              have tags := congrArg (Tree.tag grammar) equal
              rw [Tree.tag_node, Tree.tag_node] at tags
              exact False.elim (sameId tags)

/-- A successful equality test supplies tree equality. -/
theorem Tree.equal_sound {sort : Kind}
    {left right : Tree grammar sort}
    (equal : Tree.equal grammar left right = true) : left = right :=
  (Tree.equal_iff grammar left right).mp equal

/-- Tree equality makes the executable test succeed. -/
theorem Tree.equal_complete {sort : Kind}
    {left right : Tree grammar sort}
    (equal : left = right) :
    Tree.equal grammar left right = true :=
  (Tree.equal_iff grammar left right).mpr equal

/-- Different generated trees make the executable test fail. -/
theorem Tree.equal_false_of_ne {sort : Kind}
    {left right : Tree grammar sort}
    (different : (left = right) -> False) :
    Tree.equal grammar left right = false := by
  cases test : Tree.equal grammar left right with
  | false => rfl
  | true => exact False.elim (different
      ((Tree.equal_iff grammar left right).mp test))

end Logic.Reasoning.Data
