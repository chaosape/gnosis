import Logic.Reasoning.Specification.Indexed.Traversal
import Logic.Reasoning.Adequacy.Quantified.Action

/-! G1: agreement between substitution actions in the indexed adapter
and substitution in the deeply embedded binding syntax. -/

namespace Logic.Reasoning.Adequacy.Quantified.Traversal

open Logic.HigherOrder
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open BinderTrial (Bits)
open Logic.Reasoning.Adequacy.Quantified (data tree)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness

namespace Syntax
open Specification.Indexed.Traversal (Eval)

open _root_.Logic.Reasoning.Adequacy.Quantified.Action
open _root_.Logic.Reasoning.Specification.Indexed.Traversal
open _root_.Logic.Reasoning.Specification.Indexed (leaf fork)
open _root_.Logic.Reasoning.Specification.Indexed.Lookup (up)

variable {S : _root_.Logic.HigherOrder.Signature} {N G D K : List (Ty S.arity)}

/-- An indexed predicate-position environment realizes a typed predicate
renaming.  Each source slot is mapped to the literal code of its target slot;
term arguments are not evaluated by this action. -/
def SlotRenames {P Q : List (List (Ty S.arity))} (e : Bits)
    (rho : Renaming P Q) : Prop :=
  forall {J : List (Ty S.arity)} (i : _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot P J),
    _root_.Logic.Reasoning.Specification.Indexed.Action.Eval
      (_root_.Logic.Reasoning.Specification.Indexed.Action.lookup e (data i))
      (_root_.Logic.Reasoning.Specification.Indexed.Terms.varCode (data (rho i)))

theorem slotRenames_lift {P Q : List (List (Ty S.arity))}
    {e : Bits} {rho : Renaming P Q} (h : SlotRenames e rho)
    (B : List (Ty S.arity)) :
    SlotRenames (_root_.Logic.Reasoning.Specification.Indexed.Action.under e)
      (liftRenaming B rho) := by
  intro J i
  cases i with
  | here => exact .keep
  | there i => exact .lift (h i) (.variableAt .weaken)

private theorem renameFormulaGeneral
    {H : List (Ty S.arity)} {P Q : List (List (Ty S.arity))} (a :
      _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P H)
    (e : Bits) (rho : Renaming P Q) (h : SlotRenames e rho) :
    Eval (act (slots e) (data a)) (data (a.rename rho)) :=
  match a with
  | .fixed _ => .fixedSlot
  | .pred i _ => .predSlot (h i)
  | .tensor x y =>
      .tensor (renameFormulaGeneral x e rho h)
        (renameFormulaGeneral y e rho h)
  | .lolli x y =>
      .lolli (renameFormulaGeneral x e rho h)
        (renameFormulaGeneral y e rho h)
  | .conj x y =>
      .conj (renameFormulaGeneral x e rho h)
        (renameFormulaGeneral y e rho h)
  | .plus x y =>
      .plus (renameFormulaGeneral x e rho h)
        (renameFormulaGeneral y e rho h)
  | .bang x => .bang (renameFormulaGeneral x e rho h)
  | .all _ x => .all .enterTSlot (renameFormulaGeneral x e rho h)
  | .ex _ x => .ex .enterTSlot (renameFormulaGeneral x e rho h)
  | .nabla _ _ x =>
      .nabla .enterTSlot (renameFormulaGeneral x e rho h)
  | .allPred B x =>
      .allPred .enterPSlot
        (renameFormulaGeneral x
          (_root_.Logic.Reasoning.Specification.Indexed.Action.under e)
          (liftRenaming B rho) (slotRenames_lift h B))
  | .exPred B x =>
      .exPred .enterPSlot
        (renameFormulaGeneral x
          (_root_.Logic.Reasoning.Specification.Indexed.Action.under e)
          (liftRenaming B rho) (slotRenames_lift h B))

/-- Slot traversal agrees with renaming every predicate occurrence while
preserving all term arguments and the entire surrounding binder structure. -/
theorem formula_rename {P Q : List (List (Ty S.arity))} {e : Bits}
    {rho : Renaming P Q} (h : SlotRenames e rho)
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G) :
    Eval (act (slots e) (data a)) (data (a.rename rho)) :=
  renameFormulaGeneral a e rho h

theorem formula_rename_output_unique {P Q : List (List (Ty S.arity))}
    {e : Bits} {rho : Renaming P Q} (h : SlotRenames e rho)
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G)
    {y : Bits} (action : Eval (act (slots e) (data a)) y) :
    y = data (a.rename rho) :=
  functional action (formula_rename h a)

theorem formula_rename_iff {P Q : List (List (Ty S.arity))}
    {e : Bits} {rho : Renaming P Q} (h : SlotRenames e rho)
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G)
    (y : Bits) :
    Eval (act (slots e) (data a)) y <-> y = data (a.rename rho) :=
  Iff.intro (formula_rename_output_unique h a) (fun equality => by
    subst y
    exact formula_rename h a)

/-- A code fragment realizes a typed predicate replacement when every typed
slot selects exactly the quotation of its replacement formula. -/
def ReplacementRealizes {P Q : List (List (Ty S.arity))}
    {H : List (Ty S.arity)} (r : Bits) (rho : Replacement S N P Q H) : Prop :=
  forall {J : List (Ty S.arity)}
    (i : _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot P J),
    Eval (select r (data J) (data i)) (data (rho i))

private def weakenMany : (P : List (Ty S.arity)) -> {H : List (Ty S.arity)} ->
    {A : Ty S.arity} -> Logic.HigherOrder.Term S H A ->
      Logic.HigherOrder.Term S (P ++ H) A
  | [], _, _, t => t
  | a :: P, _, _, t => Logic.HigherOrder.weaken a (weakenMany P t)

private def shiftVarMany : (P : List (Ty S.arity)) -> {H : List (Ty S.arity)} ->
    {A : Ty S.arity} -> Logic.HigherOrder.Var H A ->
      Logic.HigherOrder.Var (P ++ H) A
  | [], _, _, v => v
  | _ :: P, _, _, v => .there (shiftVarMany P v)

private theorem weakenMany_var (P : List (Ty S.arity)) {H : List (Ty S.arity)}
    {A : Ty S.arity} (v : Logic.HigherOrder.Var H A) :
    weakenMany P (.var v) = .var (shiftVarMany P v) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      simp only [weakenMany, shiftVarMany, Logic.HigherOrder.weaken,
        Logic.HigherOrder.rename, ih]

private def shiftVarBits : List (Ty S.arity) -> Bits -> Bits
  | [], i => i
  | _ :: P, i => up (shiftVarBits P i)

private def prefixBits : List (Ty S.arity) -> Bits
  | [] => leaf 0
  | _ :: P => up (prefixBits P)

private theorem prefixBits_append_single (P : List (Ty S.arity)) (s : Ty S.arity) :
    prefixBits (P ++ [s]) = up (prefixBits P) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      change up (prefixBits (P ++ [s])) = up (up (prefixBits P))
      rw [ih]

private theorem putVar_shiftVarMany (P : List (Ty S.arity))
    {H : List (Ty S.arity)} {A : Ty S.arity} (v : Logic.HigherOrder.Var H A) :
    tree (putVar (shiftVarMany P v)) = shiftVarBits P (tree (putVar v)) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      change fork (leaf 1) (tree (putVar (shiftVarMany P v))) =
        up (shiftVarBits P (tree (putVar v)))
      rw [ih]
      rfl

private theorem shiftVarBits_zero (P : List (Ty S.arity)) :
    shiftVarBits P (leaf 0) = prefixBits P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      change up (shiftVarBits P (leaf 0)) = up (prefixBits P)
      rw [ih]

private def formalCode (B : List (Ty S.arity)) : Bits -> Bits
  | i => match B with
    | [] => leaf 0
    | _ :: rest => fork
        (_root_.Logic.Reasoning.Specification.Indexed.Terms.varCode i)
        (formalCode rest (up i))

private theorem formalCode_eval (B : List (Ty S.arity)) (i : Bits) :
    Eval (formal (data B) i) (formalCode B i) := by
  induction B generalizing i with
  | nil => exact .emptyFormal
  | cons s B ih =>
      change Eval (formal (fork (data s) (data B)) i) _
      exact .moreFormal (ih (up i))

private def shiftCode : List (Ty S.arity) -> Code -> Code
  | [], c => c
  | _ :: P, c => .pair (.nat 1) (shiftCode P c)

private theorem tree_shiftCode (P : List (Ty S.arity)) (c : Code) :
    tree (shiftCode P c) = shiftVarBits P (tree c) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      change fork (leaf 1) (tree (shiftCode P c)) = up (shiftVarBits P (tree c))
      rw [ih]
      rfl

private theorem putVar_shiftVarMany_code (P : List (Ty S.arity))
    {H : List (Ty S.arity)} {A : Ty S.arity} (v : Logic.HigherOrder.Var H A) :
    putVar (shiftVarMany P v) = shiftCode P (putVar v) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      change Code.pair (Code.nat 1) (putVar (shiftVarMany P v)) =
        Code.pair (Code.nat 1) (shiftCode P (putVar v))
      rw [ih]

private theorem putTerm_weakenMany_var (P : List (Ty S.arity))
    {H : List (Ty S.arity)} {A : Ty S.arity} (v : Logic.HigherOrder.Var H A) :
    putTerm (weakenMany P (.var v)) =
      .pair (.nat 0) (shiftCode P (putVar v)) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      rw [weakenMany_var]
      change Code.pair (Code.nat 0)
          (Code.pair (Code.nat 1) (putVar (shiftVarMany P v))) =
        Code.pair (Code.nat 0)
          (Code.pair (Code.nat 1) (shiftCode P (putVar v)))
      rw [putVar_shiftVarMany_code]

private theorem tree_putTerm_weakenMany (P : List (Ty S.arity))
    {H : List (Ty S.arity)} {A : Ty S.arity} (v : Logic.HigherOrder.Var H A) :
    tree (putTerm (weakenMany P (.var v))) =
      fork (leaf 0) (shiftVarBits P (tree (putVar v))) := by
  rw [putTerm_weakenMany_var]
  change fork (leaf 0) (tree (shiftCode P (putVar v))) = _
  rw [tree_shiftCode]

private theorem shiftCode_step (P : List (Ty S.arity)) (s : Ty S.arity) (c : Code) :
    shiftCode P (Code.pair (Code.nat 1) c) = shiftCode (s :: P) c := by
  induction P generalizing c with
  | nil => rfl
  | cons a P ih =>
      simp only [shiftCode]
      exact congrArg (Code.pair (Code.nat 1)) (ih c)

private theorem packedShiftedCode (P : List (Ty S.arity))
    (B H : List (Ty S.arity)) :
    tree (packVars B (fun {A} (v : Logic.HigherOrder.Var B A) =>
      Code.pair (Code.nat 0)
        (shiftCode P (putVar (formalVar (G := H) v))))) =
      formalCode B (prefixBits P) := by
  induction B generalizing P H with
  | nil =>
      simp only [formalCode, packVars, tree]
  | cons t B ih =>
      simp only [packVars, formalCode, tree, formalVar, putVar]
      have head : tree (shiftCode P (Code.nat 0)) = prefixBits P := by
        rw [tree_shiftCode]
        change shiftVarBits P (leaf 0) = prefixBits P
        exact shiftVarBits_zero P
      rw [head]
      have tailEq :
          (fun {A} (v : Logic.HigherOrder.Var B A) =>
            Code.pair (Code.nat 0)
              (shiftCode P (Code.pair (Code.nat 1) (putVar (formalVar (G := H) v))))) =
          (fun {A} (v : Logic.HigherOrder.Var B A) =>
            Code.pair (Code.nat 0)
              (shiftCode (t :: P) (putVar (formalVar (G := H) v)))) := by
        funext A v
        exact congrArg (Code.pair (Code.nat 0)) (shiftCode_step P t _)
      rw [tailEq]
      change fork (fork (leaf 0) (prefixBits P))
          (tree (packVars B (fun {A} (v : Logic.HigherOrder.Var B A) =>
            Code.pair (Code.nat 0)
              (shiftCode (t :: P) (putVar (formalVar (G := H) v)))))) =
        fork (fork (leaf 0) (prefixBits P))
          (formalCode B (up (prefixBits P)))
      rw [ih (t :: P) H]
      rfl

private theorem formalArgumentsCode (B H : List (Ty S.arity)) :
    data (X := Substitution S B (B ++ H)) (formalArguments (S := S) B H) =
      formalCode B (leaf 0) := by
  simpa only [data, tree, put, Codec.put, formalArguments, putTerm,
    shiftCode, prefixBits] using packedShiftedCode [] B H

private theorem shiftRenames {P : List (List (Ty S.arity))}
    (B : List (Ty S.arity)) :
    SlotRenames (_root_.Logic.Reasoning.Specification.Indexed.Action.shift)
      (fun {J} (i : _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot P J) =>
      (_root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot.there i :
        _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot (B :: P) J)) :=
  fun _ => .weaken

private theorem replacement_lift {P Q : List (List (Ty S.arity))}
    {H : List (Ty S.arity)} {r : Bits}
    {rho : Replacement S N P Q H} (h : ReplacementRealizes r rho)
    (B : List (Ty S.arity)) :
    ReplacementRealizes (raiseLabels r) (Replacement.lift B rho) := by
  intro J i
  cases i with
  | here =>
      have formalArgs : Eval (formal (data B) (leaf 0))
          (data (X := Substitution S B (B ++ H))
            (formalArguments (S := S) B H)) := by
        rw [formalArgumentsCode B H]
        exact formalCode_eval B (leaf 0)
      exact .newest formalArgs
  | there i =>
      exact .older (h i) (formula_rename (shiftRenames B) (rho i))

/-- Finite predicate argument vectors transform pointwise under an environment. -/
theorem many {e : Bits} {sigma : Logic.HigherOrder.Substitution S G D}
    (h : Realizes e sigma) (arguments : Logic.HigherOrder.Substitution S K G) :
    _root_.Logic.Reasoning.Specification.Indexed.Action.Eval
      (_root_.Logic.Reasoning.Specification.Indexed.Action.many e (table arguments))
      (table (Logic.HigherOrder.Quantified.composeSubstitution arguments sigma)) :=
  transform h arguments

private theorem vectorMany {n : Nat} {d : Fin n -> Ty S.arity}
    {e : Bits} {sigma : Logic.HigherOrder.Substitution S G D}
    (h : Realizes e sigma)
    (arguments : (i : Fin n) -> _root_.Logic.HigherOrder.Term S G (d i)) :
    _root_.Logic.Reasoning.Specification.Indexed.Action.Eval
      (_root_.Logic.Reasoning.Specification.Indexed.Action.many e (data arguments))
      (data (fun i => Logic.HigherOrder.subst sigma (arguments i))) := by
  induction n with
  | zero =>
      simp only [data, tree, put, packFin]
      exact .none
  | succ n ih =>
      simp only [data, tree, put, packFin]
      exact .more (runTerm h (arguments 0)) (ih (fun i => arguments i.succ))

private theorem termEval {e : Bits} {sigma : Logic.HigherOrder.Substitution S G D}
    (h : Realizes e sigma) {s : Ty S.arity} (t : Logic.HigherOrder.Term S G s) :
    _root_.Logic.Reasoning.Specification.Indexed.Action.Eval
      (_root_.Logic.Reasoning.Specification.Indexed.Action.run e (data t))
      (data (Logic.HigherOrder.subst sigma t)) :=
  runTerm h t

private theorem legacyGeneral {G : List (Ty S.arity)}
    (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    forall (D : List (Ty S.arity)) {e : Bits}
      {sigma : Logic.HigherOrder.Substitution S G D},
      Realizes e sigma ->
        Eval (legacy e (data a))
          (data (Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula sigma a)) := by
  let motive (G : List (Ty S.arity))
      (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) : Prop :=
    forall (D : List (Ty S.arity)) {e : Bits}
      {sigma : Logic.HigherOrder.Substitution S G D},
      Realizes e sigma ->
        Eval (legacy e (data a))
          (data (Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula sigma a))
  change motive G a
  induction a using
      _root_.Logic.HigherOrder.Nominal.Inductive.Positive.Formula.rec
      (motive_2 := fun _ _ _ _ => True) with
  | atom _ args =>
      intro D e sigma h
      exact .atom (vectorMany h args)
  | equal x y =>
      intro D e sigma h
      exact .equal (termEval h x) (termEval h y)
  | fresh _ _ x y =>
      intro D e sigma h
      exact .fresh (termEval h x) (termEval h y)
  | tensor a b ah bh =>
      intro D e sigma h
      exact .oldtensor (ah D h) (bh D h)
  | lolli a b ah bh =>
      intro D e sigma h
      exact .oldlolli (ah D h) (bh D h)
  | conj a b ah bh =>
      intro D e sigma h
      exact .oldconj (ah D h) (bh D h)
  | plus a b ah bh =>
      intro D e sigma h
      exact .oldplus (ah D h) (bh D h)
  | bang a ah =>
      intro D e sigma h
      exact .oldBang (ah D h)
  | all s a ah =>
      intro D e sigma h
      exact .oldAll (ah (s :: D) (lift h s))
  | ex s a ah =>
      intro D e sigma h
      exact .oldEx (ah (s :: D) (lift h s))
  | nabla s _ a ah =>
      intro D e sigma h
      exact .oldNabla (ah (s :: D) (lift h s))
  | one =>
      intro D e sigma h
      exact .oldOne
  | top =>
      intro D e sigma h
      exact .oldTop
  | zero =>
      intro D e sigma h
      exact .oldZero
  | mu _ _ args =>
      intro D e sigma h
      exact .mu (many h args)
  | _ => simp

/-- Substitution acts through every fixed positive formula leaf.  Recursive
family tables and selected slots stay literal because their binders are
captured by the outer structure. -/
theorem legacy {e : Bits} {sigma : Logic.HigherOrder.Substitution S G D}
    (h : Realizes e sigma)
    (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    Eval (legacy e (data a))
      (data (Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula sigma a)) := by
  exact legacyGeneral a D h

private theorem formulaGeneral {P : List (List (Ty S.arity))}
    {G : List (Ty S.arity)}
    (a : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G) :
    forall (D : List (Ty S.arity)) {e : Bits}
      {sigma : Logic.HigherOrder.Substitution S G D},
      Realizes e sigma -> Eval (act (terms e) (data a)) (data (a.substitute sigma)) := by
  match a with
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.fixed a =>
      intro D e sigma h
      exact .fixedTerm (legacy h a)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.pred _ args =>
      intro D e sigma h
      exact .predTerm (many h args)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.tensor a b =>
      intro D e sigma h
      exact .tensor (formulaGeneral a D h) (formulaGeneral b D h)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.lolli a b =>
      intro D e sigma h
      exact .lolli (formulaGeneral a D h) (formulaGeneral b D h)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.conj a b =>
      intro D e sigma h
      exact .conj (formulaGeneral a D h) (formulaGeneral b D h)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.plus a b =>
      intro D e sigma h
      exact .plus (formulaGeneral a D h) (formulaGeneral b D h)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.bang a =>
      intro D e sigma h
      exact .bang (formulaGeneral a D h)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.all s a =>
      intro D e sigma h
      exact .all .enterTTerm (formulaGeneral a (s :: D) (lift h s))
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.ex s a =>
      intro D e sigma h
      exact .ex .enterTTerm (formulaGeneral a (s :: D) (lift h s))
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.nabla s _ a =>
      intro D e sigma h
      exact .nabla .enterTTerm (formulaGeneral a (s :: D) (lift h s))
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.allPred K a =>
      intro D e sigma h
      exact .allPred .enterPTerm (formulaGeneral a D h)
  | _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.exPred K a =>
      intro D e sigma h
      exact .exPred .enterPTerm (formulaGeneral a D h)
  termination_by structural a

/-- The term action agrees with capture-avoiding substitution throughout the
complete binding formula grammar. -/
theorem formula {P : List (List (Ty S.arity))} {e : Bits}
    {sigma : Logic.HigherOrder.Substitution S G D} (h : Realizes e sigma)
    (a : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G) :
    Eval (act (terms e) (data a)) (data (a.substitute sigma)) := by
  exact formulaGeneral a D h

private theorem replacement_mapTerms {P Q : List (List (Ty S.arity))}
    {H : List (Ty S.arity)} {r : Bits} {rho : Replacement S N P Q H}
    (h : ReplacementRealizes r rho) (s : Ty S.arity) :
    ReplacementRealizes
      (moveCaptures (_root_.Logic.Reasoning.Specification.Indexed.Action.shift) r)
      (rho.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s)) := by
  intro J i
  cases Action.manyBinders (Action.weakening s) J with
  | intro f facts =>
      exact .captured (h i) facts.1 (formula facts.2 (rho i))

private theorem replacement_open {P Q : List (List (Ty S.arity))}
    {F J : List (Ty S.arity)} {rho : Replacement S N P Q F}
    (i : _root_.Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot P J)
    (args : Substitution S J F) :
    Eval (act (terms (_root_.Logic.Reasoning.Specification.Indexed.Action.append
          (table args) _root_.Logic.Reasoning.Specification.Indexed.Action.unitEnv))
        (data (rho i)))
      (data ((rho i).openArguments args)) := by
  have env : Realizes
      (_root_.Logic.Reasoning.Specification.Indexed.Action.append
        (table args) _root_.Logic.Reasoning.Specification.Indexed.Action.unitEnv)
      (_root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.appendSubstitution
        args Logic.HigherOrder.Term.var) :=
    appendEnv empty args
  simpa only [_root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula.openArguments]
    using formula env (rho i)

private theorem replacementFormulaGeneral
    {F : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P F)
    (r : Bits) (rho : Replacement S N P Q F)
    (h : ReplacementRealizes r rho) :
    Eval (act (replace r) (data a)) (data (a.replace rho)) :=
  match a with
  | .fixed _ => .fixedRep
  | .pred i args => .predRep (h i) (replacement_open i args)
  | .tensor x y =>
      .tensor (replacementFormulaGeneral x r rho h)
        (replacementFormulaGeneral y r rho h)
  | .lolli x y =>
      .lolli (replacementFormulaGeneral x r rho h)
        (replacementFormulaGeneral y r rho h)
  | .conj x y =>
      .conj (replacementFormulaGeneral x r rho h)
        (replacementFormulaGeneral y r rho h)
  | .plus x y =>
      .plus (replacementFormulaGeneral x r rho h)
        (replacementFormulaGeneral y r rho h)
  | .bang x => .bang (replacementFormulaGeneral x r rho h)
  | .all s x =>
      .all .enterTRep
        (replacementFormulaGeneral x
          (moveCaptures (_root_.Logic.Reasoning.Specification.Indexed.Action.shift) r)
          (rho.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s))
          (replacement_mapTerms h s))
  | .ex s x =>
      .ex .enterTRep
        (replacementFormulaGeneral x
          (moveCaptures (_root_.Logic.Reasoning.Specification.Indexed.Action.shift) r)
          (rho.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s))
          (replacement_mapTerms h s))
  | .nabla s _ x =>
      .nabla .enterTRep
        (replacementFormulaGeneral x
          (moveCaptures (_root_.Logic.Reasoning.Specification.Indexed.Action.shift) r)
          (rho.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s))
          (replacement_mapTerms h s))
  | .allPred B x =>
      .allPred .enterPRep
        (replacementFormulaGeneral x (raiseLabels r) (rho.lift B)
          (replacement_lift h B))
  | .exPred B x =>
      .exPred .enterPRep
        (replacementFormulaGeneral x (raiseLabels r) (rho.lift B)
          (replacement_lift h B))

/-- Indexed replacement traversal agrees with binding-formula replacement,
including capture movement beneath term binders and predicate lifting. -/
theorem formula_replace {P Q : List (List (Ty S.arity))}
    {F : List (Ty S.arity)} {r : Bits} {rho : Replacement S N P Q F}
    (h : ReplacementRealizes r rho)
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P F) :
    Eval (act (replace r) (data a)) (data (a.replace rho)) :=
  replacementFormulaGeneral a r rho h

theorem formula_replace_output_unique {P Q : List (List (Ty S.arity))}
    {F : List (Ty S.arity)} {r : Bits} {rho : Replacement S N P Q F}
    (h : ReplacementRealizes r rho)
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P F)
    {y : Bits} (action : Eval (act (replace r) (data a)) y) :
    y = data (a.replace rho) :=
  functional action (formula_replace h a)

theorem formula_replace_iff {P Q : List (List (Ty S.arity))}
    {F : List (Ty S.arity)} {r : Bits} {rho : Replacement S N P Q F}
    (h : ReplacementRealizes r rho)
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P F)
    (y : Bits) :
    Eval (act (replace r) (data a)) y <-> y = data (a.replace rho) :=
  Iff.intro (formula_replace_output_unique h a) (fun equality => by
    subst y
    exact formula_replace h a)

theorem replacement_single {P : List (List (Ty S.arity))}
    {F : List (Ty S.arity)} {J : List (Ty S.arity)}
    (value : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P (J ++ F)) :
    ReplacementRealizes (supplyOne (data value) original)
      (Replacement.single (P := P) (K := J) (G := F) value) := by
  intro K i
  cases i with
  | here => exact .head
  | there i =>
      have formalArgs : Eval (formal (data K) (leaf 0))
          (data (X := Substitution S K (K ++ F))
            (formalArguments (S := S) K F)) := by
        rw [formalArgumentsCode K F]
        exact formalCode_eval K (leaf 0)
      exact .tail (.keep formalArgs)

/-- Predicate instantiation is the replacement action for a single value.
The value's formal arguments and captures are kept in their declared order. -/
theorem instantiatePredicate {P : List (List (Ty S.arity))}
    {F J : List (Ty S.arity)}
    (a : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N (J :: P) F)
    (value : _root_.Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P (J ++ F)) :
    Eval (act (replace (supplyOne (data value) original)) (data a))
      (data (a.instantiatePredicate value)) :=
  formula_replace (replacement_single value) a

theorem formula_output_unique {P : List (List (Ty S.arity))} {e : Bits}
    {sigma : Logic.HigherOrder.Substitution S G D} (h : Realizes e sigma)
    (a : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G)
    {y : Bits} (action : Eval (act (terms e) (data a)) y) :
    y = data (a.substitute sigma) :=
  functional action (formula h a)

theorem formula_iff {P : List (List (Ty S.arity))} {e : Bits}
    {sigma : Logic.HigherOrder.Substitution S G D} (h : Realizes e sigma)
    (a : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G) (y : Bits) :
    Eval (act (terms e) (data a)) y <-> y = data (a.substitute sigma) :=
  Iff.intro (formula_output_unique h a) (fun equality => by
    subst y
    exact formula h a)

/-- Pointwise action on a formula context, preserving multiplicity and order. -/
theorem context {P : List (List (Ty S.arity))} {e : Bits}
    {sigma : Logic.HigherOrder.Substitution S G D} (h : Realizes e sigma)
    (Gamma : List (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G)) :
    Eval (listAction (terms e) (data Gamma))
      (data (Gamma.map (fun a => a.substitute sigma))) := by
  induction Gamma with
  | nil => exact .nil
  | cons a rest ih => exact .cons (formula h a) ih

theorem derivable_iff {P : List (List (Ty S.arity))} {e : Bits}
    {sigma : Logic.HigherOrder.Substitution S G D} (h : Realizes e sigma)
    (a : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Formula S N P G) (y : Bits) :
    _root_.Logic.Reasoning.Specification.Indexed.Theory.Reach
      _root_.Logic.Reasoning.Specification.Indexed.Traversal.program
      (Specification.Indexed.Theory.mark 1
        (Bits.pair (act (terms e) (data a)) y)) <->
      y = data (a.substitute sigma) := by
  exact (_root_.Logic.Reasoning.Specification.Indexed.Traversal.eval_iff
    (z := act (terms e) (data a)) (t := y)).trans (formula_iff h a y)

end Syntax

end Logic.Reasoning.Adequacy.Quantified.Traversal
