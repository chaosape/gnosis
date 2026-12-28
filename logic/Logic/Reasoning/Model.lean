import Logic.Reasoning.Substitution

/-! Independent many-sorted intuitionistic Kripke models for R.
Worlds form a preorder, sorts have constant domains, functions are rigid,
and relations are monotone. No model component mentions derivability. -/

namespace Logic.Reasoning

/-- A reflexively and transitively ordered class of worlds. -/
structure KripkeFrame where
  World : Type
  le : World -> World -> Prop
  refl : forall w, le w w
  trans : forall {u v w}, le u v -> le v w -> le u w

/-- A constant-domain Kripke model for a many-sorted reasoning signature. -/
structure KripkeModel (S : Type) (signature : Signature S) where
  frame : KripkeFrame
  Carrier : S -> Type
  functionInterpretation :
    (f : signature.Function) ->
      ((i : Fin (signature.functionArguments f).length) ->
        Carrier ((signature.functionArguments f)[i])) ->
      Carrier (signature.functionResult f)
  relationInterpretation :
    (p : signature.Relation) -> frame.World ->
      ((i : Fin (signature.relationArguments p).length) ->
        Carrier ((signature.relationArguments p)[i])) -> Prop
  relation_monotone :
    forall (p : signature.Relation) {w v : frame.World}
      (arguments : (i : Fin (signature.relationArguments p).length) ->
        Carrier ((signature.relationArguments p)[i])),
      frame.le w v -> relationInterpretation p w arguments ->
        relationInterpretation p v arguments

variable {S : Type} {signature : Signature S}

/-- An assignment of values to the typed variables in a scope. -/
abbrev Env (model : KripkeModel S signature) (V : List S) : Type :=
  (sort : S) -> Var V sort -> model.Carrier sort

namespace Env

variable {model : KripkeModel S signature} {V W : List S}

variable {model : KripkeModel S signature} {V W : List S}

/-- Extend an environment by the value of its newest variable. -/
def extend (environment : Env model V) {sort : S} (value : model.Carrier sort) :
    Env model (sort :: V) :=
  fun current entry =>
    match entry with
    | .head _ => value
    | .tail _ older => environment current older

/-- Pull an environment back along a variable renaming. -/
def rename (rho : Ren V W) (environment : Env model W) : Env model V :=
  fun sort entry => environment sort (rho sort entry)

end Env

namespace Term

variable {model : KripkeModel S signature} {V W : List S}

/-- Evaluate a typed term. Function symbols use their fixed interpretations
at every world. -/
def eval (environment : Env model V) :
    {sort : S} -> Term signature V sort -> model.Carrier sort
  | _, .var entry => environment _ entry
  | _, .apply symbol arguments =>
      model.functionInterpretation symbol
        (fun i => eval environment (arguments i))

theorem eval_var (environment : Env model V) {sort : S}
    (entry : Var V sort) :
    eval environment (.var entry) = environment sort entry := rfl

theorem eval_extend_head {sort : S} (environment : Env model V)
    (value : model.Carrier sort) :
    eval (Env.extend environment value)
        (.var (Var.head (V := V) sort)) = value := rfl

theorem eval_extend_tail {sort result : S} (environment : Env model V)
    (value : model.Carrier sort) (entry : Var V result) :
    eval (Env.extend environment value) (.var (Var.tail sort entry)) =
      eval environment (.var entry) := rfl

theorem eval_env_congr (left right : Env model V)
    (agree : forall sort entry, left sort entry = right sort entry) :
    forall {sort : S} (term : Term signature V sort),
      eval left term = eval right term := by
  intro sort term
  induction term with
  | var entry => exact agree _ entry
  | apply symbol arguments ih =>
      simp only [eval]
      apply congrArg (model.functionInterpretation symbol)
      funext i
      exact ih i

theorem eval_rename (rho : Ren V W) (environment : Env model W) :
    forall {sort : S} (term : Term signature V sort),
      eval environment (Term.rename rho term) =
        eval (Env.rename rho environment) term := by
  intro sort term
  induction term with
  | var entry => rfl
  | apply symbol arguments ih =>
      simp only [rename, eval]
      apply congrArg (model.functionInterpretation symbol)
      funext i
      exact ih i

end Term

namespace Env

variable {model : KripkeModel S signature} {V W : List S}

/-- Read the image of a substitution in an environment. -/
def subst (sigma : Sub signature V W) (environment : Env model W) :
    Env model V :=
  fun sort entry => Term.eval environment (sigma sort entry)

end Env

namespace Term

variable {model : KripkeModel S signature} {V W : List S}

theorem eval_subst (sigma : Sub signature V W) (environment : Env model W) :
    forall {sort : S} (term : Term signature V sort),
      eval environment (Term.subst sigma term) =
        eval (Env.subst sigma environment) term := by
  intro sort term
  induction term with
  | var entry => rfl
  | apply symbol arguments ih =>
      simp only [subst, eval]
      apply congrArg (model.functionInterpretation symbol)
      funext i
      exact ih i

theorem eval_extend_rename_weaken {sort : S}
    (environment : Env model V) (value : model.Carrier sort) :
    forall {result : S} (term : Term signature V result),
      eval (Env.extend environment value)
          (Term.rename (Ren.weaken sort) term) =
        eval environment term := by
  intro result term
  rw [eval_rename]
  apply eval_env_congr
  intro current entry
  rfl

end Term

namespace Form

variable {model : KripkeModel S signature} {V W : List S}

/-- Intuitionistic forcing for one reasoning formula. Implication and the
universal quantifier range over all future worlds. Existential witnesses
are supplied at the current world. -/
def Forces {V : List S} (model : KripkeModel S signature)
    (world : model.frame.World) (environment : Env model V)
    (formula : Form signature V) : Prop :=
  match formula with
  | .atom predicate arguments =>
      model.relationInterpretation predicate world
        (fun i => Term.eval environment (arguments i))
  | .eq left right =>
      Term.eval environment left = Term.eval environment right
  | .false => False
  | .conj left right =>
      Forces model world environment left /\ Forces model world environment right
  | .disj left right =>
      Forces model world environment left \/ Forces model world environment right
  | .imp antecedent consequent =>
      forall future,
        model.frame.le world future ->
          Forces model future environment antecedent ->
          Forces model future environment consequent
  | .all sort body =>
      forall future,
        model.frame.le world future ->
          forall value : model.Carrier sort,
            Forces model future (Env.extend environment value) body
  | .ex sort body =>
      exists value : model.Carrier sort,
        Forces model world (Env.extend environment value) body

theorem forces_mono (formula : Form signature V) :
    forall (world future : model.frame.World) (environment : Env model V),
      model.frame.le world future ->
        Forces model world environment formula ->
          Forces model future environment formula := by
  induction formula with
  | atom predicate arguments =>
      intro world future environment order holds
      exact model.relation_monotone predicate _ order holds
  | eq left right =>
      intro world future environment order holds
      exact holds
  | false =>
      intro world future environment order holds
      exact holds
  | conj left right leftIH rightIH =>
      intro world future environment order holds
      exact And.intro (leftIH world future environment order holds.1)
        (rightIH world future environment order holds.2)
  | disj left right leftIH rightIH =>
      intro world future environment order holds
      cases holds with
      | inl leftHolds => exact Or.inl (leftIH world future environment order leftHolds)
      | inr rightHolds => exact Or.inr (rightIH world future environment order rightHolds)
  | imp antecedent consequent _ consequentIH =>
      intro world future environment order holds later laterOrder antecedentHolds
      exact holds later (model.frame.trans order laterOrder) antecedentHolds
  | all sort body bodyIH =>
      intro world future environment order holds later laterOrder value
      exact holds later (model.frame.trans order laterOrder) value
  | ex sort body bodyIH =>
      intro world future environment order holds
      cases holds with
      | intro value bodyHolds =>
          exact Exists.intro value
            (bodyIH world future (Env.extend environment value) order bodyHolds)

theorem forces_env_congr (left right : Env model V)
    (agree : forall sort entry, left sort entry = right sort entry)
    (world : model.frame.World) (formula : Form signature V) :
    (Forces model world left formula <-> Forces model world right formula) := by
  induction formula generalizing world with
  | atom predicate arguments =>
      have argumentsEq :
          (fun i => Term.eval left (arguments i)) =
            (fun i => Term.eval right (arguments i)) := by
        funext i
        exact Term.eval_env_congr left right agree (arguments i)
      simp only [Forces]
      rw [argumentsEq]
  | eq leftTerm rightTerm =>
      simp only [Forces]
      rw [Term.eval_env_congr left right agree leftTerm,
        Term.eval_env_congr left right agree rightTerm]
  | false => simp [Forces]
  | conj first second firstIH secondIH =>
      simp only [Forces]
      rw [firstIH left right agree world, secondIH left right agree world]
  | disj first second firstIH secondIH =>
      simp only [Forces]
      rw [firstIH left right agree world, secondIH left right agree world]
  | imp antecedent consequent antecedentIH consequentIH =>
      simp only [Forces]
      constructor
      case mp =>
        intro holds future order antecedentHolds
        have leftAntecedent : Forces model future left antecedent :=
          (antecedentIH left right agree future).mpr antecedentHolds
        exact (consequentIH left right agree future).mp
          (holds future order leftAntecedent)
      case mpr =>
        intro holds future order antecedentHolds
        have rightAntecedent : Forces model future right antecedent :=
          (antecedentIH left right agree future).mp antecedentHolds
        exact (consequentIH left right agree future).mpr
          (holds future order rightAntecedent)
  | all sort body bodyIH =>
      simp only [Forces]
      constructor
      case mp =>
        intro holds future order value
        have extended : forall current entry,
            Env.extend left value current entry =
              Env.extend right value current entry := by
          intro current entry
          cases entry with
          | head _ => rfl
          | tail _ older => exact agree _ older
        exact (bodyIH (Env.extend left value) (Env.extend right value)
          extended future).mp (holds future order value)
      case mpr =>
        intro holds future order value
        have extended : forall current entry,
            Env.extend left value current entry =
              Env.extend right value current entry := by
          intro current entry
          cases entry with
          | head _ => rfl
          | tail _ older => exact agree _ older
        exact (bodyIH (Env.extend left value) (Env.extend right value)
          extended future).mpr (holds future order value)
  | ex sort body bodyIH =>
      simp only [Forces]
      constructor
      case mp =>
        intro existsProof
        cases existsProof with
        | intro value holds =>
            have extended : forall current entry,
                Env.extend left value current entry =
                  Env.extend right value current entry := by
              intro current entry
              cases entry with
              | head _ => rfl
              | tail _ older => exact agree _ older
            exact Exists.intro value
              ((bodyIH (Env.extend left value) (Env.extend right value)
                extended world).mp holds)
      case mpr =>
        intro existsProof
        cases existsProof with
        | intro value holds =>
            have extended : forall current entry,
                Env.extend left value current entry =
                  Env.extend right value current entry := by
              intro current entry
              cases entry with
              | head _ => rfl
              | tail _ older => exact agree _ older
            exact Exists.intro value
              ((bodyIH (Env.extend left value) (Env.extend right value)
                extended world).mpr holds)

theorem forces_congr (world : model.frame.World) (environment : Env model V)
    {left right : Form signature V} (equality : left = right) :
    Forces model world environment left <-> Forces model world environment right := by
  cases equality
  exact Iff.rfl

theorem forces_rename (rho : Ren V W) (world : model.frame.World)
    (environment : Env model W) (formula : Form signature V) :
    Forces model world environment (Form.rename rho formula) <->
      Forces model world (Env.rename rho environment) formula := by
  induction formula generalizing W world environment with
  | atom predicate arguments =>
      have argumentsEq :
          (fun i => Term.eval environment
            (Form.renameRelationArguments rho arguments i)) =
          (fun i => Term.eval (Env.rename rho environment) (arguments i)) := by
        funext i
        exact Term.eval_rename rho environment (arguments i)
      simp only [rename, Forces]
      rw [argumentsEq]
  | eq leftTerm rightTerm =>
      simp only [rename, Forces]
      rw [Term.eval_rename rho environment leftTerm,
        Term.eval_rename rho environment rightTerm]
  | false => simp [rename, Forces]
  | conj first second firstIH secondIH =>
      simp only [rename, Forces]
      rw [firstIH rho world environment, secondIH rho world environment]
  | disj first second firstIH secondIH =>
      simp only [rename, Forces]
      rw [firstIH rho world environment, secondIH rho world environment]
  | imp antecedent consequent antecedentIH consequentIH =>
      simp only [rename, Forces]
      constructor
      case mp =>
        intro holds future order antecedentHolds
        exact (consequentIH rho future environment).mp
          (holds future order
            ((antecedentIH rho future environment).mpr antecedentHolds))
      case mpr =>
        intro holds future order antecedentHolds
        exact (consequentIH rho future environment).mpr
          (holds future order
            ((antecedentIH rho future environment).mp antecedentHolds))
  | all sort body bodyIH =>
      simp only [rename, Forces]
      constructor
      case mp =>
        intro holds future order value
        have pulled : forall current entry,
            Env.rename (Ren.lift sort rho) (Env.extend environment value)
                current entry =
              Env.extend (Env.rename rho environment) value current entry := by
          intro current entry
          cases entry with
          | head _ => rfl
          | tail _ older => rfl
        exact (forces_env_congr _ _ pulled future _).mp
          ((bodyIH (Ren.lift sort rho) future (Env.extend environment value)).mp
            (holds future order value))
      case mpr =>
        intro holds future order value
        have pulled : forall current entry,
            Env.rename (Ren.lift sort rho) (Env.extend environment value)
                current entry =
              Env.extend (Env.rename rho environment) value current entry := by
          intro current entry
          cases entry with
          | head _ => rfl
          | tail _ older => rfl
        exact (bodyIH (Ren.lift sort rho) future (Env.extend environment value)).mpr
          ((forces_env_congr _ _ pulled future _).mpr
            (holds future order value))
  | ex sort body bodyIH =>
      simp only [rename, Forces]
      constructor
      case mp =>
        intro existsProof
        cases existsProof with
        | intro value holds =>
            have pulled : forall current entry,
                Env.rename (Ren.lift sort rho) (Env.extend environment value)
                    current entry =
                  Env.extend (Env.rename rho environment) value current entry := by
              intro current entry
              cases entry with
              | head _ => rfl
              | tail _ older => rfl
            exact Exists.intro value
              ((forces_env_congr _ _ pulled world _).mp
                ((bodyIH (Ren.lift sort rho) world
                  (Env.extend environment value)).mp holds))
      case mpr =>
        intro existsProof
        cases existsProof with
        | intro value holds =>
            have pulled : forall current entry,
                Env.rename (Ren.lift sort rho) (Env.extend environment value)
                    current entry =
                  Env.extend (Env.rename rho environment) value current entry := by
              intro current entry
              cases entry with
              | head _ => rfl
              | tail _ older => rfl
            exact Exists.intro value
              ((bodyIH (Ren.lift sort rho) world
                  (Env.extend environment value)).mpr
                ((forces_env_congr _ _ pulled world _).mpr holds))

theorem forces_subst (sigma : Sub signature V W)
    (world : model.frame.World) (environment : Env model W)
    (formula : Form signature V) :
    Forces model world environment (Form.subst sigma formula) <->
      Forces model world (Env.subst sigma environment) formula := by
  induction formula generalizing W world environment with
  | atom predicate arguments =>
      have argumentsEq :
          (fun i => Term.eval environment
            (Form.substRelationArguments sigma arguments i)) =
          (fun i => Term.eval (Env.subst sigma environment) (arguments i)) := by
        funext i
        exact Term.eval_subst sigma environment (arguments i)
      simp only [subst, Forces]
      rw [argumentsEq]
  | eq leftTerm rightTerm =>
      simp only [subst, Forces]
      rw [Term.eval_subst sigma environment leftTerm,
        Term.eval_subst sigma environment rightTerm]
  | false => simp [subst, Forces]
  | conj first second firstIH secondIH =>
      simp only [subst, Forces]
      rw [firstIH sigma world environment, secondIH sigma world environment]
  | disj first second firstIH secondIH =>
      simp only [subst, Forces]
      rw [firstIH sigma world environment, secondIH sigma world environment]
  | imp antecedent consequent antecedentIH consequentIH =>
      simp only [subst, Forces]
      constructor
      case mp =>
        intro holds future order antecedentHolds
        exact (consequentIH sigma future environment).mp
          (holds future order
            ((antecedentIH sigma future environment).mpr antecedentHolds))
      case mpr =>
        intro holds future order antecedentHolds
        exact (consequentIH sigma future environment).mpr
          (holds future order
            ((antecedentIH sigma future environment).mp antecedentHolds))
  | all sort body bodyIH =>
      simp only [subst, Forces]
      constructor
      case mp =>
        intro holds future order value
        have agreement : forall current entry,
            Env.subst (Sub.lift sort sigma) (Env.extend environment value)
                current entry =
              Env.extend (Env.subst sigma environment) value current entry := by
          intro current entry
          cases entry with
          | head _ => rfl
          | tail _ older =>
              exact Term.eval_extend_rename_weaken environment value
                (sigma current older)
        exact (forces_env_congr _ _ agreement future _).mp
          ((bodyIH (Sub.lift sort sigma) future
            (Env.extend environment value)).mp (holds future order value))
      case mpr =>
        intro holds future order value
        have agreement : forall current entry,
            Env.subst (Sub.lift sort sigma) (Env.extend environment value)
                current entry =
              Env.extend (Env.subst sigma environment) value current entry := by
          intro current entry
          cases entry with
          | head _ => rfl
          | tail _ older =>
              exact Term.eval_extend_rename_weaken environment value
                (sigma current older)
        exact (bodyIH (Sub.lift sort sigma) future
            (Env.extend environment value)).mpr
          ((forces_env_congr _ _ agreement future _).mpr
            (holds future order value))
  | ex sort body bodyIH =>
      simp only [subst, Forces]
      constructor
      case mp =>
        intro existsProof
        cases existsProof with
        | intro value holds =>
            have agreement : forall current entry,
                Env.subst (Sub.lift sort sigma) (Env.extend environment value)
                    current entry =
                  Env.extend (Env.subst sigma environment) value current entry := by
              intro current entry
              cases entry with
              | head _ => rfl
              | tail _ older =>
                  exact Term.eval_extend_rename_weaken environment value
                    (sigma current older)
            exact Exists.intro value
              ((forces_env_congr _ _ agreement world _).mp
                ((bodyIH (Sub.lift sort sigma) world
                  (Env.extend environment value)).mp holds))
      case mpr =>
        intro existsProof
        cases existsProof with
        | intro value holds =>
            have agreement : forall current entry,
                Env.subst (Sub.lift sort sigma) (Env.extend environment value)
                    current entry =
                  Env.extend (Env.subst sigma environment) value current entry := by
              intro current entry
              cases entry with
              | head _ => rfl
              | tail _ older =>
                  exact Term.eval_extend_rename_weaken environment value
                    (sigma current older)
            exact Exists.intro value
              ((bodyIH (Sub.lift sort sigma) world
                  (Env.extend environment value)).mpr
                ((forces_env_congr _ _ agreement world _).mpr holds))

theorem forces_open {sort : S} (value : Term signature V sort)
    (world : model.frame.World) (environment : Env model V)
    (body : Form signature (sort :: V)) :
    Forces model world environment (Form.openBinder value body) <->
      Forces model world (Env.extend environment (Term.eval environment value)) body := by
  unfold Form.openBinder
  rw [forces_subst]
  apply forces_env_congr
  intro current entry
  cases entry with
  | head _ => rfl
  | tail _ older => rfl

theorem forces_extend_rename_weaken {sort : S}
    (world : model.frame.World) (environment : Env model V)
    (value : model.Carrier sort) (formula : Form signature V) :
    Forces model world (Env.extend environment value)
        (Form.rename (Ren.weaken sort) formula) <->
      Forces model world environment formula := by
  rw [forces_rename]
  apply forces_env_congr
  intro current entry
  rfl

end Form

end Logic.Reasoning
