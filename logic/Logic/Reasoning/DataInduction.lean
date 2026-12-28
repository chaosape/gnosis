import Logic.Reasoning.Declarations.Data
import Logic.Reasoning.Structure

/-! Constructor descriptions for R data sorts and syntax for structural
induction cases.  A description selects constructor functions from an R
signature.  Their argument lists are exactly the recursive fields, so no
function symbol can acquire a negative or non-data field by accident. -/

namespace Logic.Reasoning

/-- A chosen collection of constructor functions in an R signature.  Every
function symbol in the collection has its ordinary R argument list as its
recursive data fields. -/
structure DataDescription (S : Type) (signature : Signature S) where
  Constructor : Type
  function : Constructor -> signature.Function
  function_injective : forall {left right : Constructor},
    function left = function right -> left = right

namespace DataDescription

variable {S : Type} {signature : Signature S}
variable (description : DataDescription S signature)

/-- The result sort is computed from the signature function. -/
abbrev resultSort (constructor : description.Constructor) : S :=
  signature.functionResult (description.function constructor)

/-- Constructors whose result has a specified sort. -/
abbrev ConstructorAt (sort : S) := {constructor : description.Constructor //
  description.resultSort constructor = sort}

/-- The finite constructor grammar induced by a data description. -/
abbrev grammar : Data.Grammar S where
  Constructor := description.ConstructorAt
  constructorId := fun constructor =>
    signature.functionId (description.function constructor.1)
  constructorId_injective := by
    intro sort left right equal
    apply Subtype.ext
    apply description.function_injective
    exact signature.functionId_injective equal
  fields := fun constructor =>
    signature.functionArguments (description.function constructor.1)

/-- The carrier of a described sort is the generated finite tree carrier. -/
abbrev Carrier (sort : S) := Data.Tree (grammar description) sort

/-- A malformed description cannot reuse one R function for two distinct
constructors. The description's injectivity evidence forces them equal. -/
theorem constructor_eq_of_function_eq {left right : description.Constructor}
    (equal : description.function left = description.function right) :
    left = right :=
  description.function_injective equal

/-- Constructors with distinct names must select distinct R functions. -/
theorem function_ne_of_constructor_ne {left right : description.Constructor}
    (different : (left = right) -> False) :
    (description.function left = description.function right) -> False := by
  intro equal
  exact different (description.constructor_eq_of_function_eq equal)

end DataDescription

namespace Var

variable {S : Type}

/-- Embed every old variable under a fixed prefix of newer declarations. -/
def under (pre : List S) {V : List S} {sort : S} (entry : Var V sort) :
    Var (pre ++ V) sort :=
  match pre with
  | [] => entry
  | newer :: rest => .tail newer (under rest entry)

/-- The variable corresponding to position `i` in a freshly declared prefix.
Old variables of the scope remain after the whole prefix. -/
def inPrefix {V : List S} : (pre : List S) ->
    (i : Fin pre.length) -> Var (pre ++ V) (pre[i])
  | [], i => nomatch i
  | sort :: rest, i =>
      match i with
      | Fin.mk 0 _ => .head sort
      | Fin.mk (index + 1) bound =>
          .tail sort (inPrefix rest
            (Fin.mk index (Nat.lt_of_succ_lt_succ bound)))

end Var

namespace Ren

variable {S : Type} {V W : List S}

/-- Rename the original variables under a fixed prefix, leaving every
prefix variable fixed. -/
def underPrefix : (pre : List S) -> Ren V W -> Ren (pre ++ V) (pre ++ W)
  | [], rho => rho
  | sort :: rest, rho => Ren.lift sort (underPrefix rest rho)

/-- A prefix-preserving renaming acts as the original map after moving
an old variable beneath the whole displayed prefix. -/
theorem underPrefix_under (pre : List S) (rho : Ren V W) :
    forall {sort : S} (entry : Var V sort),
      underPrefix pre rho sort (Var.under pre entry) =
        Var.under pre (rho sort entry) := by
  induction pre with
  | nil =>
      intro sort entry
      rfl
  | cons newer rest ih =>
      intro sort entry
      simp only [Var.under, underPrefix, Ren.lift]
      exact congrArg (Var.tail newer) (ih entry)

/-- A prefix-preserving renaming fixes every displayed field variable. -/
theorem underPrefix_inPrefix (pre : List S) (rho : Ren V W) :
    forall (i : Fin pre.length),
      underPrefix pre rho pre[i] (Var.inPrefix (V := V) pre i) =
        Var.inPrefix (V := W) pre i := by
  induction pre with
  | nil =>
      intro i
      exact Fin.elim0 i
  | cons newer rest ih =>
      intro i
      refine Fin.cases ?zero ?succ i
      case zero => rfl
      case succ =>
        intro j
        exact congrArg (Var.tail newer) (ih j)

end Ren

namespace Sub

variable {S : Type} {signature : Signature S} {V W : List S}

/-- Substitute the original variables under a fixed prefix, leaving every
prefix variable fixed. -/
def underPrefix : (pre : List S) ->
    Sub signature V W -> Sub signature (pre ++ V) (pre ++ W)
  | [], sigma => sigma
  | sort :: rest, sigma => Sub.lift sort (underPrefix rest sigma)

/-- A prefix-preserving substitution weakens each old image beneath the
whole displayed prefix. -/
theorem underPrefix_under (pre : List S) (sigma : Sub signature V W) :
    forall {sort : S} (entry : Var V sort),
      underPrefix pre sigma sort (Var.under pre entry) =
        Term.rename (fun _ item => Var.under pre item)
          (sigma sort entry) := by
  induction pre with
  | nil =>
      intro sort entry
      exact (Term.rename_identity (sigma sort entry)).symm
  | cons newer rest ih =>
      intro sort entry
      simp only [Var.under, underPrefix, Sub.lift]
      rw [ih, Term.rename_comp]
      apply Term.rename_congr
      intro sort' item
      rfl

/-- A prefix-preserving substitution fixes every displayed field variable. -/
theorem underPrefix_inPrefix (pre : List S) (sigma : Sub signature V W) :
    forall (i : Fin pre.length),
      underPrefix pre sigma pre[i] (Var.inPrefix (V := V) pre i) =
        .var (Var.inPrefix (V := W) pre i) := by
  induction pre with
  | nil =>
      intro i
      exact Fin.elim0 i
  | cons newer rest ih =>
      intro i
      refine Fin.cases ?zero ?succ i
      case zero => rfl
      case succ =>
        intro j
        change Term.rename (Ren.weaken newer)
            (underPrefix rest sigma rest[j]
              (Var.inPrefix (V := V) rest j)) =
          Term.var (Var.tail newer (Var.inPrefix (V := W) rest j))
        rw [ih j]
        rfl

end Sub

namespace Form

variable {S : Type} {signature : Signature S}

/-- Substitute a distinguished variable and embed every older variable
under a prefix of newly declared data variables. -/
def instantiateUnder {V : List S} (pre : List S) {sort : S}
    (head : Term signature (pre ++ V) sort)
    (formula : Form signature (sort :: V)) :
    Form signature (pre ++ V) :=
  openBinder head (rename
    (Ren.lift sort (fun _ entry => Var.under pre entry)) formula)

/-- Renaming a formula beneath its displayed field prefix preserves the
prefix and lifts the original renaming through the distinguished binder. -/
theorem instantiateUnder_rename {V W : List S} {sort : S}
    (rho : Ren V W) (pre : List S)
    (head : Term signature (pre ++ V) sort)
    (formula : Form signature (sort :: V)) :
    rename (Ren.underPrefix pre rho)
        (instantiateUnder pre head formula) =
      instantiateUnder pre
        (Term.rename (Ren.underPrefix pre rho) head)
        (rename (Ren.lift sort rho) formula) := by
  unfold instantiateUnder
  rw [Form.openBinder_rename]
  apply congrArg (Form.openBinder
    (Term.rename (Ren.underPrefix pre rho) head))
  rw [Form.rename_comp, Form.rename_comp]
  apply Form.rename_congr
  intro sort' entry
  cases entry with
  | head => rfl
  | tail current old =>
      simp only [Ren.comp, Ren.lift]
      exact congrArg (Var.tail sort)
        (Ren.underPrefix_under pre rho old)

/-- Substitution beneath a displayed field prefix preserves the prefix
and lifts the original substitution through the distinguished binder. -/
theorem instantiateUnder_subst {V W : List S} {sort : S}
    (sigma : Sub signature V W) (pre : List S)
    (head : Term signature (pre ++ V) sort)
    (formula : Form signature (sort :: V)) :
    subst (Sub.underPrefix pre sigma)
        (instantiateUnder pre head formula) =
      instantiateUnder pre
        (Term.subst (Sub.underPrefix pre sigma) head)
        (subst (Sub.lift sort sigma) formula) := by
  unfold instantiateUnder
  rw [Form.subst_open]
  apply congrArg (Form.openBinder
    (Term.subst (Sub.underPrefix pre sigma) head))
  rw [Form.subst_rename, Form.rename_subst]
  apply Form.subst_congr
  intro sort' entry
  cases entry with
  | head => rfl
  | tail current old =>
      simp only [Ren.lift, Sub.lift]
      rw [Sub.underPrefix_under]
      rw [Term.rename_comp, Term.rename_comp]
      apply Term.rename_congr
      intro target item
      simp only [Ren.comp, Ren.weaken, Ren.lift]
      rfl

/-- Universally quantify a displayed prefix of fresh data variables. -/
def quantifyFields : {V : List S} -> (pre : List S) ->
    Form signature (pre ++ V) -> Form signature V
  | _, [], formula => formula
  | _, sort :: rest, formula => quantifyFields rest (.all sort formula)

/-- Renaming commutes with quantifying the displayed field prefix. -/
theorem quantifyFields_rename {V W : List S} (rho : Ren V W) :
    forall (pre : List S) (formula : Form signature (pre ++ V)),
      rename rho (quantifyFields pre formula) =
        quantifyFields pre
          (rename (Ren.underPrefix pre rho) formula) := by
  intro pre
  induction pre with
  | nil =>
      intro formula
      rfl
  | cons sort rest ih =>
      intro formula
      simp only [quantifyFields]
      rw [ih (.all sort formula)]
      rfl

/-- Substitution commutes with quantifying the displayed field prefix. -/
theorem quantifyFields_subst {V W : List S} (sigma : Sub signature V W) :
    forall (pre : List S) (formula : Form signature (pre ++ V)),
      subst sigma (quantifyFields pre formula) =
        quantifyFields pre
          (subst (Sub.underPrefix pre sigma) formula) := by
  intro pre
  induction pre with
  | nil =>
      intro formula
      rfl
  | cons sort rest ih =>
      intro formula
      simp only [quantifyFields]
      rw [ih (.all sort formula)]
      rfl

/-- Renaming distributes over a right-associated implication chain. -/
theorem foldr_imp_rename {V W : List S} (rho : Ren V W) :
    forall (hypotheses : List (Form signature V))
      (target : Form signature V),
      rename rho (hypotheses.foldr Form.imp target) =
        (hypotheses.map (rename rho)).foldr Form.imp (rename rho target) := by
  intro hypotheses
  induction hypotheses with
  | nil =>
      intro target
      rfl
  | cons head rest ih =>
      intro target
      simp only [List.foldr, List.map, Form.rename, ih]

/-- Substitution distributes over a right-associated implication chain. -/
theorem foldr_imp_subst {V W : List S} (sigma : Sub signature V W) :
    forall (hypotheses : List (Form signature V))
      (target : Form signature V),
      subst sigma (hypotheses.foldr Form.imp target) =
        (hypotheses.map (subst sigma)).foldr Form.imp (subst sigma target) := by
  intro hypotheses
  induction hypotheses with
  | nil =>
      intro target
      rfl
  | cons head rest ih =>
      intro target
      simp only [List.foldr, List.map, Form.subst, ih]

/-- The R term for a constructor applied to the freshly declared fields. -/
def constructorTerm (description : DataDescription S signature)
    {V : List S} (constructor : description.Constructor) :
    Term signature (signature.functionArguments
      (description.function constructor) ++ V)
      (signature.functionResult (description.function constructor)) := by
  let entry := constructor
  let fields := signature.functionArguments (description.function entry)
  let arguments :
      (i : Fin fields.length) ->
        Term signature (fields ++ V) (fields[i]) :=
    fun i => .var (Var.inPrefix (V := V)
      (signature.functionArguments (description.function entry)) i)
  let applied : Term signature (fields ++ V)
      (signature.functionResult (description.function entry)) :=
    Term.apply (description.function entry) arguments
  exact applied

/-- Renaming changes only the parameters of a constructor term. Its
displayed fields remain bound to the same positions. -/
theorem constructorTerm_rename (description : DataDescription S signature)
    {V W : List S} (rho : Ren V W)
    (constructor : description.Constructor) :
    Term.rename
        (Ren.underPrefix
          (signature.functionArguments (description.function constructor)) rho)
        (constructorTerm (V := V) description constructor) =
      constructorTerm (V := W) description constructor := by
  unfold constructorTerm
  simp only [Term.rename]
  congr 1
  funext i
  simp only [Ren.underPrefix_inPrefix]

/-- Substitution changes only the parameters of a constructor term. Its
displayed fields remain variables at the same positions. -/
theorem constructorTerm_subst (description : DataDescription S signature)
    {V W : List S} (sigma : Sub signature V W)
    (constructor : description.Constructor) :
    Term.subst
        (Sub.underPrefix
          (signature.functionArguments (description.function constructor)) sigma)
        (constructorTerm (V := V) description constructor) =
      constructorTerm (V := W) description constructor := by
  unfold constructorTerm
  simp only [Term.subst]
  congr 1
  funext i
  simp only [Sub.underPrefix_inPrefix]

/-- One recursive-child induction hypothesis for a constructor. -/
def constructorHypothesis (description : DataDescription S signature)
    {V : List S}
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor)
    (i : Fin (signature.functionArguments
      (description.function constructor)).length) :
    Form signature (signature.functionArguments
      (description.function constructor) ++ V) := by
  let fields := signature.functionArguments (description.function constructor)
  exact instantiateUnder fields
    (.var (Var.inPrefix (V := V) fields i)) (motive (fields[i]))

/-- Renaming a child induction hypothesis preserves its field prefix. -/
theorem constructorHypothesis_rename
    (description : DataDescription S signature)
    {V W : List S} (rho : Ren V W)
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor)
    (i : Fin (signature.functionArguments
      (description.function constructor)).length) :
    rename
        (Ren.underPrefix
          (signature.functionArguments (description.function constructor)) rho)
        (constructorHypothesis description motive constructor i) =
      constructorHypothesis description
        (fun sort => rename (Ren.lift sort rho) (motive sort))
        constructor i := by
  unfold constructorHypothesis
  rw [instantiateUnder_rename]
  simp only [Term.rename, Ren.underPrefix_inPrefix]

/-- Substitution in a child induction hypothesis preserves its field prefix. -/
theorem constructorHypothesis_subst
    (description : DataDescription S signature)
    {V W : List S} (sigma : Sub signature V W)
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor)
    (i : Fin (signature.functionArguments
      (description.function constructor)).length) :
    subst
        (Sub.underPrefix
          (signature.functionArguments (description.function constructor)) sigma)
        (constructorHypothesis description motive constructor i) =
      constructorHypothesis description
        (fun sort => subst (Sub.lift sort sigma) (motive sort))
        constructor i := by
  unfold constructorHypothesis
  rw [instantiateUnder_subst]
  simp only [Term.subst, Sub.underPrefix_inPrefix]

/-- Build the standard constructor case for structural induction. The
field variables are universally quantified and each recursive child gets an
induction hypothesis. -/
def inductionCase (description : DataDescription S signature)
    {V : List S}
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor) : Form signature V :=
  let function := description.function constructor
  let fields := signature.functionArguments function
  let constructed := constructorTerm description constructor
  let target := instantiateUnder fields constructed
    (motive (description.resultSort constructor))
  let hypotheses := (List.finRange fields.length).map
    (fun i => constructorHypothesis description motive constructor i)
  let body := hypotheses.foldr Form.imp target
  quantifyFields fields body

theorem inductionCase_eq (description : DataDescription S signature)
    {V : List S}
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor) :
    inductionCase description motive constructor =
      quantifyFields
        (signature.functionArguments (description.function constructor))
        (((List.finRange
          (signature.functionArguments
            (description.function constructor)).length).map
          (fun i => constructorHypothesis description motive constructor i)).foldr
          Form.imp
          (instantiateUnder
            (signature.functionArguments (description.function constructor))
            (constructorTerm description constructor)
            (motive (description.resultSort constructor)))) := rfl

/-- Renaming a complete constructor case renames its motive uniformly
and leaves every displayed field quantified at the same position. -/
theorem inductionCase_rename (description : DataDescription S signature)
    {V W : List S} (rho : Ren V W)
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor) :
    rename rho (inductionCase description motive constructor) =
      inductionCase description
        (fun sort => rename (Ren.lift sort rho) (motive sort))
        constructor := by
  let fields := signature.functionArguments
    (description.function constructor)
  let oldHypotheses := (List.finRange fields.length).map
    (fun i => constructorHypothesis description motive constructor i)
  let newHypotheses := (List.finRange fields.length).map
    (fun i => constructorHypothesis description
      (fun sort => rename (Ren.lift sort rho) (motive sort)) constructor i)
  have body :
      rename (Ren.underPrefix fields rho)
          (oldHypotheses.foldr Form.imp
            (instantiateUnder fields
              (constructorTerm description constructor)
              (motive (description.resultSort constructor)))) =
        newHypotheses.foldr Form.imp
          (instantiateUnder fields
            (constructorTerm description constructor)
            (rename
              (Ren.lift (description.resultSort constructor) rho)
              (motive (description.resultSort constructor)))) := by
    rw [foldr_imp_rename]
    congr 1
    case e_init =>
      rw [instantiateUnder_rename]
      rw [constructorTerm_rename]
    case e_l =>
      simp only [oldHypotheses, newHypotheses, List.map_map]
      apply List.map_congr_left
      intro i _
      exact constructorHypothesis_rename description rho motive
        constructor i
  rw [inductionCase_eq, inductionCase_eq]
  rw [quantifyFields_rename]
  exact congrArg (quantifyFields fields) body

/-- Substitution in a complete constructor case substitutes its motive
uniformly and leaves every displayed field quantified at the same position. -/
theorem inductionCase_subst (description : DataDescription S signature)
    {V W : List S} (sigma : Sub signature V W)
    (motive : forall sort : S, Form signature (sort :: V))
    (constructor : description.Constructor) :
    subst sigma (inductionCase description motive constructor) =
      inductionCase description
        (fun sort => subst (Sub.lift sort sigma) (motive sort))
        constructor := by
  let fields := signature.functionArguments
    (description.function constructor)
  let oldHypotheses := (List.finRange fields.length).map
    (fun i => constructorHypothesis description motive constructor i)
  let newHypotheses := (List.finRange fields.length).map
    (fun i => constructorHypothesis description
      (fun sort => subst (Sub.lift sort sigma) (motive sort)) constructor i)
  have body :
      subst (Sub.underPrefix fields sigma)
          (oldHypotheses.foldr Form.imp
            (instantiateUnder fields
              (constructorTerm description constructor)
              (motive (description.resultSort constructor)))) =
        newHypotheses.foldr Form.imp
          (instantiateUnder fields
            (constructorTerm description constructor)
            (subst
              (Sub.lift (description.resultSort constructor) sigma)
              (motive (description.resultSort constructor)))) := by
    rw [foldr_imp_subst]
    congr 1
    case e_init =>
      rw [instantiateUnder_subst]
      rw [constructorTerm_subst]
    case e_l =>
      simp only [oldHypotheses, newHypotheses, List.map_map]
      apply List.map_congr_left
      intro i _
      exact constructorHypothesis_subst description sigma motive
        constructor i
  rw [inductionCase_eq, inductionCase_eq]
  rw [quantifyFields_subst]
  exact congrArg (quantifyFields fields) body

end Form

end Logic.Reasoning
