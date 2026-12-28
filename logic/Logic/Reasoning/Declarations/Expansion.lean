import Logic.Reasoning.Declarations.Syntax

/-! Dependency-directed expansion of nonrecursive R declarations.

Tables contain only definitions already checked.  Expansion of a call either
finds an earlier expanded body or reports that exact name.  Data and binder
arguments are substituted simultaneously, so no parameter can capture a
variable in its argument. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}
variable {definitions : DefinitionSignature S signature}

/-- Run every branch of a finite typed family and collect either the first
failure or all results.  This is the executable substitution used at every
declared argument list. -/
def sequenceFin {E : Type} {n : Nat} {Result : Fin n -> Type}
    (run : (i : Fin n) -> Except E (Result i)) :
    Except E ((i : Fin n) -> Result i) :=
  match n with
  | 0 => .ok (fun i => nomatch i)
  | n + 1 =>
      match run 0 with
      | .error error => .error error
      | .ok first =>
          match sequenceFin (n := n) (fun i => run i.succ) with
          | .error error => .error error
          | .ok rest => .ok (fun i => Fin.cases first rest i)

theorem sequenceFin_congr {E : Type} {n : Nat}
    {Result : Fin n -> Type}
    (left right : (i : Fin n) -> Except E (Result i))
    (same : forall i, left i = right i) :
    sequenceFin left = sequenceFin right := by
  rw [funext same]

theorem sequenceFin_extract {E : Type} {n : Nat}
    {Result : Fin n -> Type}
    (run : (i : Fin n) -> Except E (Result i))
    (results : (i : Fin n) -> Result i)
    (success : sequenceFin run = .ok results) :
    forall i, run i = .ok (results i) := by
  induction n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ n induction =>
      simp only [sequenceFin] at success
      cases firstResult : run 0 with
      | error =>
          rw [firstResult] at success
          cases success
      | ok first =>
          rw [firstResult] at success
          cases restResult : sequenceFin (fun i => run i.succ) with
          | error =>
              rw [restResult] at success
              cases success
          | ok rest =>
              rw [restResult] at success
              injection success with resultsEq
              intro i
              cases i with
              | mk value isLt =>
                  cases value with
                  | zero =>
                      rw [resultsEq.symm]
                      exact firstResult
                  | succ value =>
                      let older : Fin n :=
                        Fin.mk value (Nat.lt_of_succ_lt_succ isLt)
                      have tailResult :=
                        induction (fun i => run i.succ) rest restResult older
                      have selected := congrFun resultsEq (Fin.succ older)
                      simp only [Fin.cases_succ] at selected
                      change run older.succ = Except.ok (results older.succ)
                      rw [selected.symm]
                      exact tailResult

theorem sequenceFin_ok {E : Type} {n : Nat}
    {Result : Fin n -> Type}
    (values : (i : Fin n) -> Result i) :
    sequenceFin (E := E) (fun i => Except.ok (values i)) = .ok values := by
  induction n with
  | zero =>
      simp only [sequenceFin]
      apply congrArg Except.ok
      funext i
      exact Fin.elim0 i
  | succ n induction =>
      simp only [sequenceFin]
      rw [induction (fun i => values i.succ)]
      simp only
      apply congrArg Except.ok
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ k => rfl

theorem sequenceFin_map_ok {E : Type} {n : Nat}
    {Source Target : Fin n -> Type}
    (run : (i : Fin n) -> Except E (Source i))
    (transform : (i : Fin n) -> Source i -> Target i)
    (results : (i : Fin n) -> Source i)
    (success : sequenceFin run = .ok results) :
    sequenceFin (fun i => (run i).map (transform i)) =
      .ok (fun i => transform i (results i)) := by
  have pointwise := sequenceFin_extract run results success
  have same : sequenceFin (fun i => (run i).map (transform i)) =
      sequenceFin (fun i => Except.ok (transform i (results i))) := by
    apply sequenceFin_congr
    intro i
    rw [pointwise i]
    rfl
  rw [same]
  exact sequenceFin_ok (fun i => transform i (results i))

/-- The simultaneous substitution replacing the variables of a parameter
scope by a typed family of argument terms. -/
def argumentSub (sorts : List S) {V : List S}
    (arguments : (i : Fin sorts.length) -> Term signature V sorts[i]) :
    Sub signature sorts V :=
  match sorts with
  | [] => fun _ entry => nomatch entry
  | _ :: older =>
      fun current entry =>
        match entry with
        | .head _ => arguments 0
        | .tail _ tailEntry =>
            argumentSub older (fun i => arguments i.succ) current tailEntry

theorem argumentSub_rename {V W : List S} (rho : Ren V W) :
    forall (sorts : List S)
      (arguments : (i : Fin sorts.length) -> Term signature V sorts[i])
      (sort : S) (entry : Var sorts sort),
      Term.rename rho (argumentSub sorts arguments sort entry) =
        argumentSub sorts (fun i => Term.rename rho (arguments i)) sort entry := by
  intro sorts
  induction sorts with
  | nil =>
      intro arguments sort entry
      cases entry
  | cons head tail induction =>
      intro arguments sort entry
      cases entry with
      | head => rfl
      | tail _ older =>
          exact induction (fun i => arguments i.succ) sort older

theorem argumentSub_subst {W U : List S} (tau : Sub signature W U) :
    forall (sorts : List S)
      (arguments : (i : Fin sorts.length) -> Term signature W sorts[i])
      (sort : S) (entry : Var sorts sort),
      Term.subst tau (argumentSub sorts arguments sort entry) =
        argumentSub sorts (fun i => Term.subst tau (arguments i)) sort entry := by
  intro sorts
  induction sorts with
  | nil =>
      intro arguments sort entry
      cases entry
  | cons head tail induction =>
      intro arguments sort entry
      cases entry with
      | head => rfl
      | tail _ older =>
          exact induction (fun i => arguments i.succ) sort older

theorem substituteBody_rename {W U : List S} (rho : Ren W U)
    (sorts : List S)
    (arguments : (i : Fin sorts.length) -> Term signature W sorts[i])
    {result : S} (body : Term signature sorts result) :
    Term.rename rho (Term.subst (argumentSub sorts arguments) body) =
      Term.subst (argumentSub sorts
        (fun i => Term.rename rho (arguments i))) body := by
  rw [Term.rename_subst]
  apply Term.subst_congr
  exact argumentSub_rename rho sorts arguments

theorem substituteBody_subst {W U : List S} (tau : Sub signature W U)
    (sorts : List S)
    (arguments : (i : Fin sorts.length) -> Term signature W sorts[i])
    {result : S} (body : Term signature sorts result) :
    Term.subst tau (Term.subst (argumentSub sorts arguments) body) =
      Term.subst (argumentSub sorts
        (fun i => Term.subst tau (arguments i))) body := by
  rw [Term.subst_comp]
  apply Term.subst_congr
  exact argumentSub_subst tau sorts arguments

/-- The name which prevented an expansion. -/
inductive ReferenceError (definitions : DefinitionSignature S signature) where
  | data (name : Fin definitions.dataCount)
  | proposition (name : Fin definitions.propositionCount)
  | resource (name : Fin definitions.resourceCount)

/-- Expanded bodies at each level.  Every body is open only over its declared
parameter scope. -/
abbrev DataTable (definitions : DefinitionSignature S signature) : Type :=
  (name : Fin definitions.dataCount) ->
    Option (Term signature (definitions.dataArguments name)
      (definitions.dataResult name))

abbrev PropositionTable (definitions : DefinitionSignature S signature) : Type :=
  (name : Fin definitions.propositionCount) ->
    Option (Form signature (definitions.propositionArguments name))

abbrev ResourceTable (definitions : DefinitionSignature S signature) : Type :=
  (name : Fin definitions.resourceCount) ->
    Option (ResourceForm definitions (definitions.resourceArguments name))

namespace DataExpr

variable {V : List S}

/-- Expand a data expression to primitive R term syntax. -/
def expand (table : DataTable (signature := signature) definitions) :
    {sort : S} -> DataExpr definitions V sort ->
      Except (ReferenceError definitions) (Term signature V sort)
  | _, .term value => .ok value
  | _, .call name arguments =>
      match sequenceFin (fun i => expand table (arguments i)) with
      | .error error => .error error
      | .ok expandedArguments =>
          match table name with
          | none => .error (.data name)
          | some body =>
              .ok (Term.subst (argumentSub _ expandedArguments) body)

theorem expand_rename {W : List S} (rho : Ren V W)
    (table : DataTable (signature := signature) definitions)
    {sort : S} (expression : DataExpr definitions V sort)
    {term : Term signature V sort}
    (success : expression.expand table = .ok term) :
    (expression.rename rho).expand table = .ok (Term.rename rho term) := by
  induction expression with
  | term value =>
      simp only [expand] at success
      simp only [expand, rename]
      simp only [Except.ok.injEq] at success
      subst term
      rfl
  | call name arguments induction =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand table) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases tableResult : table name with
          | none =>
              rw [tableResult] at success
              cases success
          | some body =>
              rw [tableResult] at success
              simp only [Except.ok.injEq] at success
              subst term
              simp only [rename, expand]
              rw [tableResult]
              have renamedRun : sequenceFin
                  (fun i => (DataExpr.rename rho (arguments i)).expand table) =
                  sequenceFin (fun i => ((arguments i).expand table).map
                    (Term.rename rho)) := by
                apply sequenceFin_congr
                intro i
                rw [sequenceFin_extract _ results argumentsResult i]
                exact induction i
                  (sequenceFin_extract _ results argumentsResult i)
              rw [renamedRun]
              rw [sequenceFin_map_ok
                (fun i => (arguments i).expand table)
                (fun _ => Term.rename rho) results argumentsResult]
              simp only [Except.ok.injEq]
              exact (substituteBody_rename rho _ results body).symm

theorem expand_subst {W : List S} (sigma : Sub signature V W)
    (table : DataTable (signature := signature) definitions)
    {sort : S} (expression : DataExpr definitions V sort)
    {term : Term signature V sort}
    (success : expression.expand table = .ok term) :
    (expression.subst sigma).expand table = .ok (Term.subst sigma term) := by
  induction expression with
  | term value =>
      simp only [expand] at success
      simp only [expand, subst]
      simp only [Except.ok.injEq] at success
      subst term
      rfl
  | call name arguments induction =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand table) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases tableResult : table name with
          | none =>
              rw [tableResult] at success
              cases success
          | some body =>
              rw [tableResult] at success
              simp only [Except.ok.injEq] at success
              subst term
              simp only [subst, expand]
              rw [tableResult]
              have substitutedRun : sequenceFin
                  (fun i => (DataExpr.subst sigma (arguments i)).expand table) =
                  sequenceFin (fun i => ((arguments i).expand table).map
                    (Term.subst sigma)) := by
                apply sequenceFin_congr
                intro i
                rw [sequenceFin_extract _ results argumentsResult i]
                exact induction i
                  (sequenceFin_extract _ results argumentsResult i)
              rw [substitutedRun]
              rw [sequenceFin_map_ok
                (fun i => (arguments i).expand table)
                (fun _ => Term.subst sigma) results argumentsResult]
              simp only [Except.ok.injEq]
              exact (substituteBody_subst sigma _ results body).symm

end DataExpr

namespace PropositionExpr

/-- Expand proposition calls and every embedded data call. -/
def expand (dataTable : DataTable (signature := signature) definitions)
    (propositionTable : PropositionTable definitions) {V : List S} :
    PropositionExpr definitions V ->
      Except (ReferenceError definitions) (Form signature V)
  | .relation symbol arguments =>
      match sequenceFin (fun i => (arguments i).expand dataTable) with
      | .error error => .error error
      | .ok expandedArguments => .ok (.atom symbol expandedArguments)
  | .eq left right =>
      match left.expand dataTable with
      | .error error => .error error
      | .ok expandedLeft =>
          match right.expand dataTable with
          | .error error => .error error
          | .ok expandedRight => .ok (.eq expandedLeft expandedRight)
  | .false => .ok .false
  | .conj left right =>
      match expand dataTable propositionTable left with
      | .error error => .error error
      | .ok expandedLeft =>
          match expand dataTable propositionTable right with
          | .error error => .error error
          | .ok expandedRight => .ok (.conj expandedLeft expandedRight)
  | .disj left right =>
      match expand dataTable propositionTable left with
      | .error error => .error error
      | .ok expandedLeft =>
          match expand dataTable propositionTable right with
          | .error error => .error error
          | .ok expandedRight => .ok (.disj expandedLeft expandedRight)
  | .imp antecedent consequent =>
      match expand dataTable propositionTable antecedent with
      | .error error => .error error
      | .ok expandedAntecedent =>
          match expand dataTable propositionTable consequent with
          | .error error => .error error
          | .ok expandedConsequent =>
              .ok (.imp expandedAntecedent expandedConsequent)
  | .all sort body =>
      match expand dataTable propositionTable body with
      | .error error => .error error
      | .ok expandedBody => .ok (.all sort expandedBody)
  | .ex sort body =>
      match expand dataTable propositionTable body with
      | .error error => .error error
      | .ok expandedBody => .ok (.ex sort expandedBody)
  | .call name arguments =>
      match sequenceFin (fun i => (arguments i).expand dataTable) with
      | .error error => .error error
      | .ok expandedArguments =>
          match propositionTable name with
          | none => .error (.proposition name)
          | some body =>
              .ok (Form.subst (argumentSub _ expandedArguments) body)

theorem expand_rename {V W : List S} (rho : Ren V W)
    (dataTable : DataTable (signature := signature) definitions)
    (propositionTable : PropositionTable definitions)
    (expression : PropositionExpr definitions V)
    {formula : Form signature V}
    (success : expression.expand dataTable propositionTable = .ok formula) :
    (expression.rename rho).expand dataTable propositionTable =
      .ok (Form.rename rho formula) := by
  induction expression generalizing W with
  | relation symbol arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [rename, expand, Form.rename]
          have renamedRun : sequenceFin
              (fun i => (DataExpr.rename rho (arguments i)).expand dataTable) =
              sequenceFin (fun i => ((arguments i).expand dataTable).map
                (Term.rename rho)) := by
            apply sequenceFin_congr
            intro i
            rw [sequenceFin_extract _ results argumentsResult i]
            exact DataExpr.expand_rename rho dataTable (arguments i)
              (sequenceFin_extract _ results argumentsResult i)
          rw [renamedRun]
          rw [sequenceFin_map_ok
            (fun i => (arguments i).expand dataTable)
            (fun _ => Term.rename rho) results argumentsResult]
          rfl
  | eq left right =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftTerm =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightTerm =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand, Form.rename]
              rw [DataExpr.expand_rename rho dataTable left leftResult]
              rw [DataExpr.expand_rename rho dataTable right rightResult]
  | false =>
      simp only [expand] at success
      simp only [expand, rename]
      simp only [Except.ok.injEq] at success
      subst formula
      rfl
  | conj left right leftIH rightIH =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable propositionTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftFormula =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable propositionTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightFormula =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand, Form.rename]
              rw [leftIH rho leftResult, rightIH rho rightResult]
  | disj left right leftIH rightIH =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable propositionTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftFormula =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable propositionTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightFormula =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand, Form.rename]
              rw [leftIH rho leftResult, rightIH rho rightResult]
  | imp antecedent consequent antecedentIH consequentIH =>
      simp only [expand] at success
      cases antecedentResult : antecedent.expand dataTable propositionTable with
      | error =>
          rw [antecedentResult] at success
          cases success
      | ok antecedentFormula =>
          rw [antecedentResult] at success
          cases consequentResult : consequent.expand dataTable propositionTable with
          | error =>
              rw [consequentResult] at success
              cases success
          | ok consequentFormula =>
              rw [consequentResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand, Form.rename]
              rw [antecedentIH rho antecedentResult,
                consequentIH rho consequentResult]
  | all sort body bodyIH =>
      simp only [expand] at success
      cases bodyResult : body.expand dataTable propositionTable with
      | error =>
          rw [bodyResult] at success
          cases success
      | ok bodyFormula =>
          rw [bodyResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [rename, expand, Form.rename]
          rw [bodyIH (Ren.lift sort rho) bodyResult]
  | ex sort body bodyIH =>
      simp only [expand] at success
      cases bodyResult : body.expand dataTable propositionTable with
      | error =>
          rw [bodyResult] at success
          cases success
      | ok bodyFormula =>
          rw [bodyResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [rename, expand, Form.rename]
          rw [bodyIH (Ren.lift sort rho) bodyResult]
  | call name arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases propositionResult : propositionTable name with
          | none =>
              rw [propositionResult] at success
              cases success
          | some body =>
              rw [propositionResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand]
              rw [propositionResult]
              have renamedRun : sequenceFin
                  (fun i => (DataExpr.rename rho (arguments i)).expand dataTable) =
                  sequenceFin (fun i => ((arguments i).expand dataTable).map
                    (Term.rename rho)) := by
                apply sequenceFin_congr
                intro i
                rw [sequenceFin_extract _ results argumentsResult i]
                exact DataExpr.expand_rename rho dataTable (arguments i)
                  (sequenceFin_extract _ results argumentsResult i)
              rw [renamedRun]
              rw [sequenceFin_map_ok
                (fun i => (arguments i).expand dataTable)
                (fun _ => Term.rename rho) results argumentsResult]
              simp only [Except.ok.injEq]
              have mapsEqual : argumentSub _
                    (fun i => Term.rename rho (results i)) =
                  fun current entry => Term.rename rho
                    (argumentSub _ results current entry) := by
                funext sort entry
                exact (argumentSub_rename rho _ results sort entry).symm
              rw [mapsEqual]
              exact (Form.rename_subst (rho := rho)
                (sigma := argumentSub _ results) body).symm

theorem expand_subst {V W : List S} (sigma : Sub signature V W)
    (dataTable : DataTable (signature := signature) definitions)
    (propositionTable : PropositionTable definitions)
    (expression : PropositionExpr definitions V)
    {formula : Form signature V}
    (success : expression.expand dataTable propositionTable = .ok formula) :
    (expression.subst sigma).expand dataTable propositionTable =
      .ok (Form.subst sigma formula) := by
  induction expression generalizing W with
  | relation symbol arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [subst, expand, Form.subst]
          have substitutedRun : sequenceFin
              (fun i => (DataExpr.subst sigma (arguments i)).expand dataTable) =
              sequenceFin (fun i => ((arguments i).expand dataTable).map
                (Term.subst sigma)) := by
            apply sequenceFin_congr
            intro i
            rw [sequenceFin_extract _ results argumentsResult i]
            exact DataExpr.expand_subst sigma dataTable (arguments i)
              (sequenceFin_extract _ results argumentsResult i)
          rw [substitutedRun]
          rw [sequenceFin_map_ok
            (fun i => (arguments i).expand dataTable)
            (fun _ => Term.subst sigma) results argumentsResult]
          simp only [Except.ok.injEq]
          rfl
  | eq left right =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftTerm =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightTerm =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand, Form.subst]
              rw [DataExpr.expand_subst sigma dataTable left leftResult]
              rw [DataExpr.expand_subst sigma dataTable right rightResult]
  | false =>
      simp only [expand] at success
      simp only [expand, subst]
      simp only [Except.ok.injEq] at success
      subst formula
      rfl
  | conj left right leftIH rightIH =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable propositionTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftFormula =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable propositionTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightFormula =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand, Form.subst]
              rw [leftIH sigma leftResult, rightIH sigma rightResult]
  | disj left right leftIH rightIH =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable propositionTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftFormula =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable propositionTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightFormula =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand, Form.subst]
              rw [leftIH sigma leftResult, rightIH sigma rightResult]
  | imp antecedent consequent antecedentIH consequentIH =>
      simp only [expand] at success
      cases antecedentResult : antecedent.expand dataTable propositionTable with
      | error =>
          rw [antecedentResult] at success
          cases success
      | ok antecedentFormula =>
          rw [antecedentResult] at success
          cases consequentResult : consequent.expand dataTable propositionTable with
          | error =>
              rw [consequentResult] at success
              cases success
          | ok consequentFormula =>
              rw [consequentResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand, Form.subst]
              rw [antecedentIH sigma antecedentResult,
                consequentIH sigma consequentResult]
  | all sort body bodyIH =>
      simp only [expand] at success
      cases bodyResult : body.expand dataTable propositionTable with
      | error =>
          rw [bodyResult] at success
          cases success
      | ok bodyFormula =>
          rw [bodyResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [subst, expand, Form.subst]
          rw [bodyIH (Sub.lift sort sigma) bodyResult]
  | ex sort body bodyIH =>
      simp only [expand] at success
      cases bodyResult : body.expand dataTable propositionTable with
      | error =>
          rw [bodyResult] at success
          cases success
      | ok bodyFormula =>
          rw [bodyResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [subst, expand, Form.subst]
          rw [bodyIH (Sub.lift sort sigma) bodyResult]
  | call name arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases propositionResult : propositionTable name with
          | none =>
              rw [propositionResult] at success
              cases success
          | some body =>
              rw [propositionResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand]
              rw [propositionResult]
              have substitutedRun : sequenceFin
                  (fun i => (DataExpr.subst sigma (arguments i)).expand dataTable) =
                  sequenceFin (fun i => ((arguments i).expand dataTable).map
                    (Term.subst sigma)) := by
                apply sequenceFin_congr
                intro i
                rw [sequenceFin_extract _ results argumentsResult i]
                exact DataExpr.expand_subst sigma dataTable (arguments i)
                  (sequenceFin_extract _ results argumentsResult i)
              rw [substitutedRun]
              rw [sequenceFin_map_ok
                (fun i => (arguments i).expand dataTable)
                (fun _ => Term.subst sigma) results argumentsResult]
              simp only [Except.ok.injEq]
              have mapsEqual : argumentSub _
                    (fun i => Term.subst sigma (results i)) =
                  Sub.comp sigma (argumentSub _ results) := by
                funext sort entry
                exact (argumentSub_subst sigma _ results sort entry).symm
              rw [mapsEqual]
              exact (Form.subst_comp (tau := sigma)
                (sigma := argumentSub _ results) body).symm

end PropositionExpr

namespace ResourceForm

def rename {V W : List S} (rho : Ren V W) (formula : ResourceForm definitions V) :
    ResourceForm definitions W :=
  match formula with
  | .atom symbol arguments =>
      .atom symbol (fun i => Term.rename rho (arguments i))
  | .one => .one
  | .tensor left right => .tensor (rename rho left) (rename rho right)
  | .lolli antecedent consequent =>
      .lolli (rename rho antecedent) (rename rho consequent)

def subst {V W : List S} (sigma : Sub signature V W)
    (formula : ResourceForm definitions V) : ResourceForm definitions W :=
  match formula with
  | .atom symbol arguments =>
      .atom symbol (fun i => Term.subst sigma (arguments i))
  | .one => .one
  | .tensor left right => .tensor (subst sigma left) (subst sigma right)
  | .lolli antecedent consequent =>
      .lolli (subst sigma antecedent) (subst sigma consequent)

theorem rename_subst {V W U : List S} (rho : Ren W U)
    (sigma : Sub signature V W) (formula : ResourceForm definitions V) :
    rename rho (subst sigma formula) =
      subst (fun sort entry => Term.rename rho (sigma sort entry))
        formula := by
  induction formula with
  | atom symbol arguments =>
      simp only [rename, subst]
      congr 1
      funext i
      exact Term.rename_subst rho sigma (arguments i)
  | one => rfl
  | tensor left right leftIH rightIH =>
      simp only [rename, subst, leftIH, rightIH]
  | lolli antecedent consequent antecedentIH consequentIH =>
      simp only [rename, subst, antecedentIH, consequentIH]

theorem subst_comp {V W U : List S} (tau : Sub signature W U)
    (sigma : Sub signature V W) (formula : ResourceForm definitions V) :
    subst tau (subst sigma formula) =
      subst (Sub.comp tau sigma) formula := by
  induction formula with
  | atom symbol arguments =>
      simp only [subst]
      congr 1
      funext i
      exact Term.subst_comp tau sigma (arguments i)
  | one => rfl
  | tensor left right leftIH rightIH =>
      simp only [subst, leftIH, rightIH]
  | lolli antecedent consequent antecedentIH consequentIH =>
      simp only [subst, antecedentIH, consequentIH]

end ResourceForm

namespace ResourceExpr

variable {V : List S}

/-- Expand resource calls to the call-free resource syntax. -/
def expand (dataTable : DataTable (signature := signature) definitions)
    (resourceTable : ResourceTable definitions) :
    ResourceExpr definitions V ->
      Except (ReferenceError definitions) (ResourceForm definitions V)
  | .atom symbol arguments =>
      match sequenceFin (fun i => (arguments i).expand dataTable) with
      | .error error => .error error
      | .ok expandedArguments => .ok (.atom symbol expandedArguments)
  | .one => .ok .one
  | .tensor left right =>
      match expand dataTable resourceTable left with
      | .error error => .error error
      | .ok expandedLeft =>
          match expand dataTable resourceTable right with
          | .error error => .error error
          | .ok expandedRight => .ok (.tensor expandedLeft expandedRight)
  | .lolli antecedent consequent =>
      match expand dataTable resourceTable antecedent with
      | .error error => .error error
      | .ok expandedAntecedent =>
          match expand dataTable resourceTable consequent with
          | .error error => .error error
          | .ok expandedConsequent =>
              .ok (.lolli expandedAntecedent expandedConsequent)
  | .call name arguments =>
      match sequenceFin (fun i => (arguments i).expand dataTable) with
      | .error error => .error error
      | .ok expandedArguments =>
          match resourceTable name with
          | none => .error (.resource name)
          | some body =>
              .ok (ResourceForm.subst (argumentSub _ expandedArguments) body)

theorem expand_rename {V W : List S} (rho : Ren V W)
    (dataTable : DataTable (signature := signature) definitions)
    (resourceTable : ResourceTable definitions)
    (expression : ResourceExpr definitions V)
    {formula : ResourceForm definitions V}
    (success : expression.expand dataTable resourceTable = .ok formula) :
    (expression.rename rho).expand dataTable resourceTable =
      .ok (ResourceForm.rename rho formula) := by
  induction expression generalizing formula with
  | atom symbol arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [rename, expand, ResourceForm.rename]
          have renamedRun : sequenceFin
              (fun i => (DataExpr.rename rho (arguments i)).expand dataTable) =
              sequenceFin (fun i => ((arguments i).expand dataTable).map
                (Term.rename rho)) := by
            apply sequenceFin_congr
            intro i
            rw [sequenceFin_extract _ results argumentsResult i]
            exact DataExpr.expand_rename rho dataTable (arguments i)
              (sequenceFin_extract _ results argumentsResult i)
          rw [renamedRun]
          rw [sequenceFin_map_ok
            (fun i => (arguments i).expand dataTable)
            (fun _ => Term.rename rho) results argumentsResult]
  | one =>
      simp only [expand] at success
      simp only [Except.ok.injEq] at success
      subst formula
      rfl
  | tensor left right leftIH rightIH =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable resourceTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftFormula =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable resourceTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightFormula =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand, ResourceForm.rename]
              rw [leftIH leftResult, rightIH rightResult]
  | lolli antecedent consequent antecedentIH consequentIH =>
      simp only [expand] at success
      cases antecedentResult : antecedent.expand dataTable resourceTable with
      | error =>
          rw [antecedentResult] at success
          cases success
      | ok antecedentFormula =>
          rw [antecedentResult] at success
          cases consequentResult : consequent.expand dataTable resourceTable with
          | error =>
              rw [consequentResult] at success
              cases success
          | ok consequentFormula =>
              rw [consequentResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand, ResourceForm.rename]
              rw [antecedentIH antecedentResult,
                consequentIH consequentResult]
  | call name arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases resourceResult : resourceTable name with
          | none =>
              rw [resourceResult] at success
              cases success
          | some body =>
              rw [resourceResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [rename, expand]
              rw [resourceResult]
              have renamedRun : sequenceFin
                  (fun i => (DataExpr.rename rho (arguments i)).expand dataTable) =
                  sequenceFin (fun i => ((arguments i).expand dataTable).map
                    (Term.rename rho)) := by
                apply sequenceFin_congr
                intro i
                rw [sequenceFin_extract _ results argumentsResult i]
                exact DataExpr.expand_rename rho dataTable (arguments i)
                  (sequenceFin_extract _ results argumentsResult i)
              rw [renamedRun]
              rw [sequenceFin_map_ok
                (fun i => (arguments i).expand dataTable)
                (fun _ => Term.rename rho) results argumentsResult]
              simp only [Except.ok.injEq]
              have mapsEqual : argumentSub _
                    (fun i => Term.rename rho (results i)) =
                  fun current entry => Term.rename rho
                    (argumentSub _ results current entry) := by
                funext sort entry
                exact (argumentSub_rename rho _ results sort entry).symm
              rw [mapsEqual]
              exact (ResourceForm.rename_subst rho
                (argumentSub _ results) body).symm

theorem expand_subst {V W : List S} (sigma : Sub signature V W)
    (dataTable : DataTable (signature := signature) definitions)
    (resourceTable : ResourceTable definitions)
    (expression : ResourceExpr definitions V)
    {formula : ResourceForm definitions V}
    (success : expression.expand dataTable resourceTable = .ok formula) :
    (expression.subst sigma).expand dataTable resourceTable =
      .ok (ResourceForm.subst sigma formula) := by
  induction expression generalizing formula with
  | atom symbol arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          simp only [Except.ok.injEq] at success
          subst formula
          simp only [subst, expand, ResourceForm.subst]
          have substitutedRun : sequenceFin
              (fun i => (DataExpr.subst sigma (arguments i)).expand dataTable) =
              sequenceFin (fun i => ((arguments i).expand dataTable).map
                (Term.subst sigma)) := by
            apply sequenceFin_congr
            intro i
            rw [sequenceFin_extract _ results argumentsResult i]
            exact DataExpr.expand_subst sigma dataTable (arguments i)
              (sequenceFin_extract _ results argumentsResult i)
          rw [substitutedRun]
          rw [sequenceFin_map_ok
            (fun i => (arguments i).expand dataTable)
            (fun _ => Term.subst sigma) results argumentsResult]
  | one =>
      simp only [expand] at success
      simp only [Except.ok.injEq] at success
      subst formula
      rfl
  | tensor left right leftIH rightIH =>
      simp only [expand] at success
      cases leftResult : left.expand dataTable resourceTable with
      | error =>
          rw [leftResult] at success
          cases success
      | ok leftFormula =>
          rw [leftResult] at success
          cases rightResult : right.expand dataTable resourceTable with
          | error =>
              rw [rightResult] at success
              cases success
          | ok rightFormula =>
              rw [rightResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand, ResourceForm.subst]
              rw [leftIH leftResult, rightIH rightResult]
  | lolli antecedent consequent antecedentIH consequentIH =>
      simp only [expand] at success
      cases antecedentResult : antecedent.expand dataTable resourceTable with
      | error =>
          rw [antecedentResult] at success
          cases success
      | ok antecedentFormula =>
          rw [antecedentResult] at success
          cases consequentResult : consequent.expand dataTable resourceTable with
          | error =>
              rw [consequentResult] at success
              cases success
          | ok consequentFormula =>
              rw [consequentResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand, ResourceForm.subst]
              rw [antecedentIH antecedentResult,
                consequentIH consequentResult]
  | call name arguments =>
      simp only [expand] at success
      cases argumentsResult : sequenceFin
          (fun i => (arguments i).expand dataTable) with
      | error =>
          rw [argumentsResult] at success
          cases success
      | ok results =>
          rw [argumentsResult] at success
          cases resourceResult : resourceTable name with
          | none =>
              rw [resourceResult] at success
              cases success
          | some body =>
              rw [resourceResult] at success
              simp only [Except.ok.injEq] at success
              subst formula
              simp only [subst, expand]
              rw [resourceResult]
              have substitutedRun : sequenceFin
                  (fun i => (DataExpr.subst sigma (arguments i)).expand dataTable) =
                  sequenceFin (fun i => ((arguments i).expand dataTable).map
                    (Term.subst sigma)) := by
                apply sequenceFin_congr
                intro i
                rw [sequenceFin_extract _ results argumentsResult i]
                exact DataExpr.expand_subst sigma dataTable (arguments i)
                  (sequenceFin_extract _ results argumentsResult i)
              rw [substitutedRun]
              rw [sequenceFin_map_ok
                (fun i => (arguments i).expand dataTable)
                (fun _ => Term.subst sigma) results argumentsResult]
              simp only [Except.ok.injEq]
              have mapsEqual : argumentSub _
                    (fun i => Term.subst sigma (results i)) =
                  Sub.comp sigma (argumentSub _ results) := by
                funext sort entry
                exact (argumentSub_subst sigma _ results sort entry).symm
              rw [mapsEqual]
              exact (ResourceForm.subst_comp (tau := sigma)
                (sigma := argumentSub _ results) body).symm

end ResourceExpr

end Logic.Reasoning
