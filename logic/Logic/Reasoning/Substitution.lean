import Logic.Reasoning.Renaming

/-! Typed term substitution and binder opening for the reasoning logic R.
Lifting crosses a quantifier by keeping its new variable and weakening every
term supplied for an older variable. -/

namespace Logic.Reasoning

/-- A sort-preserving map from variables to terms of the same sort. -/
abbrev Sub {S : Type} (signature : Signature S) (V W : List S) :=
  (sort : S) -> Var V sort -> Term signature W sort

namespace Sub

variable {S : Type} {signature : Signature S} {V W U : List S}

/-- The identity variable substitution. -/
def identity (signature : Signature S) (V : List S) : Sub signature V V :=
  fun _ x => .var x

/-- Lift a substitution under one binder. The head maps to the new bound
variable and every old image is weakened beneath that variable. -/
def lift (sort : S) (sigma : Sub signature V W) :
    Sub signature (sort :: V) (sort :: W) :=
  fun current x =>
    match x with
    | .head _ => .var (.head sort)
    | .tail _ y => Term.rename (Ren.weaken sort) (sigma current y)

/-- Substitution used to open one binder. The head is replaced by the
supplied term and older variables remain variables. -/
def head (sort : S) (value : Term signature V sort) :
    Sub signature (sort :: V) V :=
  fun _ x =>
    match x with
    | .head _ => value
    | .tail _ y => .var y

end Sub

namespace Term

variable {S : Type} {signature : Signature S} {V W U : List S}

/-- Substitute terms for every free variable of a term. -/
def subst (sigma : Sub signature V W) : {sort : S} ->
    Term signature V sort -> Term signature W sort
  | _, .var x => sigma _ x
  | _, .apply f arguments =>
      .apply f (fun i => subst sigma (arguments i))

end Term

namespace Sub

variable {S : Type} {signature : Signature S} {V W U : List S}

/-- First substitute `sigma`, then substitute `tau` in its result. -/
def comp (tau : Sub signature W U) (sigma : Sub signature V W) :
    Sub signature V U :=
  fun sort x => Term.subst tau (sigma sort x)

end Sub

namespace Term

variable {S : Type} {signature : Signature S} {V W U : List S}

theorem subst_congr (sigma tau : Sub signature V W)
    (pointwise : forall sort x, sigma sort x = tau sort x) :
    forall {sort : S} (t : Term signature V sort),
      subst sigma t = subst tau t := by
  intro sort t
  induction t with
  | var x => exact pointwise _ x
  | apply f arguments ih =>
      simp only [subst]
      congr 1
      funext i
      exact ih i

theorem subst_identity :
    forall {sort : S} (t : Term signature V sort),
      subst (Sub.identity signature V) t = t := by
  intro sort t
  induction t with
  | var x => rfl
  | apply f arguments ih =>
      simp only [subst]
      congr 1
      funext i
      exact ih i

/-- Term substitution commutes with a cast that only changes the sort
index. -/
theorem subst_cast {left right : S} (same : left = right)
    (sigma : Sub signature V W)
    (term : Term signature V left) :
    subst sigma (cast (congrArg (Term signature V) same) term) =
      cast (congrArg (Term signature W) same) (subst sigma term) := by
  cases same
  rfl

theorem subst_comp (tau : Sub signature W U) (sigma : Sub signature V W) :
    forall {sort : S} (t : Term signature V sort),
      subst tau (subst sigma t) = subst (Sub.comp tau sigma) t := by
  intro sort t
  induction t with
  | var x => rfl
  | apply f arguments ih =>
      simp only [subst]
      congr 1
      funext i
      exact ih i

/-- Substitution after renaming composes through the renamed variable map. -/
theorem subst_rename (rho : Ren V W) (sigma : Sub signature W U) :
    forall {sort : S} (t : Term signature V sort),
      subst sigma (rename rho t) =
        subst (fun current x => sigma current (rho current x)) t := by
  intro sort t
  induction t with
  | var x => rfl
  | apply f arguments ih =>
      simp only [rename, subst]
      congr 1
      funext i
      exact ih i

/-- Renaming after substitution maps every substituted term. -/
theorem rename_subst (rho : Ren W U) (sigma : Sub signature V W) :
    forall {sort : S} (t : Term signature V sort),
      rename rho (subst sigma t) =
        subst (fun current x => rename rho (sigma current x)) t := by
  intro sort t
  induction t with
  | var x => rfl
  | apply f arguments ih =>
      simp only [rename, subst]
      congr 1
      funext i
      exact ih i

/-- Substitution through a lifted map commutes with weakening. -/
theorem subst_lift_weaken (sort : S) (sigma : Sub signature V W) :
    forall {result : S} (t : Term signature V result),
      subst (Sub.lift sort sigma) (rename (Ren.weaken sort) t) =
        rename (Ren.weaken sort) (subst sigma t) := by
  intro result t
  rw [subst_rename]
  rw [rename_subst]
  apply subst_congr
  intro current x
  rfl

theorem subst_lift_identity (sort : S) :
    forall {result : S} (t : Term signature (sort :: V) result),
      subst (Sub.lift sort (Sub.identity signature V)) t =
        subst (Sub.identity signature (sort :: V)) t := by
  intro result t
  apply subst_congr
  intro current x
  cases x with
  | head => rfl
  | tail => rfl

theorem subst_lift_comp (sort : S) (tau : Sub signature W U)
    (sigma : Sub signature V W) :
    forall {result : S} (t : Term signature (sort :: V) result),
      subst (Sub.lift sort tau) (subst (Sub.lift sort sigma) t) =
        subst (Sub.lift sort (Sub.comp tau sigma)) t := by
  intro result t
  rw [subst_comp]
  apply subst_congr
  intro current x
  cases x with
  | head => rfl
  | tail t y =>
      simp only [Sub.lift, Sub.comp]
      exact subst_lift_weaken sort tau (sigma current y)

/-- Substitute every argument of a function application. -/
def substArguments (sigma : Sub signature V W) {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    (i : Fin (signature.functionArguments f).length) ->
      Term signature W ((signature.functionArguments f)[i]) :=
  fun i => subst sigma (arguments i)

theorem substArguments_congr (sigma tau : Sub signature V W)
    (pointwise : forall sort x, sigma sort x = tau sort x)
    {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    substArguments sigma arguments = substArguments tau arguments := by
  funext i
  exact subst_congr sigma tau pointwise (arguments i)

theorem substArguments_identity {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    substArguments (Sub.identity signature V) arguments = arguments := by
  funext i
  exact subst_identity (arguments i)

theorem substArguments_comp (tau : Sub signature W U)
    (sigma : Sub signature V W) {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    substArguments tau (substArguments sigma arguments) =
      substArguments (Sub.comp tau sigma) arguments := by
  funext i
  exact subst_comp tau sigma (arguments i)

/-- Open one outer binder by replacing its variable with `value` and keeping
every older variable in place. -/
def openBinder {sort result : S} (value : Term signature V sort)
    (body : Term signature (sort :: V) result) : Term signature V result :=
  subst (Sub.head sort value) body

theorem open_var_head {sort : S} (value : Term signature V sort) :
    openBinder value (.var (Var.head (V := V) sort)) = value := by
  rfl

theorem open_var_tail {sort result : S} (value : Term signature V sort)
    (x : Var V result) :
    openBinder value (.var (Var.tail sort x)) = .var x := by
  rfl

theorem open_weaken (sort : S) (value : Term signature V sort) :
    forall {result : S} (t : Term signature V result),
      openBinder value (rename (Ren.weaken sort) t) = t := by
  intro result t
  unfold openBinder
  rw [subst_rename]
  exact (subst_congr _ (Sub.identity signature V) (by
    intro current x
    rfl) t).trans (subst_identity t)

theorem subst_open (sigma : Sub signature V W) {sort : S}
    (value : Term signature V sort) {result : S}
    (body : Term signature (sort :: V) result) :
    subst sigma (openBinder value body) =
      openBinder (subst sigma value) (subst (Sub.lift sort sigma) body) := by
  unfold openBinder
  rw [subst_comp, subst_comp]
  apply subst_congr
  intro current x
  cases x with
  | head => rfl
  | tail t y =>
      simp only [Sub.head, Sub.lift, Sub.comp]
      exact (open_weaken sort (subst sigma value) (sigma current y)).symm

end Term

namespace Sub

variable {S : Type} {signature : Signature S} {V W U : List S}

theorem lift_identity (sort : S) :
    forall current x,
      lift sort (identity signature V) current x =
        identity signature (sort :: V) current x := by
  intro current x
  cases x with
  | head => rfl
  | tail => rfl

theorem lift_comp (sort : S) (tau : Sub signature W U)
    (sigma : Sub signature V W) :
    forall current x,
      lift sort (comp tau sigma) current x =
        comp (lift sort tau) (lift sort sigma) current x := by
  intro current x
  cases x with
  | head => rfl
  | tail t y =>
      simp only [lift, comp]
      exact (Term.subst_lift_weaken sort tau (sigma current y)).symm

theorem lift_congr (sort : S) {sigma tau : Sub signature V W}
    (pointwise : forall current x, sigma current x = tau current x) :
    forall current x,
      lift sort sigma current x = lift sort tau current x := by
  intro current x
  cases x with
  | head => rfl
  | tail t y =>
      simp only [lift]
      rw [pointwise current y]

end Sub

namespace Form

variable {S : Type}

/-- Substitute every argument of one relation application. -/
def substRelationArguments {V W : List S} {signature : Signature S}
    (sigma : Sub signature V W) {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    (i : Fin (signature.relationArguments p).length) ->
      Term signature W ((signature.relationArguments p)[i]) :=
  fun i => Term.subst sigma (arguments i)

theorem substRelationArguments_congr {V W : List S}
    {signature : Signature S} (sigma tau : Sub signature V W)
    (pointwise : forall sort x, sigma sort x = tau sort x)
    {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    substRelationArguments sigma arguments =
      substRelationArguments tau arguments := by
  funext i
  exact Term.subst_congr sigma tau pointwise (arguments i)

theorem substRelationArguments_identity {V : List S}
    {signature : Signature S} {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    substRelationArguments (Sub.identity signature V) arguments = arguments := by
  funext i
  exact Term.subst_identity (arguments i)

theorem substRelationArguments_comp {V W U : List S}
    {signature : Signature S} (tau : Sub signature W U)
    (sigma : Sub signature V W) {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    substRelationArguments tau (substRelationArguments sigma arguments) =
      substRelationArguments (Sub.comp tau sigma) arguments := by
  funext i
  exact Term.subst_comp tau sigma (arguments i)

theorem substRelationArguments_rename {V W U : List S}
    {signature : Signature S} (rho : Ren V W)
    (sigma : Sub signature W U) {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    substRelationArguments sigma (renameRelationArguments rho arguments) =
      substRelationArguments (fun current x => sigma current (rho current x))
        arguments := by
  funext i
  exact Term.subst_rename rho sigma (arguments i)

theorem renameRelationArguments_subst {V W U : List S}
    {signature : Signature S} (rho : Ren W U)
    (sigma : Sub signature V W) {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    renameRelationArguments rho (substRelationArguments sigma arguments) =
      substRelationArguments (fun current x => Term.rename rho (sigma current x))
        arguments := by
  funext i
  exact Term.rename_subst rho sigma (arguments i)

/-- Substitute terms for every free variable of a reasoning formula. -/
def subst {V W : List S} {signature : Signature S}
    (sigma : Sub signature V W) : Form signature V -> Form signature W
  | .atom p arguments =>
      .atom p (substRelationArguments sigma arguments)
  | .eq left right => .eq (Term.subst sigma left) (Term.subst sigma right)
  | .false => .false
  | .conj left right => .conj (subst sigma left) (subst sigma right)
  | .disj left right => .disj (subst sigma left) (subst sigma right)
  | .imp antecedent consequent =>
      .imp (subst sigma antecedent) (subst sigma consequent)
  | .all sort body => .all sort (subst (Sub.lift sort sigma) body)
  | .ex sort body => .ex sort (subst (Sub.lift sort sigma) body)

theorem subst_congr {V W : List S} {signature : Signature S}
    (sigma tau : Sub signature V W)
    (pointwise : forall sort x, sigma sort x = tau sort x) :
    forall formula : Form signature V,
      subst sigma formula = subst tau formula
  | .atom _ arguments => by
      simp only [subst]
      exact congrArg (Form.atom (signature := signature) _)
        (substRelationArguments_congr sigma tau pointwise arguments)
  | .eq left right => by
      simp only [subst]
      rw [Term.subst_congr sigma tau pointwise left,
        Term.subst_congr sigma tau pointwise right]
  | .false => rfl
  | .conj left right => by
      simp only [subst]
      rw [subst_congr sigma tau pointwise left,
        subst_congr sigma tau pointwise right]
  | .disj left right => by
      simp only [subst]
      rw [subst_congr sigma tau pointwise left,
        subst_congr sigma tau pointwise right]
  | .imp antecedent consequent => by
      simp only [subst]
      rw [subst_congr sigma tau pointwise antecedent,
        subst_congr sigma tau pointwise consequent]
  | .all sort body => by
      simp only [subst]
      exact congrArg (Form.all sort)
        (subst_congr (Sub.lift sort sigma) (Sub.lift sort tau)
          (Sub.lift_congr sort pointwise) body)
  | .ex sort body => by
      simp only [subst]
      exact congrArg (Form.ex sort)
        (subst_congr (Sub.lift sort sigma) (Sub.lift sort tau)
          (Sub.lift_congr sort pointwise) body)

theorem subst_identity {V : List S} {signature : Signature S} :
    forall formula : Form signature V,
      subst (Sub.identity signature V) formula = formula
  | .atom _ arguments => by
      simp only [subst]
      exact congrArg (Form.atom (signature := signature) _)
        (substRelationArguments_identity arguments)
  | .eq left right => by
      simp only [subst, Term.subst_identity]
  | .false => rfl
  | .conj left right => by
      simp only [subst, subst_identity]
  | .disj left right => by
      simp only [subst, subst_identity]
  | .imp antecedent consequent => by
      simp only [subst, subst_identity]
  | .all sort body => by
      simp only [subst]
      have mapped : subst (Sub.lift sort (Sub.identity signature V)) body =
          subst (Sub.identity signature (sort :: V)) body :=
        subst_congr _ _ (Sub.lift_identity sort) body
      rw [mapped, subst_identity]
  | .ex sort body => by
      simp only [subst]
      have mapped : subst (Sub.lift sort (Sub.identity signature V)) body =
          subst (Sub.identity signature (sort :: V)) body :=
        subst_congr _ _ (Sub.lift_identity sort) body
      rw [mapped, subst_identity]

theorem subst_comp {V W U : List S} {signature : Signature S}
    (tau : Sub signature W U) (sigma : Sub signature V W) :
    forall formula : Form signature V,
      subst tau (subst sigma formula) =
        subst (Sub.comp tau sigma) formula
  | .atom _ arguments => by
      simp only [subst]
      exact congrArg (Form.atom (signature := signature) _)
        (substRelationArguments_comp tau sigma arguments)
  | .eq left right => by
      simp only [subst, Term.subst_comp]
  | .false => rfl
  | .conj left right => by
      simp only [subst, subst_comp]
  | .disj left right => by
      simp only [subst, subst_comp]
  | .imp antecedent consequent => by
      simp only [subst, subst_comp]
  | .all sort body => by
      simp only [subst]
      rw [subst_comp (Sub.lift sort tau) (Sub.lift sort sigma) body]
      exact congrArg (Form.all sort)
        (subst_congr _ _ (fun current x =>
          (Sub.lift_comp sort tau sigma current x).symm) body)
  | .ex sort body => by
      simp only [subst]
      rw [subst_comp (Sub.lift sort tau) (Sub.lift sort sigma) body]
      exact congrArg (Form.ex sort)
        (subst_congr _ _ (fun current x =>
          (Sub.lift_comp sort tau sigma current x).symm) body)

/-- Substitution after renaming composes through the mapped variables. -/
theorem subst_rename {V W U : List S} {signature : Signature S}
    (rho : Ren V W) (sigma : Sub signature W U) :
    forall formula : Form signature V,
      subst sigma (rename rho formula) =
        subst (fun current x => sigma current (rho current x)) formula
  | .atom _ arguments => by
      simp only [subst, rename]
      exact congrArg (Form.atom (signature := signature) _)
        (substRelationArguments_rename rho sigma arguments)
  | .eq left right => by
      simp only [subst, rename]
      rw [Term.subst_rename rho sigma left, Term.subst_rename rho sigma right]
  | .false => rfl
  | .conj left right => by
      simp only [subst, rename]
      rw [subst_rename rho sigma left, subst_rename rho sigma right]
  | .disj left right => by
      simp only [subst, rename]
      rw [subst_rename rho sigma left, subst_rename rho sigma right]
  | .imp antecedent consequent => by
      simp only [subst, rename]
      rw [subst_rename rho sigma antecedent,
        subst_rename rho sigma consequent]
  | .all sort body => by
      simp only [subst, rename]
      rw [subst_rename (Ren.lift sort rho) (Sub.lift sort sigma) body]
      exact congrArg (Form.all sort)
        (subst_congr _ _ (fun current x => by
          cases x with
          | head => rfl
          | tail t y =>
              simp only [Sub.lift]
              rfl) body)
  | .ex sort body => by
      simp only [subst, rename]
      rw [subst_rename (Ren.lift sort rho) (Sub.lift sort sigma) body]
      exact congrArg (Form.ex sort)
        (subst_congr _ _ (fun current x => by
          cases x with
          | head => rfl
          | tail t y =>
              simp only [Sub.lift]
              rfl) body)

/-- Renaming after substitution maps every substituted term. -/
theorem rename_subst {V W U : List S} {signature : Signature S}
    (rho : Ren W U) (sigma : Sub signature V W) :
    forall formula : Form signature V,
      rename rho (subst sigma formula) =
        subst (fun current x => Term.rename rho (sigma current x)) formula
  | .atom _ arguments => by
      simp only [subst, rename]
      exact congrArg (Form.atom (signature := signature) _)
        (renameRelationArguments_subst rho sigma arguments)
  | .eq left right => by
      simp only [subst, rename]
      rw [Term.rename_subst rho sigma left, Term.rename_subst rho sigma right]
  | .false => rfl
  | .conj left right => by
      simp only [subst, rename]
      rw [rename_subst rho sigma left, rename_subst rho sigma right]
  | .disj left right => by
      simp only [subst, rename]
      rw [rename_subst rho sigma left, rename_subst rho sigma right]
  | .imp antecedent consequent => by
      simp only [subst, rename]
      rw [rename_subst rho sigma antecedent,
        rename_subst rho sigma consequent]
  | .all sort body => by
      simp only [subst, rename]
      rw [rename_subst (Ren.lift sort rho) (Sub.lift sort sigma) body]
      exact congrArg (Form.all sort)
        (subst_congr _ _ (fun current x => by
          cases x with
          | head => rfl
          | tail t y =>
              simp only [Sub.lift]
              calc
                Term.rename (Ren.lift sort rho)
                    (Term.rename (Ren.weaken sort) (sigma current y)) =
                  Term.rename
                    (Ren.comp (Ren.lift sort rho) (Ren.weaken sort))
                    (sigma current y) :=
                    Term.rename_comp _ _ (sigma current y)
                _ = Term.rename (Ren.comp (Ren.weaken sort) rho)
                    (sigma current y) := by
                    apply Term.rename_congr
                    intro sort' x
                    exact Ren.lift_weaken sort rho sort' x
                _ = Term.rename (Ren.weaken sort)
                    (Term.rename rho (sigma current y)) :=
                    (Term.rename_comp (Ren.weaken sort) rho
                      (sigma current y)).symm) body)
  | .ex sort body => by
      simp only [subst, rename]
      rw [rename_subst (Ren.lift sort rho) (Sub.lift sort sigma) body]
      exact congrArg (Form.ex sort)
        (subst_congr _ _ (fun current x => by
          cases x with
          | head => rfl
          | tail t y =>
              simp only [Sub.lift]
              calc
                Term.rename (Ren.lift sort rho)
                    (Term.rename (Ren.weaken sort) (sigma current y)) =
                  Term.rename
                    (Ren.comp (Ren.lift sort rho) (Ren.weaken sort))
                    (sigma current y) :=
                    Term.rename_comp _ _ (sigma current y)
                _ = Term.rename (Ren.comp (Ren.weaken sort) rho)
                    (sigma current y) := by
                    apply Term.rename_congr
                    intro sort' x
                    exact Ren.lift_weaken sort rho sort' x
                _ = Term.rename (Ren.weaken sort)
                    (Term.rename rho (sigma current y)) :=
                    (Term.rename_comp (Ren.weaken sort) rho
                      (sigma current y)).symm) body)

/-- Open one outer quantifier with a term from the surrounding scope. -/
def openBinder {V : List S} {sort : S} {signature : Signature S}
    (value : Term signature V sort) (body : Form signature (sort :: V)) :
    Form signature V :=
  subst (Sub.head sort value) body

theorem open_weaken {V : List S} {signature : Signature S} (sort : S)
    (value : Term signature V sort) (formula : Form signature V) :
    openBinder value (rename (Ren.weaken sort) formula) = formula := by
  unfold openBinder
  rw [subst_rename]
  exact (subst_congr _ (Sub.identity signature V) (by
    intro current x
    rfl) formula).trans (subst_identity formula)

/-- Substitution commutes with opening by substituting both the argument
and the quantified body. -/
theorem subst_open {V W : List S} {signature : Signature S}
    (sigma : Sub signature V W) {sort : S}
    (value : Term signature V sort)
    (body : Form signature (sort :: V)) :
    subst sigma (openBinder value body) =
      openBinder (Term.subst sigma value)
        (subst (Sub.lift sort sigma) body) := by
  unfold openBinder
  rw [subst_comp, subst_comp]
  apply subst_congr
  intro current x
  cases x with
  | head => rfl
  | tail t y =>
      simp only [Sub.head, Sub.lift, Sub.comp]
      exact (Term.open_weaken sort (Term.subst sigma value)
        (sigma current y)).symm

/-- Substitute terms in an ordered list of reusable reasoning assumptions. -/
def substList {V W : List S} {signature : Signature S}
    (sigma : Sub signature V W) : List (Form signature V) ->
      List (Form signature W)
  | [] => []
  | formula :: rest => subst sigma formula :: substList sigma rest

theorem substList_congr {V W : List S} {signature : Signature S}
    (sigma tau : Sub signature V W)
    (pointwise : forall sort x, sigma sort x = tau sort x) :
    forall hypotheses : List (Form signature V),
      substList sigma hypotheses = substList tau hypotheses
  | [] => rfl
  | formula :: rest => by
      simp only [substList, subst_congr sigma tau pointwise formula,
        substList_congr sigma tau pointwise rest]

theorem substList_identity {V : List S} {signature : Signature S} :
    forall hypotheses : List (Form signature V),
      substList (Sub.identity signature V) hypotheses = hypotheses
  | [] => rfl
  | formula :: rest => by
      simp only [substList, subst_identity formula, substList_identity rest]

theorem substList_comp {V W U : List S} {signature : Signature S}
    (tau : Sub signature W U) (sigma : Sub signature V W) :
    forall hypotheses : List (Form signature V),
      substList tau (substList sigma hypotheses) =
        substList (Sub.comp tau sigma) hypotheses
  | [] => rfl
  | formula :: rest => by
      simp only [substList, subst_comp tau sigma formula,
        substList_comp tau sigma rest]

end Form

end Logic.Reasoning
