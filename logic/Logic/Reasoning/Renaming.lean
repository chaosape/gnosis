import Logic.Reasoning.Syntax

/-! Typed variable renaming for the reasoning logic R. The map laws are
stated pointwise. Terms, formulas and hypothesis lists transport by recursion
over syntax, lifting a map under each quantifier. -/

namespace Logic.Reasoning

/-- A sort-preserving map from variables in `V` to variables in `W`. -/
abbrev Ren {S : Type} (V W : List S) := (sort : S) -> Var V sort -> Var W sort

namespace Ren

variable {S : Type} {V W U : List S}

/-- The identity renaming on one scope. -/
def identity (V : List S) : Ren V V := fun _ x => x

/-- First apply `rho`, then apply `sigma`. -/
def comp (sigma : Ren W U) (rho : Ren V W) : Ren V U := fun sort x =>
  sigma sort (rho sort x)

/-- Embed every variable under a newer declaration. -/
def weaken (extra : S) {V : List S} : Ren V (extra :: V) := fun _ x =>
  Var.weaken extra x

/-- Rename under a binder. The new head is fixed and older variables go
through the supplied map. -/
def lift (extra : S) (rho : Ren V W) : Ren (extra :: V) (extra :: W) :=
  fun sort x =>
    match x with
    | .head _ => .head extra
    | .tail _ y => .tail extra (rho sort y)

theorem comp_identity (rho : Ren V W) :
    forall sort x, comp (identity W) rho sort x = rho sort x := by
  intro sort x
  rfl

theorem identity_comp (rho : Ren V W) :
    forall sort x, comp rho (identity V) sort x = rho sort x := by
  intro sort x
  rfl

theorem comp_comp {X : List S} (tau : Ren U X) (sigma : Ren W U)
    (rho : Ren V W) :
    forall sort x,
      comp (comp tau sigma) rho sort x = comp tau (comp sigma rho) sort x := by
  intro sort x
  rfl

/-- Pointwise congruence avoids identifying different map records. -/
theorem comp_congr {sigma sigma' : Ren W U} {rho rho' : Ren V W}
    (left : forall sort x, sigma sort x = sigma' sort x)
    (right : forall sort x, rho sort x = rho' sort x) :
    forall sort x, comp sigma rho sort x = comp sigma' rho' sort x := by
  intro sort x
  change sigma sort (rho sort x) = sigma' sort (rho' sort x)
  rw [left, right]

theorem lift_identity (extra : S) :
    forall sort x,
      lift extra (identity V) sort x = identity (extra :: V) sort x := by
  intro sort x
  cases x with
  | head => rfl
  | tail => rfl

theorem lift_comp (extra : S) (sigma : Ren W U) (rho : Ren V W) :
    forall sort x,
      lift extra (comp sigma rho) sort x =
        comp (lift extra sigma) (lift extra rho) sort x := by
  intro sort x
  cases x with
  | head => rfl
  | tail => rfl

theorem lift_congr (extra : S) {rho sigma : Ren V W}
    (pointwise : forall sort x, rho sort x = sigma sort x) :
    forall sort x,
      lift extra rho sort x = lift extra sigma sort x := by
  intro sort x
  cases x with
  | head => rfl
  | tail => simp only [lift, pointwise]

/-- Lifting commutes with weakening at the same binder sort. -/
theorem lift_weaken (extra : S) (rho : Ren V W) :
    forall sort x,
      lift extra rho sort (weaken extra sort x) =
        weaken extra sort (rho sort x) := by
  intro sort x
  rfl

end Ren

namespace Term

variable {S : Type} {signature : Signature S} {V W U : List S}

/-- Rename every free variable of a term. -/
def rename (rho : Ren V W) : {sort : S} -> Term signature V sort ->
    Term signature W sort
  | _, .var x => .var (rho _ x)
  | _, .apply f arguments => .apply f (fun i => rename rho (arguments i))

/-- Renaming commutes with a cast that only changes the sort index. -/
theorem rename_cast {left right : S} (same : left = right)
    (rho : Ren V W) (term : Term signature V left) :
    rename rho (cast (congrArg (Term signature V) same) term) =
      cast (congrArg (Term signature W) same) (rename rho term) := by
  cases same
  rfl

/-- Rename every argument of one function or relation application. -/
def renameArguments (rho : Ren V W) {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    (i : Fin (signature.functionArguments f).length) ->
      Term signature W ((signature.functionArguments f)[i]) :=
  fun i => rename rho (arguments i)

theorem rename_congr (rho sigma : Ren V W)
    (pointwise : forall sort x, rho sort x = sigma sort x) :
    forall {sort : S} (t : Term signature V sort),
      rename rho t = rename sigma t := by
  intro sort t
  induction t with
  | var x => simp only [rename, pointwise]
  | apply f arguments ih =>
    simp only [rename]
    congr 1
    funext i
    exact ih i

theorem rename_identity :
    forall {sort : S} (t : Term signature V sort),
      rename (Ren.identity V) t = t := by
  intro sort t
  induction t with
  | var x => rfl
  | apply f arguments ih =>
    simp only [rename]
    congr 1
    funext i
    exact ih i

theorem rename_comp (sigma : Ren W U) (rho : Ren V W) :
    forall {sort : S} (t : Term signature V sort),
      rename sigma (rename rho t) = rename (Ren.comp sigma rho) t := by
  intro sort t
  induction t with
  | var x => rfl
  | apply f arguments ih =>
    simp only [rename]
    congr 1
    funext i
    exact ih i

theorem renameArguments_congr (rho sigma : Ren V W)
    (pointwise : forall sort x, rho sort x = sigma sort x)
    {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    renameArguments rho arguments = renameArguments sigma arguments := by
  funext i
  exact rename_congr rho sigma pointwise (arguments i)

theorem renameArguments_identity {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    renameArguments (Ren.identity V) arguments = arguments := by
  funext i
  exact rename_identity (arguments i)

theorem renameArguments_comp (sigma : Ren W U) (rho : Ren V W)
    {f : signature.Function}
    (arguments : (i : Fin (signature.functionArguments f).length) ->
      Term signature V ((signature.functionArguments f)[i])) :
    renameArguments sigma (renameArguments rho arguments) =
      renameArguments (Ren.comp sigma rho) arguments := by
  funext i
  exact rename_comp sigma rho (arguments i)

end Term

namespace Form

variable {S : Type} {signature : Signature S}

/-- Rename every argument of one relation application. -/
def renameRelationArguments {V W : List S} (rho : Ren V W)
    {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    (i : Fin (signature.relationArguments p).length) ->
      Term signature W ((signature.relationArguments p)[i]) :=
  fun i => Term.rename rho (arguments i)

theorem renameRelationArguments_congr {V W : List S} (rho sigma : Ren V W)
    (pointwise : forall sort x, rho sort x = sigma sort x)
    {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    renameRelationArguments rho arguments =
      renameRelationArguments sigma arguments := by
  funext i
  exact Term.rename_congr rho sigma pointwise (arguments i)

theorem renameRelationArguments_identity {V : List S}
    {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    renameRelationArguments (Ren.identity V) arguments = arguments := by
  funext i
  exact Term.rename_identity (arguments i)

theorem renameRelationArguments_comp {V W U : List S}
    (sigma : Ren W U) (rho : Ren V W) {p : signature.Relation}
    (arguments : (i : Fin (signature.relationArguments p).length) ->
      Term signature V ((signature.relationArguments p)[i])) :
    renameRelationArguments sigma (renameRelationArguments rho arguments) =
      renameRelationArguments (Ren.comp sigma rho) arguments := by
  funext i
  exact Term.rename_comp sigma rho (arguments i)

/-- Rename every free variable of a reasoning formula, lifting the map
under each quantifier. -/
def rename : {V W : List S} -> Ren V W -> Form signature V ->
    Form signature W
  | _, _, rho, .atom p arguments =>
      .atom p (renameRelationArguments rho arguments)
  | _, _, rho, .eq left right =>
      .eq (Term.rename rho left) (Term.rename rho right)
  | _, _, _, .false => .false
  | _, _, rho, .conj left right =>
      .conj (rename rho left) (rename rho right)
  | _, _, rho, .disj left right =>
      .disj (rename rho left) (rename rho right)
  | _, _, rho, .imp antecedent consequent =>
      .imp (rename rho antecedent) (rename rho consequent)
  | _, _, rho, .all sort body =>
      .all sort (rename (Ren.lift sort rho) body)
  | _, _, rho, .ex sort body =>
      .ex sort (rename (Ren.lift sort rho) body)

theorem rename_congr :
    {V W : List S} -> (rho sigma : Ren V W) ->
      (forall sort x, rho sort x = sigma sort x) ->
      (formula : Form signature V) ->
      rename rho formula = rename sigma formula
  | _, _, rho, sigma, pointwise, .atom _ arguments => by
    simp only [rename]
    exact congrArg (Form.atom (signature := signature) _)
      (renameRelationArguments_congr rho sigma pointwise arguments)
  | _, _, rho, sigma, pointwise, .eq left right => by
    simp only [rename]
    rw [Term.rename_congr rho sigma pointwise left,
      Term.rename_congr rho sigma pointwise right]
  | _, _, _, _, _, .false => rfl
  | _, _, rho, sigma, pointwise, .conj left right => by
    simp only [rename]
    rw [rename_congr rho sigma pointwise left,
      rename_congr rho sigma pointwise right]
  | _, _, rho, sigma, pointwise, .disj left right => by
    simp only [rename]
    rw [rename_congr rho sigma pointwise left,
      rename_congr rho sigma pointwise right]
  | _, _, rho, sigma, pointwise, .imp antecedent consequent => by
    simp only [rename]
    rw [rename_congr rho sigma pointwise antecedent,
      rename_congr rho sigma pointwise consequent]
  | _, _, rho, sigma, pointwise, .all sort body => by
    simp only [rename]
    exact congrArg (Form.all sort)
      (rename_congr (Ren.lift sort rho) (Ren.lift sort sigma)
        (Ren.lift_congr sort pointwise) body)
  | _, _, rho, sigma, pointwise, .ex sort body => by
    simp only [rename]
    exact congrArg (Form.ex sort)
      (rename_congr (Ren.lift sort rho) (Ren.lift sort sigma)
        (Ren.lift_congr sort pointwise) body)

theorem rename_identity :
    {V : List S} -> (formula : Form signature V) ->
      rename (Ren.identity V) formula = formula
  | _, .atom _ arguments => by
    simp only [rename]
    exact congrArg (Form.atom (signature := signature) _)
      (renameRelationArguments_identity arguments)
  | _, .eq left right => by
    simp only [rename]
    rw [Term.rename_identity left, Term.rename_identity right]
  | _, .false => rfl
  | _, .conj left right => by
    simp only [rename]
    rw [rename_identity left, rename_identity right]
  | _, .disj left right => by
    simp only [rename]
    rw [rename_identity left, rename_identity right]
  | _, .imp antecedent consequent => by
    simp only [rename]
    rw [rename_identity antecedent, rename_identity consequent]
  | V, .all sort body => by
    simp only [rename]
    have mapped : rename (Ren.lift sort (Ren.identity V)) body =
        rename (Ren.identity (sort :: V)) body :=
      rename_congr _ _ (Ren.lift_identity sort) body
    rw [mapped, rename_identity]
  | V, .ex sort body => by
    simp only [rename]
    have mapped : rename (Ren.lift sort (Ren.identity V)) body =
        rename (Ren.identity (sort :: V)) body :=
      rename_congr _ _ (Ren.lift_identity sort) body
    rw [mapped, rename_identity]

theorem rename_comp :
    {V W U : List S} -> (sigma : Ren W U) -> (rho : Ren V W) ->
    (formula : Form signature V) ->
      rename sigma (rename rho formula) = rename (Ren.comp sigma rho) formula
  | _, _, _, sigma, rho, .atom _ arguments => by
    simp only [rename]
    exact congrArg (Form.atom (signature := signature) _)
      (renameRelationArguments_comp sigma rho arguments)
  | _, _, _, sigma, rho, .eq left right => by
    simp only [rename]
    rw [Term.rename_comp sigma rho left, Term.rename_comp sigma rho right]
  | _, _, _, _, _, .false => rfl
  | _, _, _, sigma, rho, .conj left right => by
    simp only [rename]
    rw [rename_comp sigma rho left, rename_comp sigma rho right]
  | _, _, _, sigma, rho, .disj left right => by
    simp only [rename]
    rw [rename_comp sigma rho left, rename_comp sigma rho right]
  | _, _, _, sigma, rho, .imp antecedent consequent => by
    simp only [rename]
    rw [rename_comp sigma rho antecedent, rename_comp sigma rho consequent]
  | _, _, _, sigma, rho, .all sort body => by
    simp only [rename]
    rw [rename_comp (Ren.lift sort sigma) (Ren.lift sort rho) body]
    exact congrArg (Form.all sort) (rename_congr _ _ (fun sort' x =>
      (Ren.lift_comp sort sigma rho sort' x).symm) body)
  | _, _, _, sigma, rho, .ex sort body => by
    simp only [rename]
    rw [rename_comp (Ren.lift sort sigma) (Ren.lift sort rho) body]
    exact congrArg (Form.ex sort) (rename_congr _ _ (fun sort' x =>
      (Ren.lift_comp sort sigma rho sort' x).symm) body)

variable {V W U : List S}

/-- Rename an ordered list of reusable reasoning assumptions. -/
def renameList (rho : Ren V W) : List (Form signature V) ->
    List (Form signature W)
  | [] => []
  | formula :: rest => rename rho formula :: renameList rho rest

theorem renameList_congr (rho sigma : Ren V W)
    (pointwise : forall sort x, rho sort x = sigma sort x) :
    forall hypotheses : List (Form signature V),
      renameList rho hypotheses = renameList sigma hypotheses
  | [] => rfl
  | formula :: rest => by
    simp only [renameList, rename_congr rho sigma pointwise formula,
      renameList_congr rho sigma pointwise rest]

theorem renameList_identity :
    forall hypotheses : List (Form signature V),
      renameList (Ren.identity V) hypotheses = hypotheses
  | [] => rfl
  | formula :: rest => by
    simp only [renameList, rename_identity formula, renameList_identity rest]

theorem renameList_comp (sigma : Ren W U) (rho : Ren V W) :
    forall hypotheses : List (Form signature V),
      renameList sigma (renameList rho hypotheses) =
        renameList (Ren.comp sigma rho) hypotheses
  | [] => rfl
  | formula :: rest => by
    simp only [renameList, rename_comp sigma rho formula,
      renameList_comp sigma rho rest]

end Form

end Logic.Reasoning
