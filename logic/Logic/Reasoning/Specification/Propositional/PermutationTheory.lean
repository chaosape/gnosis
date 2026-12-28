import Logic.Reasoning.Specification.Propositional.PermutationFold
import Logic.Reasoning.Specification.Propositional.EvidenceWitness
import Logic.Reasoning.Declarations.RecursionTheory

/-! The endpoint and join computations as four ordinary R12 declarations.
The original data constructors are included, with the same argument order.
Checking structural descent is separate from realizing the equations. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

inductive Kind where
  | data (sort : DataSort)
  | witness
  | selection
  | partition
  | joins

abbrev ctx := Kind.data .context
abbrev item := Kind.data .formula

inductive Node where
  | original (symbol : Symbol)
  | empty | keep | swap | trans
  | leaf | branch
  | selectHere | selectThere
  | partEmpty | partLeft | partRight

inductive Pass where
  | source | target | actual | expected

inductive BranchProjection where
  | left | right | actual | expected

inductive Fn where
  | inl : Node -> Fn
  | inr : Pass -> Fn
  | project : BranchProjection -> Fn
  | contextAppend
  | contextLength
  | selectionSource
  | selectionSelected
  | selectionResidual
  | partitionSource
  | partitionLeft
  | partitionRight

def nodeIdentifier : Node -> Nat
  | .empty => 0
  | .keep => 1
  | .swap => 2
  | .trans => 3
  | .leaf => 4
  | .branch => 5
  | .selectHere => 6
  | .selectThere => 7
  | .partEmpty => 8
  | .partLeft => 9
  | .partRight => 10
  | .original s => 100 + functionId s

theorem nodeIdentifier_injective {left right : Node}
    (equal : nodeIdentifier left = nodeIdentifier right) : left = right := by
  cases left <;> cases right <;> simp [nodeIdentifier] at equal
  all_goals
    first
    | rfl
    | omega
    | (apply congrArg Node.original
       apply functionId_injective
       exact equal)

def identifier : Fn -> Nat
  | .project .left => 0
  | .project .right => 1
  | .project .actual => 2
  | .project .expected => 3
  | .inr .source => 10
  | .inr .target => 11
  | .inr .actual => 12
  | .inr .expected => 13
  | .contextAppend => 20
  | .contextLength => 21
  | .selectionSource => 22
  | .selectionSelected => 23
  | .selectionResidual => 24
  | .partitionSource => 25
  | .partitionLeft => 26
  | .partitionRight => 27
  | .inl node => 1000 + nodeIdentifier node

theorem identifier_injective {left right : Fn}
    (equal : identifier left = identifier right) : left = right := by
  cases left with
  | project leftProjection =>
      cases right with
      | project rightProjection =>
          cases leftProjection <;> cases rightProjection <;>
            simp [identifier] at equal <;> first | rfl | omega
      | inr pass => cases leftProjection <;> cases pass <;> simp [identifier] at equal
      | inl node =>
          cases leftProjection <;> cases node <;>
            simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource | selectionSelected |
        selectionResidual | partitionSource | partitionLeft | partitionRight =>
          cases leftProjection <;> simp [identifier] at equal
  | inr pass =>
      cases right with
      | project rightProjection =>
          cases pass <;> cases rightProjection <;> simp [identifier] at equal
      | inr other =>
          cases pass <;> cases other <;> simp [identifier] at equal <;>
            first | rfl | omega
      | inl node =>
          cases pass <;> cases node <;>
            simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource | selectionSelected |
        selectionResidual | partitionSource | partitionLeft | partitionRight =>
          cases pass <;> simp [identifier] at equal
  | inl node =>
      cases right with
      | project projection =>
          cases node <;> cases projection <;>
            simp [identifier, nodeIdentifier] at equal <;> omega
      | inr pass =>
          cases node <;> cases pass <;>
            simp [identifier, nodeIdentifier] at equal <;> omega
      | inl other =>
          apply congrArg Fn.inl
          apply nodeIdentifier_injective
          simp [identifier] at equal
          omega
      | contextAppend | contextLength | selectionSource | selectionSelected |
        selectionResidual | partitionSource | partitionLeft | partitionRight =>
          cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
  | contextAppend =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend => rfl
      | contextLength | selectionSource | selectionSelected | selectionResidual |
        partitionSource | partitionLeft | partitionRight => simp [identifier] at equal
  | contextLength =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend => simp [identifier] at equal
      | contextLength => rfl
      | selectionSource | selectionSelected | selectionResidual |
        partitionSource | partitionLeft | partitionRight => simp [identifier] at equal
  | selectionSource =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength => simp [identifier] at equal
      | selectionSource => rfl
      | selectionSelected | selectionResidual | partitionSource | partitionLeft |
        partitionRight => simp [identifier] at equal
  | selectionSelected =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource => simp [identifier] at equal
      | selectionSelected => rfl
      | selectionResidual | partitionSource | partitionLeft | partitionRight =>
          simp [identifier] at equal
  | selectionResidual =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource | selectionSelected =>
          simp [identifier] at equal
      | selectionResidual => rfl
      | partitionSource | partitionLeft | partitionRight => simp [identifier] at equal
  | partitionSource =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource | selectionSelected |
        selectionResidual => simp [identifier] at equal
      | partitionSource => rfl
      | partitionLeft | partitionRight => simp [identifier] at equal
  | partitionLeft =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource | selectionSelected |
        selectionResidual | partitionSource => simp [identifier] at equal
      | partitionLeft => rfl
      | partitionRight => simp [identifier] at equal
  | partitionRight =>
      cases right with
      | project projection => cases projection <;> simp [identifier] at equal
      | inr pass => cases pass <;> simp [identifier] at equal
      | inl node => cases node <;> simp [identifier, nodeIdentifier] at equal <;> omega
      | contextAppend | contextLength | selectionSource | selectionSelected |
        selectionResidual | partitionSource | partitionLeft =>
          simp [identifier] at equal
      | partitionRight => rfl

abbrev Pass.result : Pass -> Kind
  | .source | .target => ctx
  | .actual | .expected => .joins

abbrev BranchProjection.result : BranchProjection -> Kind
  | .left | .right => ctx
  | .actual | .expected => .joins

abbrev result : Fn -> Kind
  | .inl (.original s) => .data (signature.functionResult s)
  | .inl .leaf | .inl .branch => .joins
  | .inl .empty | .inl .keep | .inl .swap | .inl .trans => .witness
  | .inl .selectHere | .inl .selectThere => .selection
  | .inl .partEmpty | .inl .partLeft | .inl .partRight => .partition
  | .inr p => p.result
  | .project p => p.result
  | .contextAppend => ctx
  | .contextLength => .data .label
  | .selectionSource | .selectionResidual => ctx
  | .selectionSelected => item
  | .partitionSource | .partitionLeft | .partitionRight => ctx

abbrev fields : Fn -> List Kind
  | .inl (.original s) => (signature.functionArguments s).map Kind.data
  | .inl .empty | .inl .leaf => []
  | .inl .keep => [item, .witness]
  | .inl .swap => [item, item, .witness]
  | .inl .trans => [ctx, .witness, .witness]
  | .inl .branch => [ctx, ctx, .joins, .joins]
  | .inl .selectHere => [item, ctx]
  | .inl .selectThere => [item, .selection]
  | .inl .partEmpty => []
  | .inl .partLeft | .inl .partRight => [item, .partition]
  | .inr _ => [.witness]
  | .project _ => [.joins]
  | .contextAppend => [ctx, ctx]
  | .contextLength => [ctx]
  | .selectionSource | .selectionResidual | .selectionSelected => [.selection]
  | .partitionSource | .partitionLeft | .partitionRight => [.partition]

abbrev sig : Signature Kind where
  Function := Fn
  Relation := Empty
  functionId := identifier
  relationId := fun r => nomatch r
  functionArguments := fields
  functionResult := result
  relationArguments := fun r => nomatch r
  functionId_injective := identifier_injective
  relationId_injective := by intro r; cases r

abbrev grammar : DataDescription Kind sig where
  Constructor := Node
  function := .inl
  function_injective := by intro x y h; exact Fn.inl.inj h

abbrev plan (p : Pass) : ArgumentPlan (signature := sig) (.inr p) .witness where
  parameterSorts := []
  recursiveArgument := (0 : Fin 1)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := fun i _ => (by match (i : Fin 1) with | Fin.mk 0 _ => rfl)
  role_sorted := fun _ i => nomatch i
  parameterArgument := fun i => nomatch i
  role_parameter := fun i => nomatch i
  role_injective := fun _ _ i => nomatch i

abbrev Expr := Term sig

variable {V : List Kind}

def call (p : Pass) (w : Expr V .witness) : Expr V p.result :=
  Term.apply (signature := sig) (.inr p) (fun | Fin.mk 0 _ => w)

def nil : Expr V ctx :=
  Term.apply (signature := sig) (.inl (.original .contextNil)) (fun i => nomatch i)

def cons (a : Expr V item) (xs : Expr V ctx) : Expr V ctx :=
  Term.apply (signature := sig) (.inl (.original .contextCons)) (fun | Fin.mk 0 _ => a | Fin.mk 1 _ => xs)

def selectHereTerm (selected : Expr V item) (residual : Expr V ctx) :
    Expr V .selection :=
  Term.apply (signature := sig) (.inl .selectHere)
    (fun | Fin.mk 0 _ => selected | Fin.mk 1 _ => residual)

def selectThereTerm (head : Expr V item) (rest : Expr V .selection) :
    Expr V .selection :=
  Term.apply (signature := sig) (.inl .selectThere)
    (fun | Fin.mk 0 _ => head | Fin.mk 1 _ => rest)

def partEmptyTerm : Expr V .partition :=
  Term.apply (signature := sig) (.inl .partEmpty) (fun index => nomatch index)

def partLeftTerm (head : Expr V item) (rest : Expr V .partition) :
    Expr V .partition :=
  Term.apply (signature := sig) (.inl .partLeft)
    (fun | Fin.mk 0 _ => head | Fin.mk 1 _ => rest)

def partRightTerm (head : Expr V item) (rest : Expr V .partition) :
    Expr V .partition :=
  Term.apply (signature := sig) (.inl .partRight)
    (fun | Fin.mk 0 _ => head | Fin.mk 1 _ => rest)

def leaf : Expr V .joins := Term.apply (signature := sig) (.inl .leaf) (fun i => nomatch i)

def branch (s t : Expr V ctx) (a b : Expr V .joins) : Expr V .joins :=
  Term.apply (signature := sig) (.inl .branch) (fun | Fin.mk 0 _ => s | Fin.mk 1 _ => t | Fin.mk 2 _ => a | Fin.mk 3 _ => b)

abbrev field (scope : List Kind) (i : Fin scope.length) : Expr (scope ++ []) scope[i] :=
  .var (Var.inPrefix (V := []) scope i)

def rhs (p : Pass) (c : grammar.ConstructorAt .witness) :
    Expr (grammar.grammar.fields c ++ []) p.result :=
  match c with
  | Subtype.mk .empty _ =>
    match p with
    | .source | .target => nil
    | .actual | .expected => leaf
  | Subtype.mk .keep _ =>
    let a := field [item, .witness] 0
    let w := field [item, .witness] 1
    match p with
    | .source => cons a (call .source w)
    | .target => cons a (call .target w)
    | .actual => call .actual w
    | .expected => call .expected w
  | Subtype.mk .swap _ =>
    let a := field [item, item, .witness] 0
    let b := field [item, item, .witness] 1
    let w := field [item, item, .witness] 2
    match p with
    | .source => cons a (cons b (call .source w))
    | .target => cons b (cons a (call .target w))
    | .actual => call .actual w
    | .expected => call .expected w
  | Subtype.mk .trans _ =>
    let m := field [ctx, .witness, .witness] 0
    let l := field [ctx, .witness, .witness] 1
    let r := field [ctx, .witness, .witness] 2
    match p with
    | .source => call .source l
    | .target => call .target r
    | .actual => branch (call .target l) (call .source r) (call .actual l) (call .actual r)
    | .expected => branch m m (call .expected l) (call .expected r)

def declaration (p : Pass) : FunctionDefinition grammar where
  function := .inr p
  recursiveSort := .witness
  plan := plan p
  equation := fun c => { right := rhs p c }

theorem head_disjoint (p : Pass) : (declaration p).DisjointHead := by
  intro c eq
  cases eq

theorem head_unique {p q : Pass} (h : (declaration p).function = (declaration q).function) :
    p = q := Fn.inr.inj h

def rank : Fn -> Nat
  | .inl _ => 0
  | .project _ => 1
  | .inr .source | .inr .target => 1
  | .inr .actual | .inr .expected => 2
  | .contextAppend | .contextLength => 1
  | .selectionSource | .selectionSelected | .selectionResidual => 1
  | .partitionSource | .partitionLeft | .partitionRight => 1

universe u

abbrev at0 {P : Fin 0 -> Sort u} : forall i, P i := fun i => nomatch i
abbrev at1 {P : Fin 1 -> Sort u} (a : P 0) : forall i, P i
  | Fin.mk 0 _ => a
abbrev at2 {P : Fin 2 -> Sort u} (a : P 0) (b : P 1) : forall i, P i
  | Fin.mk 0 _ => a
  | Fin.mk 1 _ => b
abbrev at4 {P : Fin 4 -> Sort u} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : forall i, P i
  | Fin.mk 0 _ => a
  | Fin.mk 1 _ => b
  | Fin.mk 2 _ => c
  | Fin.mk 3 _ => d

def strict (p : Pass) : (declaration p).StrictDefinition where
  strict := by
    intro c
    cases c with | mk n h =>
    cases n <;> cases h <;> cases p
    all_goals
      repeat' first
        | exact .var _
        | refine .self _ ?_ { index := (1 : Fin 2), sameSort := rfl, term_eq := rfl }
        | refine .self _ ?_ { index := (1 : Fin 3), sameSort := rfl, term_eq := rfl }
        | refine .self _ ?_ { index := (2 : Fin 3), sameSort := rfl, term_eq := rfl }
        | refine .other (by intro h; cases h) _ ?_
        | exact at0
        | refine at1 ?_
        | refine at2 ?_ ?_
        | refine at4 ?_ ?_ ?_ ?_

/-- Every recursive call is on an immediate witness child. Only actual
calls the lower-ranked endpoint passes. No helper inspects a list. -/
def checked (p : Pass) : CheckedDefinition rank (declaration p) where
  strict := strict p
  ordered := by
    intro c
    cases c with | mk n h =>
    cases n <;> cases h <;> cases p
    all_goals
      repeat' first
        | exact .var _
        | refine .self (sort := ctx) _ ?_
        | refine .other (sort := ctx) (by intro h; cases h) (by decide) _ ?_
        | exact at0
        | refine at1 ?_
        | refine at2 ?_ ?_
        | refine at4 ?_ ?_ ?_ ?_

abbrev projectionPlan (p : BranchProjection) :
    ArgumentPlan (signature := sig) (.project p) .joins where
  parameterSorts := []
  recursiveArgument := (0 : Fin 1)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := fun i _ =>
    (by match (i : Fin 1) with | Fin.mk 0 _ => rfl)
  role_sorted := fun _ i => nomatch i
  parameterArgument := fun i => nomatch i
  role_parameter := fun i => nomatch i
  role_injective := fun _ _ i => nomatch i

def projectionCall (p : BranchProjection) (tree : Expr V .joins) :
    Expr V p.result :=
  Term.apply (signature := sig) (.project p) (fun | Fin.mk 0 _ => tree)

def projectionRhs (p : BranchProjection) (c : grammar.ConstructorAt .joins) :
    Expr (grammar.grammar.fields c ++ []) p.result :=
  match c with
  | Subtype.mk .leaf _ =>
      match p with
      | .left | .right => nil
      | .actual | .expected => leaf
  | Subtype.mk .branch _ =>
      match p with
      | .left => field [ctx, ctx, .joins, .joins] 0
      | .right => field [ctx, ctx, .joins, .joins] 1
      | .actual => field [ctx, ctx, .joins, .joins] 2
      | .expected => field [ctx, ctx, .joins, .joins] 3

abbrev projectionDeclaration (p : BranchProjection) : FunctionDefinition grammar where
  function := .project p
  recursiveSort := .joins
  plan := projectionPlan p
  equation := fun c => { right := projectionRhs p c }

theorem projection_head_disjoint (p : BranchProjection) :
    (projectionDeclaration p).DisjointHead := by
  intro c equal
  cases equal

theorem projection_head_unique {p q : BranchProjection}
    (equal : (projectionDeclaration p).function =
      (projectionDeclaration q).function) : p = q :=
  Fn.project.inj equal

def projectionStrict (p : BranchProjection) :
    (projectionDeclaration p).StrictDefinition where
  strict := by
    intro c
    cases c with | mk node result =>
    cases node <;> cases result <;> cases p
    all_goals
      repeat' first
        | exact .var _
        | refine .other (by intro equal; cases equal) _ ?_
        | exact at0
        | refine at1 ?_
        | refine at4 ?_ ?_ ?_ ?_

def projectionChecked (p : BranchProjection) :
    CheckedDefinition rank (projectionDeclaration p) where
  strict := projectionStrict p
  ordered := by
    intro c
    cases c with | mk node result =>
    cases node <;> cases result <;> cases p
    all_goals
      repeat' first
        | exact .var _
        | refine .other (sort := ctx) (by intro equal; cases equal)
            (by decide) _ ?_
        | exact at0
        | refine at1 ?_
        | refine at4 ?_ ?_ ?_ ?_

/-- Open R formula. Its three equalities are ordinary object equalities. -/
def valid (w : Expr V .witness) (xs ys : Expr V ctx) : Form sig V :=
  .conj (.eq (call .source w) xs)
    (.conj (.eq (call .target w) ys) (.eq (call .actual w) (call .expected w)))

def perm (xs ys : Expr V ctx) : Form sig V :=
  .ex .witness (valid (.var (.head _))
    (Term.rename (Ren.weaken .witness) xs)
    (Term.rename (Ren.weaken .witness) ys))

/-- A concrete interpretation of all four passes in the same model.
This verifies their defining bodies directly, independently of derivability. -/
abbrev values : Kind -> Type
  | .data s => carrier s
  | .witness => Witness FormulaCode
  | .selection => SelectionWitness FormulaCode
  | .partition => PartitionWitness FormulaCode
  | .joins => Witness.Joins FormulaCode

private def originalArgs : (sorts : List DataSort) ->
    ((i : Fin (sorts.map Kind.data).length) -> values (sorts.map Kind.data)[i]) ->
    (i : Fin sorts.length) -> carrier sorts[i]
  | [], _, i => nomatch i
  | _ :: _, args, Fin.mk 0 _ => args (Fin.mk 0 (Nat.zero_lt_succ _))
  | _ :: rest, args, Fin.mk (n+1) h =>
    originalArgs rest (fun i => args i.succ) (Fin.mk n (Nat.lt_of_succ_lt_succ h))

def evalSymbol (f : Fn)
    (args : (i : Fin (fields f).length) -> values (fields f)[i]) : values (result f) :=
  match f with
  | .inl (.original s) => interpret s (originalArgs _ args)
  | .inl .empty => Witness.empty
  | .inl .keep => Witness.keep (args 0) (args 1)
  | .inl .swap => Witness.swap (args 0) (args 1) (args 2)
  | .inl .trans => Witness.trans (args 0) (args 1) (args 2)
  | .inl .leaf => Witness.Joins.leaf
  | .inl .branch => Witness.Joins.branch (args 0) (args 1) (args 2) (args 3)
  | .inl .selectHere => SelectionWitness.here (args 0) (args 1)
  | .inl .selectThere => SelectionWitness.there (args 0) (args 1)
  | .inl .partEmpty => PartitionWitness.empty
  | .inl .partLeft => PartitionWitness.placeLeft (args 0) (args 1)
  | .inl .partRight => PartitionWitness.placeRight (args 0) (args 1)
  | .inr .source => Witness.source (args 0)
  | .inr .target => Witness.target (args 0)
  | .inr .actual => Witness.actual (args 0)
  | .inr .expected => Witness.expected (args 0)
  | .project .left =>
      match args 0 with
      | .leaf => interpret .contextNil (fun index => nomatch index)
      | .branch left _right _actual _expected => left
  | .project .right =>
      match args 0 with
      | .leaf => interpret .contextNil (fun index => nomatch index)
      | .branch _left right _actual _expected => right
  | .project .actual =>
      match args 0 with
      | .leaf => Witness.Joins.leaf
      | .branch _left _right actual _expected => actual
  | .project .expected =>
      match args 0 with
      | .leaf => Witness.Joins.leaf
      | .branch _left _right _actual expected => expected
  | .contextAppend => List.append (args 0) (args 1)
  | .contextLength => List.length (args 0)
  | .selectionSource => SelectionWitness.source (args 0)
  | .selectionSelected => SelectionWitness.selected (args 0)
  | .selectionResidual => SelectionWitness.residual (args 0)
  | .partitionSource => PartitionWitness.source (args 0)
  | .partitionLeft => PartitionWitness.left (args 0)
  | .partitionRight => PartitionWitness.right (args 0)

abbrev intended : KripkeModel Kind sig where
  frame := oneWorld
  Carrier := values
  functionInterpretation := evalSymbol
  relationInterpretation := fun r => nomatch r
  relation_monotone := by intro r; cases r

theorem equation_agrees (p : Pass) (c : grammar.ConstructorAt .witness)
    (env : Env intended ((declaration p).fieldScope c)) :
    Form.Forces intended () env ((declaration p).equationBody c) := by
  cases c with
  | mk node result =>
      cases node with
      | empty => cases result; cases p <;> rfl
      | keep => cases result; cases p <;> rfl
      | swap => cases result; cases p <;> rfl
      | trans => cases result; cases p <;> rfl
      | original _ | leaf | branch | selectHere | selectThere |
        partEmpty | partLeft | partRight =>
          cases result

theorem valid_iff_check (env : Env intended V)
    (w : Expr V .witness) (xs ys : Expr V ctx) :
    Form.Forces intended () env (valid w xs ys) <->
      Witness.check (Term.eval env w) (Term.eval env xs) (Term.eval env ys) = true :=
  (Witness.check_iff_matches (Term.eval env w) (Term.eval env xs) (Term.eval env ys)).symm

theorem perm_iff (env : Env intended V) (xs ys : Expr V ctx) :
    Form.Forces intended () env (perm xs ys) <->
      List.Perm (Term.eval env xs) (Term.eval env ys) := by
  rw [Witness.perm_iff_exists_check]
  unfold perm
  change (exists w : Witness FormulaCode,
    Form.Forces intended () (Env.extend (sort := Kind.witness) env w)
      (valid (.var (.head _)) (Term.rename (Ren.weaken .witness) xs)
        (Term.rename (Ren.weaken .witness) ys))) <-> _
  apply exists_congr
  intro w
  rw [valid_iff_check, Term.eval_extend_rename_weaken, Term.eval_extend_rename_weaken]
  exact Iff.rfl

end Logic.Reasoning.Specification.Propositional.PermutationTheory
