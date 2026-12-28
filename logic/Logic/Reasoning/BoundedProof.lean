/-! A bounded proof-representation experiment for identity, exchange and
tensor right. The trial uses one finite, explicitly annotated tree. Its
local Boolean checker and height function are separate. An independent
positive height relation describes the same three rules. -/

namespace Logic.Reasoning.BoundedProof

/-- The two proof modes used by the reasoning logic. -/
inductive Mode where
  | full
  | free
  deriving DecidableEq

/-- The small propositional fragment used by this experiment. -/
inductive Formula where
  | atom (label : Nat)
  | one
  | tensor (left right : Formula)
  deriving DecidableEq

/-- A finite code for identity, adjacent swaps and composition. A `keep`
node retains a chosen head. A `swap` node exchanges two chosen heads.
`trans` composes two codes on their literal intermediate list. -/
inductive PermCode (Item : Type) where
  | nil
  | keep (head : Item) (rest : PermCode Item)
  | swap (first second : Item) (rest : PermCode Item)
  | trans (first second : PermCode Item)

namespace PermCode

/-- Execute a finite permutation code on a displayed list. A mismatch is
rejected rather than silently ignored. -/
def run {Item : Type} [DecidableEq Item] :
    PermCode Item -> List Item -> Option (List Item)
  | .nil, [] => some []
  | .nil, _ :: _ => none
  | .keep head rest, current :: remaining =>
      if current = head then
        match run rest remaining with
        | none => none
        | some result => some (head :: result)
      else
        none
  | .keep _ _, [] => none
  | .swap first second rest, current :: next :: remaining =>
      if current = first then
        if next = second then
          match run rest remaining with
          | none => none
          | some result => some (second :: first :: result)
        else
          none
      else
        none
  | .swap _ _ _, [] => none
  | .swap _ _ _, _ :: [] => none
  | .trans first second, input =>
      match run first input with
      | none => none
      | some middle => run second middle

/-- Local check that a permutation code sends its source to its target. -/
def valid {Item : Type} [DecidableEq Item]
    (code : PermCode Item) (source target : List Item) : Bool :=
  decide (run code source = some target)

theorem valid_keep_cons {Item : Type} [DecidableEq Item]
    (head : Item) (rest : PermCode Item)
    (source target : List Item) :
    valid (.keep head rest) (head :: source) (head :: target) =
      valid rest source target := by
  unfold valid
  simp only [run]
  cases run rest source with
  | none => simp
  | some result => simp

theorem valid_swap_cons {Item : Type} [DecidableEq Item]
    (first second : Item) (rest : PermCode Item)
    (source target : List Item) :
    valid (.swap first second rest) (first :: second :: source)
        (second :: first :: target) =
      valid rest source target := by
  unfold valid
  simp only [run]
  cases run rest source with
  | none => simp
  | some result => simp

end PermCode

/-- An explicit sequent claim. The mode is recorded at every node. -/
structure Claim where
  mode : Mode
  context : List Formula
  conclusion : Formula
  deriving DecidableEq

/-- Construct a claim without relying on anonymous record notation. -/
def claimOf (mode : Mode) (context : List Formula)
    (conclusion : Formula) : Claim :=
  { mode := mode, context := context, conclusion := conclusion }

/-- Annotated proof trees for the three trial rules. The exchange node
carries a finite permutation code. -/
inductive Tree where
  | identity (claim : Claim)
  | exchange (claim : Claim) (child : Tree) (permutation : PermCode Formula)
  | tensorRight (claim : Claim) (left right : Tree)

namespace Tree

/-- The sequent claimed at the root. -/
def claim : Tree -> Claim
  | .identity root => root
  | .exchange root _ _ => root
  | .tensorRight root _ _ => root

/-- Proof height. Side data does not contribute to this number. -/
def height : Tree -> Nat
  | .identity _ => 1
  | .exchange _ child _ => child.height + 1
  | .tensorRight _ left right => max left.height right.height + 1

/-- Recursive local validity. Child claims must equal the claims demanded
by the parent rule. -/
def Valid : Tree -> Prop
  | .identity root => root.context = [root.conclusion]
  | .exchange root child code =>
      root.mode = child.claim.mode /\
      root.conclusion = child.claim.conclusion /\
      code.valid child.claim.context root.context = true /\
      child.Valid
  | .tensorRight root left right =>
      root.mode = left.claim.mode /\
      root.mode = right.claim.mode /\
      root.conclusion =
        .tensor left.claim.conclusion right.claim.conclusion /\
      root.context = left.claim.context ++ right.claim.context /\
      left.Valid /\
      right.Valid

/-- Executable local checker with the same clauses as `Valid`. -/
def check : Tree -> Bool
  | .identity root => decide (root.context = [root.conclusion])
  | .exchange root child code =>
      decide (root.mode = child.claim.mode) &&
      decide (root.conclusion = child.claim.conclusion) &&
      code.valid child.claim.context root.context &&
      child.check
  | .tensorRight root left right =>
      decide (root.mode = left.claim.mode) &&
      decide (root.mode = right.claim.mode) &&
      decide (root.conclusion =
        .tensor left.claim.conclusion right.claim.conclusion) &&
      decide (root.context = left.claim.context ++ right.claim.context) &&
      left.check &&
      right.check

theorem check_eq_true_iff (tree : Tree) : tree.check = true <-> tree.Valid := by
  induction tree with
  | identity root =>
      simp [check, Valid]
  | exchange root child code induction =>
      simp [check, Valid, induction, and_assoc]
  | tensorRight root left right leftInduction rightInduction =>
      simp [check, Valid, leftInduction, rightInduction, and_assoc]

end Tree

/-- An independent positive height-indexed relation for the same three
rules. Its clauses mention no tree checker. -/
inductive HeightDerives :
    Mode -> Nat -> List Formula -> Formula -> Prop where
  | identity (mode : Mode) (formula : Formula) :
      HeightDerives mode 1 [formula] formula
  | exchange {mode : Mode} {height : Nat}
      {source target : List Formula} {conclusion : Formula}
      (premise : HeightDerives mode height source conclusion)
      (code : PermCode Formula)
      (valid : code.valid source target = true) :
      HeightDerives mode (height + 1) target conclusion
  | tensorRight {mode : Mode} {leftHeight rightHeight : Nat}
      {leftContext rightContext : List Formula}
      {leftFormula rightFormula : Formula}
      (left : HeightDerives mode leftHeight leftContext leftFormula)
      (right : HeightDerives mode rightHeight rightContext rightFormula) :
      HeightDerives mode (max leftHeight rightHeight + 1)
        (leftContext ++ rightContext) (.tensor leftFormula rightFormula)

namespace Tree

/-- Every accepted tree has an exact derivation in the independent
height relation. -/
theorem valid_heightDerives (tree : Tree) (valid : tree.Valid) :
    HeightDerives tree.claim.mode tree.height
      tree.claim.context tree.claim.conclusion := by
  induction tree with
  | identity root =>
      change HeightDerives root.mode 1 root.context root.conclusion
      have contextEq := valid
      simp only [Valid] at contextEq
      rw [contextEq]
      exact HeightDerives.identity root.mode root.conclusion
  | exchange root child code induction =>
      change HeightDerives root.mode (child.height + 1)
        root.context root.conclusion
      have modeEq := valid.1
      have conclusionEq := valid.2.1
      have permutationValid := valid.2.2.1
      have childValid := valid.2.2.2
      have premise := induction childValid
      rw [modeEq, conclusionEq]
      exact HeightDerives.exchange premise code permutationValid
  | tensorRight root left right leftInduction rightInduction =>
      change HeightDerives root.mode
        (max left.height right.height + 1)
        root.context root.conclusion
      have rootMode := valid.1
      have rightMode := valid.2.1
      have conclusionEq := valid.2.2.1
      have contextEq := valid.2.2.2.1
      have leftValid := valid.2.2.2.2.1
      have rightValid := valid.2.2.2.2.2
      have leftProof := leftInduction leftValid
      have rightProof := rightInduction rightValid
      rw [<- rightMode, rootMode] at rightProof
      rw [rootMode, conclusionEq, contextEq]
      exact HeightDerives.tensorRight leftProof rightProof

end Tree

/-- A proof exists at or below a displayed height bound. -/
def Bound (mode : Mode) (bound : Nat)
    (context : List Formula) (conclusion : Formula) : Prop :=
  exists tree : Tree,
    tree.Valid /\
    tree.claim.mode = mode /\
    tree.claim.context = context /\
    tree.claim.conclusion = conclusion /\
    tree.height <= bound

/-- An accepted tree supplies its own exact height bound. -/
theorem Tree.accepted_bound (tree : Tree) (valid : tree.Valid) :
    Bound tree.claim.mode tree.height
      tree.claim.context tree.claim.conclusion :=
  Exists.intro tree
    (And.intro valid
      (And.intro rfl
        (And.intro rfl
          (And.intro rfl (Nat.le_refl tree.height)))))

/-- Every bounded tree supplies a positive height derivation no higher
than the bound. -/
theorem Bound.heightDerives
    {mode : Mode} {bound : Nat}
    {context : List Formula} {conclusion : Formula}
    (boundProof : Bound mode bound context conclusion) :
    exists height : Nat,
      HeightDerives mode height context conclusion /\ height <= bound := by
  cases boundProof with
  | intro tree data =>
      have treeValid := data.1
      have sameMode := data.2.1
      have sameContext := data.2.2.1
      have sameConclusion := data.2.2.2.1
      have heightBound := data.2.2.2.2
      have exact := tree.valid_heightDerives treeValid
      rw [sameMode, sameContext, sameConclusion] at exact
      exact Exists.intro tree.height (And.intro exact heightBound)

/-- The two-zone specialization used by the planned tensor theorem. The
trial does not yet classify reusable assumptions. -/
def Within (mode : Mode) (bound : Nat)
    (linear reusable : List Formula) (conclusion : Formula) : Prop :=
  Bound mode bound (linear ++ reusable) conclusion

/-- Concrete formula used by the checks. -/
def p : Formula := .atom 0

/-- Concrete formula used by the checks. -/
def q : Formula := .atom 1

/-- Identity accepts its displayed singleton claim. -/
def identityTree : Tree :=
  .identity { mode := .free, context := [p], conclusion := p }

theorem identityTree_valid : identityTree.check = true := rfl

/-- Tensor right accepts two valid children and concatenates their exact
contexts. -/
def tensorTree : Tree :=
  .tensorRight
    { mode := .free, context := [p, q], conclusion := .tensor p q }
    (.identity { mode := .free, context := [p], conclusion := p })
    (.identity { mode := .free, context := [q], conclusion := q })

theorem tensorTree_valid : tensorTree.check = true := rfl

/-- Exchange accepts an explicit adjacent swap. -/
def exchangeTree : Tree :=
  .exchange
    { mode := .free, context := [q, p], conclusion := .tensor p q }
    tensorTree (.swap p q .nil)

theorem exchangeTree_valid : exchangeTree.check = true := by decide

/-- A child with the wrong context cannot hide behind a correct tensor
claim. -/
def invalidTensorTree : Tree :=
  .tensorRight
    { mode := .free, context := [p], conclusion := .tensor p q }
    (.identity { mode := .free, context := [p], conclusion := p })
    (.identity { mode := .free, context := [q], conclusion := q })

theorem invalidTensorTree_rejected : invalidTensorTree.check = false := rfl

/-- Exchange cannot drop an occurrence from the source context. -/
theorem dropped_occurrence_rejected :
    (.exchange
      { mode := .free, context := [p], conclusion := p }
      identityTree .nil : Tree).check = false := rfl

/-- The positive height relation exposes acceptance as an exact height. -/
theorem exchangeTree_height :
    HeightDerives .free 3 [q, p] (.tensor p q) :=
  exchangeTree.valid_heightDerives
    (exchangeTree.check_eq_true_iff.mp exchangeTree_valid)

/-- A concrete bound also expresses the identity introduction. -/
theorem identity_bound : Bound .free 1 [p] p :=
  Exists.intro identityTree
    (And.intro (identityTree.check_eq_true_iff.mp identityTree_valid)
      (And.intro rfl (And.intro rfl (And.intro rfl (Nat.le_refl 1)))))

end Logic.Reasoning.BoundedProof
