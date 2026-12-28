# Milestone 2. Build the reasoning logic

**The R core and the joint T03 theory are checked. The [T04 witness bounds](roadmap-tensor.md#t04-define-local-proof-checks-and-height) are checked.**
The [complete propositional theory](propositional-bridge.md) uses R19
for both closed shared tensor proofs and two-way correspondence.
Use the [working order](roadmap.md#working-order) for the current status.
R01-R09 give a many-sorted first-order intuitionistic logic with
structural rules, simultaneous substitution, cut elimination, independent
Kripke soundness and consistency. R10 checks nonrecursive declarations.
R11 and R12 are separate extensions with conditional soundness. R13-R15
exercise small examples of proof data, binders and history. R16 gives
an ordinary model over a larger vocabulary. R17 is a design review.
[R18](reasoning-binders.md) has checked two proof schemas and a
binding experiment. [R19](higher-reasoning.md) checks higher-order
terms, generic names and mutual induction and coinduction separately.

The completed integration work is recorded [under R16](#r16-prove-the-data-model-is-usable)
and [T03.4](permutation-evidence.md#t034-justify-joint-use-and-inversion).
It uses the operations needed by the tensor proof. The [tensor plan](roadmap-tensor.md)
does not require a general language for recursion over several arguments.

## Target and boundaries

Lean is the metalogic. Call the planned intuitionistic reasoning calculus
R. Call the existing linear specification calculus SL. R hypotheses can
be reused. Inside R, SL formulas and contexts are data. SL inference
rules control resource use.

SL already supports higher-order terms and predicate quantification.
Start R with quantification over many sorts of individuals. A formula
code, list of codes or finite proof tree is an individual. See
[R18](#r18-test-the-limits-of-first-order-reasoning) before adding
higher-order quantification to R.

The first test is a single closed R formula with the following bound
variables. These are sorts in a future R theory, not Lean parameters to
an entire family of closed theorems.

```text
m            : Mode
i j          : Nat
G G1 G2 D    : Context
A B          : Formula

forall m i j G G1 G2 D A B.
  Reusable(D) -> Split(G,G1,G2) ->
  WithinR(m,i,G1,D,A) -> WithinR(m,j,G2,D,B) ->
  WithinR(m,max(i,j) + 2 * length(D) + 2,G,D,tensor(A,B))
```

The [Lean reference](../logic/Logic/Certificate/CutElimination/Height.lean)
proves the SL fact already. No R rule may cite it. The R kernel should
still build if we remove every SL module from its imports.

### Suggested implementation

Use the namespace `Logic.Reasoning` under `logic/Logic/Reasoning/`.
All module and declaration names below are suggestions. Match any
existing work before adding a module. Use the [build loop](roadmap.md#build-and-audit-loop)
at each step. Create files only when they contain checked work.

```text
Syntax -> Renaming -> Substitution
                         |-> Derivation -> Structural -> Cut
                         |-> Model -> Evaluation
                  Derivation + Evaluation -> Soundness -> Consistency
                  checked R + data theory -> represented SL
                  represented SL + Lean SL -> correspondence
```

Try intuitionistic natural deduction with explicitly reusable hypotheses.
Test cut as substitution of derivations into open assumptions. This choice
is provisional. The result concerns elimination of explicit proof
composition in this presentation. It makes no claim about reducing every
introduction followed by elimination, or cut elimination for a separate
sequent calculus. Record a change of presentation and its exact theorem
if the experiment warrants one.

## R01. Give variables and symbols sorts

**Checked.** `Logic.Reasoning.Signature` records distinct function and
relation symbol carriers, injective explicit identities, ordered
argument sorts and function results. `Logic.Reasoning.Var` provides
newest-first `head` and `tail` variables. `Var.identity_apply`,
`Var.weaken_injective`, `Var.weaken_ne_head`, `Var.empty` and
`Var.head_ne_tail` are checked. Regression cases cover duplicate and
mixed sorts, both nullary function symbols of one sort, a function from
`node` to `count`, a binary relation and empty or mismatched scopes.
The dependency audit permits no axioms and rejects every dependency on
the specification logic. The next open task is R02.

First file to try is `logic/Logic/Reasoning/Syntax.lean`. Start with
Lean's prelude. Look at [first-order terms](../logic/Logic/FirstOrder/Term.lean)
for ideas about indexing. That module imports resource semantics, so
avoid importing it into R just for notation.

1. Parameterize syntax by a signature. Give each function symbol a
   finite ordered list of argument sorts and a result sort. Give each
   relation symbol its argument sorts. Give distinct symbols distinct
   identities even at identical types. Support nullary symbols.
2. Take `V` to be a list of sorts with the newest declaration first.
   Define `Var V s` with a head and a tail constructor. Alternatively
   use a bounded index with explicit evidence of the selected sort.
3. Define an identity variable map and weakening into `t :: V`. Prove
   weakening is injective and cannot return the new variable.
4. Test two different positions of the same sort, a mixed pair of sorts,
   and an empty scope. Prove no variable inhabits the empty scope.
   Use typed examples and impossibility proofs for negative cases.

For a head and tail representation, the following are schematic types
and goals. `V` is a list of sorts, `s` and `t` are sorts, and `x` and
`y` have type `Var V s`. The last equation uses weakening by the same
sort, which makes both sides well typed.

```text
head       : Var (s :: V) s
weaken t   : Var V s -> Var (t :: V) s
empty      : Var [] s -> False
injective  : weaken t x = weaken t y -> x = y
distinct   : weaken s x = head -> False
```

One small test signature has sorts `node` and `count`, two distinct
nullary symbols of sort `node`, a function from `node` to `count` and
a binary relation on nodes. Keep this fixture in the tests. The general
declarations work for arbitrary signatures.

**Done** when the import builds and the variable laws, examples and
dependency bounds are checked. This is the first useful handoff point.

## R02. Define terms and reasoning formulas

**Checked.** `Logic.Reasoning.Term` has variable and typed function
application constructors. Function arguments use `Fin` over the
symbol's ordered sort list, so nullary applications use `Fin 0` and
symbol identity remains independent of arity. `Term.var_injective` and
`Term.apply_injective` distinguish constructors on a fixed symbol.
`Logic.Reasoning.Form` has relation application, same-sort equality,
falsehood, conjunction, disjunction, implication and universal and
existential quantification. Its constructors contain only reasoning
data, with no Lean proposition or specification derivation.

Regression cases construct two unequal nullary symbols of one sort, an
injection from `node` to `count`, a binary relation, closed and open
equality, and nested universal and existential binders of one sort.
Mixed-sort equality has no formation rule in the intrinsically typed
constructor. The dependency audit permits only the standard Lean
axioms on the two constructor-injectivity laws and rejects every
dependency on the specification logic. The next open task is R03.

1. Define `Term S V s` using variables and typed applications. One
   representation indexes arguments by `Fin arity` with a sort for
   each position. Keep symbol identity separate from arity.
2. Define `Form S V` with relation application, same-sort equality,
   falsehood, conjunction, disjunction, implication, universal and
   existential quantification. A binder over `s` takes a body in `s :: V`.
3. Keep `V` separate from the reusable assumptions `H : List (Form S V)`.
   An encoded SL context will be a term in R, distinct from both.
4. Construct closed and open formulas, including two nested quantifiers
   of the same sort. Check unequal symbol identities and exclude mixed-sort
   equality. The R syntax contains no constructor taking an arbitrary
   Lean proposition or SL derivation as evidence.

## R03. Rename through binders

**Checked.** `Logic.Reasoning.Ren` gives pointwise identity, composition,
weakening and lifting. The checked laws cover both identity laws,
association, pointwise congruence, lifting of identity and composition,
lifting congruence and the weakening square. No record equality is
assumed. `Term.rename`, `Term.renameArguments`, `Form.rename`,
`Form.renameRelationArguments` and `Form.renameList` cover terms,
function arguments, relation arguments, formulas and reusable assumption
lists. Congruence, identity and composition are checked at every level.

Regression cases swap the two free variables of a formula while an outer
quantifier remains in place, and check that the bound head is unchanged.
They also exercise composition through terms, formulas and lists. The
pointwise map laws are axiom-free. The lifting congruence uses only
`propext`. Syntax-transport laws use the three standard Lean axioms and
no project axiom or specification-logic declaration. The next open task
is R04.

1. Use the convention `Ren V W = forall s, Var V s -> Var W s`.
   Define identity, composition, weakening and lift under a binder.
2. Lift maps the new head to itself and acts on the older variables
   through the tail. Prove lift respects identity and composition
   pointwise first. Prove the square for weakening followed by lifting.
3. Extend to terms, arguments, formulas and lists of hypotheses in
   that order. Prove congruence for pointwise equal maps, identity
   and composition for each. Avoid assuming equality of map records.
4. Test a swap of two equal-sort free variables under a binder. The
   bound head must remain fixed.

## R04. Substitute terms and instantiate binders

**Checked.** `Logic.Reasoning.Sub` defines typed variable-to-term maps,
identity, composition, head replacement and lifting. `Term.subst` and
`Form.subst` implement capture-free substitution through function,
relation, equality, logical connective and quantifier constructors.
The checked transport laws cover congruence, identity and composition
for terms, function arguments, relation arguments, formulas and reusable
hypothesis lists. Both orders of renaming and substitution are proved
at term and formula level. Substitution through a lifted map commutes
with weakening, lift preserves identity and composition pointwise, and
the corresponding term equations follow from those laws.

`Term.openBinder` and `Form.openBinder` replace the outer bound
variable and retain older variables. The checked laws are
`open_var_head`, `open_var_tail`, `open_weaken`, `subst_open`, and the
formula versions of the last two. With newest-first scopes, the earlier
schematic `open(weaken(a), t) = a` has no well-typed reading: a term in
the extended scope cannot be the surrounding-scope argument of open.
The checked inverse law removes a renamed term from an opened body,
and the direct variable laws state exactly where the bound head
and older variables go.

Regression cases substitute a distinct closed term for the older free
variable beneath a universal binder and beneath an existential binder.
The bound head remains unchanged and the substituted term never captures
it. The dependency audit permits only the three standard Lean axioms on
the function-extensionality transport laws and rejects every dependency
on the specification logic. The next open task is R05.

1. Define `Sub V W = forall s, Var V s -> Term S W s` and its lift.
   The new head maps to a variable. Weaken every old image before
   crossing the binder.
2. Prove interaction of renaming with substitution in both orders.
   Use those equations to prove lift of identity, weakening through
   lifted substitution and lift of composition. Compare maps pointwise.
3. Prove the following laws on terms, then formulas, then hypothesis
   lists. Here `sigma` goes from `V` to `W` and `tau` from `W` to `U`.

```text
subst(var, a) = a
subst(tau, subst(sigma, a)) = subst((x => subst(tau, sigma(x))), a)
subst(sigma, open(b,t)) = open(subst(lift(sigma),b), subst(sigma,t))
open(weaken(a), t) = a
```

4. Define `open` by head replacement and identity on the tail.
   Substitute a free variable into `forall y. P(x,y)`. With equal
   sorts, the image of `x` must become the older position, never `y`.
   Repeat under one universal and one existential binder.

**Done** when the binder equations hold for arbitrary substitutions
and nested bodies. If composition stalls, check the map orientation
and prove the weakening square on variables before formula induction.

## R05. Define the actual reasoning judgment

**Checked.** `Logic.Reasoning.Derives` is the actual R judgment.
`RMode` has the separate constructors `.full` and `.free`, and
`FullOnly` admits explicit composition only in `.full`. The constructors
implement reusable-hypothesis use, falsehood elimination, conjunction,
implication, disjunction, universal and existential quantifiers, equality
reflexivity and one-slot equality replacement, and guarded composition.
Quantifier introduction and elimination state their exact context changes.
The derived laws are `Derives.identity`, `openBinder_eq_head`,
`openBinder_eq_tail`, `equality_symm` and `equality_trans`.

| Rule | Hypothesis use | Semantic case | Proof substitution case |
| --- | --- | --- | --- |
| `hyp` | Select a membership witness in `H` | Use the matching satisfied assumption | Return its supplied proof |
| `falseElim` | Preserve `H` in the premise | Exclude a forced falsehood | Rebuild from the substituted premise |
| `conjIntro`, projections | Keep `H` in every premise | Pair and project forcing | Rebuild each premise |
| `impIntro` | Premise has one extra ordinary assumption | Future worlds carry the new assumption | Identity at the head and weaken old providers |
| `impElim` | Both premises keep `H` | Reflexivity applies the implication | Rebuild from both premises |
| `disjIntroLeft`, `disjIntroRight` | Keep `H` | Insert the selected disjunct | Rebuild the premise |
| `disjElim` | Each branch adds its own assumption | Split the forced disjunction | Supply each branch head and weaken old providers |
| `allIntro` | Rename old hypotheses under the new variable | Range over future worlds and values | Rename all providers |
| `allElim` | Keep `H` | Instantiate at the current world | Rebuild using the term |
| `exIntro` | Keep `H` | Supply the evaluated witness | Rebuild using the term |
| `exElim` | Add the body and rename old hypotheses and target | Extend by the witness and rename the target | Identity for the witness and rename old providers |
| `eqRefl` | No hypothesis is needed | Equality is reflexive on values | Rebuild at the same term |
| `eqReplace` | Both premises keep `H` | Rewrite with the opening law | Rebuild with the one-hole formula |
| `comp` | Producer keeps `H`; consumer adds its result | Apply both sound premises | Only full mode reaches this case |

Write down a rule table before adding constructors. A proposed judgment
is `Derives mode V H A`. The signature is implicit. Use an R-specific
mode so R composition cannot enable an SL cut.

1. Start with assumption use by membership, false elimination,
   conjunction introduction and projections, implication introduction
   and elimination. All premises share `H` except an explicitly opened
   assumption. Prove identity and a proof using one hypothesis twice.
2. Add disjunction introductions and elimination by two branches, each
   with its own extra assumption and the same target.
3. Universal introduction moves under a fresh variable and weakens
   all of `H`. Elimination opens the body with a typed term.
4. Existential introduction supplies a witness. Elimination adds a
   fresh variable, assumes the body, weakens the old hypotheses and
   weakens the old target. The witness must not escape.
5. Give equality reflexivity and replacement in a displayed formula
   with one formal slot. Derive symmetry, transitivity and congruence.
   Check that replacement respects binding.
6. Allow explicit proof composition only in full R mode. Check a node
   using composition is unavailable in free R mode. Do not infer that
   its conclusion is unavailable by other rules.

For each rule describe the context change, semantic case and proof
substitution case. No rule should accept a proof of semantic validity.

## R06. Prove the structural operations

**Checked.** `Logic.Reasoning.Structure` defines maps of reusable
hypothesis occurrences. `Derives.transport` preserves every rule.
`Derives.weaken`, `Derives.exchange` and `Derives.contract` give the
structural operations in both modes. `Derives.rename` and `Derives.subst`
transform assumptions and conclusion together, including nested binders.
Supporting laws cover membership of renamed and substituted lists,
opening naturality, lifted weakening, and environment extension at the
head and at old variables. Regressions cover quantifier opening,
substitution under a universal binder, and reusable exchange and
contraction.

1. Transport derivations along inclusion or a map of assumption
   positions. Lift that map when adding an assumption. Under a term
   binder, map the weakened hypotheses and account for the new head.
2. Derive weakening, exchange and contraction for R. Keep both modes.
3. Lift R05 through variable renaming, then arbitrary typed term
   substitution on both assumptions and conclusion. Use R04 for
   quantifier eliminations, existential introduction and equality.
4. Test weakening and replacement under nested quantifiers. Keep
   proof substitution separate from term substitution.

## R07. Prove cut admissibility and elimination

**Checked.** `Logic.Reasoning.Derives.substituteFree` proves simultaneous
proof substitution in free mode for an arbitrary family of providers.
`cutAdmissible` discharges one head assumption. `eliminateCuts` proves
that every full derivation has a free derivation, by induction on the
derivation and substitution at each composition node. `embedFree` embeds
every free derivation into full mode. Regressions cover a hypothesis used
twice and an explicit composition below existential elimination.

Prove simultaneous proof substitution in free mode. The hypotheses
are reusable, so one supplied derivation may discharge several uses.

```text
free(V,H,A)
(for each B in H, free(V,K,B))
---------------------------------
free(V,K,A)
```

1. Induct on the consumer derivation, generalizing the target list `K`.
   At a hypothesis occurrence use its supplied proof directly.
2. For a discharged assumption, supply identity at the new head and
   weaken every other replacement. Do this separately for each case
   branch. For an eigenvariable weaken every replacement in the term
   scope using R06. Existential elimination needs both operations.
3. Rebuild introductions, eliminations and equality from their
   transformed premises. A free derivation has no explicit cut case.
4. Specialize to a single head assumption. Induct on arbitrary full
   derivations. In a composition node eliminate cuts in both subtrees
   and apply the free substitution theorem. Prove embedding back to full.
5. Test a duplicated hypothesis and composition below an existential
   elimination. Audit that neither the proof nor its dependencies use
   soundness, completeness, proof search or SL cut.

## R08. Define independent models

**Checked.** `Logic.Reasoning.KripkeFrame` and `KripkeModel` define
many-sorted constant-domain intuitionistic Kripke models. Sorts have
carriers, functions are rigid and relations are monotone. Equality is
identity of values. `Env.extend`, `Env.rename` and `Env.subst` supply the
environment operations. `Form.Forces` uses future worlds for implication
and universal quantification and a current witness for existential
quantification.

`Form.forces_mono` proves persistence. `Term.eval_rename`,
`Term.eval_subst` and `Term.eval_extend_rename_weaken` prove the term
laws. `Form.forces_rename`, `Form.forces_subst`,
`Form.forces_open` and `Form.forces_extend_rename_weaken` prove the
proposition laws. Regressions include a one-world model and a two-world
model in which a relation first becomes true later. No model field
mentions derivability. This semantics is not a completeness theorem.

Try many-sorted intuitionistic Kripke models with constant domains
for this first soundness test. Record the chosen model class exactly.

1. Give worlds a reflexive, transitive accessibility relation. Interpret
   sorts by carriers, functions rigidly and relations monotonically.
   Interpret equality as identity of same-sort values.
2. Define environments, extension, evaluation and forcing by recursion
   on syntax. Implication must check all future worlds. For universal
   quantification check all future worlds and values. Existential
   quantification supplies a current witness.
3. Prove forcing persists to future worlds. Prove the semantic
   renaming, substitution and opening laws. Check extension at the
   head and at old variables separately.
4. Build a one-world example and a two-world example where a nullary
   predicate first becomes true in the later world. No model field
   mentions derivations. This choice alone gives no completeness theorem.

## R09. Soundness and consistency

**Checked.** `Derives.soundness` holds for every derivation, model,
world and environment: satisfaction of all reusable hypotheses implies
forcing of the conclusion. It covers both modes and composition by
induction on the derivation. It imports no proof-substitution or R cut
theorem. `consistent` uses `unitKripkeModel` to rule out a closed proof
of falsehood in either mode.

The two-world regression model proves that an unconstrained atom need
not satisfy excluded middle at its initial world. `soundness` then rules
out a closed R proof of that excluded-middle formula. This uses the
model argument, not a classical decision procedure in R.

The core checkpoint is machine-checked: the independent model class,
persistence, semantic syntax actions, soundness in both modes, cut
elimination and consistency. The next task is R10. Data induction,
checked definitions, executable proof representations, SL adequacy and
the future tensor theorem remain open.

1. For every model, world and environment, prove satisfaction of all
   hypotheses and an R derivation imply forcing of its goal. Induct on
   the derivation including explicit cut. Keep this proof independent
   of R07.
2. In implication and universal introduction transport the assumptions.
   In existential elimination extend the environment by the witness
   and use independence of the weakened target. Use the opening law
   twice for equality replacement.
3. Derive absence of a closed proof of falsehood in each mode using
   a concrete model. Refute unrestricted excluded middle with R08's
   two worlds and an unconstrained atom. Avoid assuming a classical
   decision procedure inside R.

**Core checkpoint.** Record the exact statement, model restrictions,
cut result and audits. The next steps extend what the theory can define.

## R10. Check declarations by level and dependency

**Checked.** `Logic.Reasoning.Declarations.Syntax` defines finite namespaces
and distinct typed data, reasoning-proposition and resource expressions.
`DataExpr`, `PropositionExpr` and `ResourceExpr` carry their levels in their
types. `TypedValue` retains the boundary for a possible source elaboration;
`asResource` accepts only `.resource`, and
`proposition_is_not_resource` checks rejection of an R proposition used as a
specification operand.

`Declarations.Expansion` replaces calls in dependency order by terms and
formulas already present in the earlier tables. `sequenceFin_extract` and
`sequenceFin_ok` give the small executable families used for simultaneous
type-correct argument collection. Expansion commutes with renaming and
substitution at all three levels: `DataExpr.expand_rename`,
`DataExpr.expand_subst`, `PropositionExpr.expand_rename`,
`PropositionExpr.expand_subst`, `ResourceExpr.expand_rename` and
`ResourceExpr.expand_subst`. The stronger scope statement is typed: an
expansion of an expression in `V` is a primitive formula in the same `V`.
Quantifier cases use existing captured-substitution laws for `Form`.

`Declarations.Semantics` interprets named data functions in any R model.
`DataExpr.TableAgrees` relates a checked expanded table to that interpretation.
`DataExpr.expand_preserves_eval` proves that expansion preserves evaluation
whenever that explicit condition holds. It does not assume derivability,
cut, a specification-logic theorem or a model-existence claim.

`Declarations.Checking` contains one ordered, executable checker for the
three levels. It inserts a body only after expansion succeeds against the
earlier tables. It rejects duplicate names, missing names, names declared
later and direct or indirect recursion. `DeclarationError.blockData`,
`.blockProposition` and `.blockResource` record the level and whether a
missing name occurs in the program. Recursion has no admission rule yet, so
the admissibility obligation is met only by refusing all recursive declarations.
Existing recursive specification definitions remain checked by their own
elaborators and are not translated into R. The separate non-kernel adapter
`Declarations.Specification` exposes that established check unchanged:
`admitsExistingSpecification` is the source positivity test,
`compileExistingSpecification_isSome` preserves its accept/reject result and
`existingSystem_accepted` proves acceptance for an already admitted positive
family. The R declaration kernel does not import the adapter. R11 must
provide a new inductive R grammar and its justification before the recursive
R boundary changes.

Regression cases accept a data definition called beneath a reasoning
quantifier, a proposition definition and a resource definition; they reject
a self-cycle, a dangling name, a duplicate and an R proposition at the
resource boundary. A two-world interpretation checks
`expand_preserves_eval` on a concrete call. The R10 axiom audit covers 13
declarations. All use only `propext`, `Classical.choice` and `Quot.sound`;
none imports a specification-logic declaration. The next task is R11.

1. Follow the [definition boundary](two-level-logic.md#definitions-in-one-specification).
   Work with typed declarations, independent of parsing. Distinguish
   R data functions, R propositions and represented SL definitions.
2. For nonrecursive definitions, expand bodies in dependency order.
   Check result sorts, arguments, free variables, substitution under
   binders and references to earlier definitions. Prove expansion
   preserves scope and evaluation and commutes with substitution.
3. Reject a dangling name, an unadmitted cycle and an R proposition
   used as an SL resource. Require a proved admissibility criterion
   before enabling recursion. Check existing SL definitions through
   their own positivity and scoping conditions.

## R11. Introduce data with justified induction

**Checked.** `Declarations/Data.lean` supplies the finite many-sorted
constructor grammar, generated finite trees, constructor tags, coverage,
disjointness and child injectivity, structural recursion and induction, and
concrete natural-number, mode, formula, formula-list and evidence trees.
`DataInduction.lean` restricts every admitted constructor to an ordinary R
function symbol whose displayed argument list is its recursive field list.
It defines the constructor term, child induction hypothesis, universally
quantified case formula and field quantifiers.

`GeneratedDerives` is a separate extension of R. It embeds ordinary R and
adds one induction node requiring a case for every displayed constructor.
The conclusion is a universal formula; no field variable or case proof
variable can escape. Case formulas quantify their fields and place an
induction hypothesis only for each genuine constructor field. The existing
`V` may contain parameters, including an accumulator. This is an explicit
restriction on the new rule, not a new assumption about ordinary R.

`DataRealization` requires an explicit two-sided carrier correspondence for
every sort and agreement of each constructor interpretation with a finite
tree node. `GeneratedDerives.soundness` uses unrestricted R soundness for
embedded proofs and induction on the realized tree for the new rule. It does
not restrict the old `Derives.soundness` theorem. `GeneratedDerives.transport`,
`eliminateCuts` and `embedFree` handle the new node without changing a
constructor case. `GeneratedExamples` supplies a natural-tree model, proves
soundness in that intended model, proves consistency in both modes, and
constructs an actual R derivation of natural-number reflexivity with both
constructor cases. It also checks a motive that mentions an older parameter
under the induction binder and applies both syntax actions to that proof.

`Form.quantifyFields_rename`, `instantiateUnder_rename`,
`constructorTerm_rename`, `constructorHypothesis_rename` and
`inductionCase_rename` build the renaming law for generated cases.
`Form.quantifyFields_subst`, `instantiateUnder_subst`,
`constructorTerm_subst`, `constructorHypothesis_subst` and
`inductionCase_subst` provide the corresponding substitution law. Together
they prove `GeneratedDerives.rename` and `GeneratedDerives.subst`: both maps
act on reusable assumptions, the conclusion, the motive and every case,
while displayed constructor fields remain quantified. These proofs use no
generated-induction soundness or cut theorem; embedded ordinary proofs use
the already checked R03-R06 renaming and substitution laws.

The boundary is explicit. A signature function is not automatically a
constructor; only functions selected by a `DataDescription` participate.
A field is a displayed data-sort argument, so a function or negative field
outside the grammar is not admitted. The description's injectivity proof
rejects two different constructors that name one R function, and the
induction constructor's type requires a case for every displayed
constructor. The rule transports reusable hypotheses and cuts, and general
renaming and substitution of a generated induction proof are checked.
Ordinary R soundness assumes no data realization. The induction rule
remains in its separate judgment. Distinguish the Lean facts about
constructor equality from inversion principles usable in an R proof.
The latter are still needed for the T03 data.

1. Start with natural numbers, then finite tags such as modes, a
   formula tree, lists of formula codes and finite evidence trees.
   Prefer a small grammar of constructor fields and immediate recursive
   children. Ensure every required sort has an intended carrier.
2. Interpret each admitted data sort as its generated finite trees.
   Prove constructor coverage, injectivity and disjointness. Give
   R proof rules or derived principles with those precise meanings.
3. Prove structural induction for a displayed R formula motive.
   Provide one case per constructor and induction hypotheses only for
   genuine recursive children. Permit parameters and generalization
   over accumulators. Check binder weakening in the motive.
4. Prove soundness by induction on the model's finite data. Extend
   R06 and R07 through each new case. Exhibit the intended model,
   then recover consistency. Reject missing cases, a negative function
   field outside the grammar and a motive referring to an escaped binder.

## R12. Admit terminating definitions

**Checked.** `Declarations/Recursion.lean` defines constructor equations,
argument plans, direct structural children, strict equation bodies and a
shared decreasing rank for helper calls. `CheckedDefinition.no_helper_cycle`
refutes a cycle under one rank. `Declarations/RecursionTheory.lean` gives
equation instances at arbitrary terms and their renaming and substitution laws. `Declarations/RecursionEvaluation.lean`
proves `run_total`, `run_satisfies` and `unique` for every accepted
definition: evaluation is total on the generated finite trees, satisfies
every displayed equation and is unique under those equations.

`Declarations/RecursionDerivation.lean` adds checked equation and
equation-instance evidence to a separate recursive reasoning judgment.
It proves structural transport and cut preservation. `Declarations/RecursionSoundness.lean`
proves `RecursiveDerives.soundness` for models with an explicit
`EquationRealization`; this structure requires agreement with the total
evaluator and assumes no derivability result. The generated-data induction
rule is sound under the same realization. This judgment is indexed by
one definition. A helper rank restricts which calls may appear. It
does not import a helper's proof rules or produce a joint realization.
`Derives.openQuantifiedEquation` now instantiates the universally closed
equation in ordinary R given a derivation of that equation.

**Checked counterexample to unrestricted admission.**
[ConstructorClash.lean](../logic/Logic/Reasoning/Declarations/ConstructorClash.lean)
uses the natural-number grammar. Give `zero` a lower rank than
`successor` and try to define the existing constructor `successor` as
the constant-zero function. All equations are total and have no recursive
calls. `ConstructorClash.terminates` supplies `CheckedDefinition`.
The zero case requires `successor(zero) = zero`. The two sides have
different generated tree tags. `ConstructorClash.no_realization` proves
that such an `EquationRealization` is impossible in any model with a
world. This is a counterexample to inferring model existence from the
structural check. The conditional soundness theorem remains valid.

`FunctionDefinition.DisjointHead` is a separate check for introducing a
fresh definition. `fails_disjoint_head` rules out this example.
`addition_disjoint`, `PermutationTheory.head_disjoint` and `head_unique`
verify the good cases. Use the check in joint admission and also check
uniqueness across declarations. The existing `CheckedDefinition` still
covers termination alone. No soundness theorem may drop its model premise
on the strength of either syntactic check.

`Declarations/RecursionExamples.lean`, `ListRecursionExamples.lean` and
`ListFunctionsExamples.lean` check natural addition, list append,
length and maximum definitions. `addition_zero`, `addition_successor`,
`length_nil`, `length_cons`, `maximum_nil`, `maximum_cons`, `append_nil`
and `append_cons` are concrete evaluator equations. `numberValue` evaluates
generated unary numbers in Lean's natural numbers and `numberLess` compares
those values. This is executable order evidence on generated data, not a
decision procedure for arbitrary R propositions. `appendAssociativity`
proves associativity in `RecursiveDerives`; every constructor case uses
only reasoning rules and the checked equation evidence.

`Declarations/DataEquality.lean` supplies executable structural equality
on generated trees and proves `Tree.equal_iff`, soundness and completeness.
`Declarations/RecursionBoundaries.lean` proves rejection examples for a
missing constructor case, an unchanged recursive input and a helper call
cycle. The accepted grammar admits one structurally recursive function at
a time with decreasing helper calls. It does not admit arbitrary mutual
recursion or nonstructural recursion. The R10 nonrecursive declaration
checker remains separate and unchanged. The principal R12 declarations use
only `propext`, `Classical.choice` and `Quot.sound`; the evaluator audit
also excludes R derivability, cut elimination and the append proof.

1. Check exhaustive, nonoverlapping equations by constructor. For the
   initial grammar allow recursive calls only on strict children of
   one designated argument, with other parameters allowed to change.
2. Define evaluation on the generated carriers. Prove totality,
   the defining equations, uniqueness on those inputs, scope and
   compatibility with substitution. Use a nonrecursive helper to
   combine results when recursion needs several outputs.
3. Justify use of equations inside R by explicit checked evidence.
   Revisit R06-R09 for any primitive rule added. Reject self calls
   on unchanged inputs, cycles through helper definitions and missing
   constructor cases.
4. Demonstrate natural addition, maximum, order, list length and
   append. Define the equality tests needed by the selected code
   grammar and justify their positive and negative results. Avoid a
   decision procedure for arbitrary R propositions.
5. Derive append associativity **inside R**. Its induction case must
   use only R rules and justified equations.

## R13. Test a bounded proof representation

**Checked.** `Logic/Reasoning/BoundedProof.lean` gives a finite fragment
with atom, unit and tensor formulas. `PermCode.run` executes finite codes
made from `nil`, `keep`, `swap` and `trans`. `PermCode.valid_keep_cons`
and `PermCode.valid_swap_cons` check the two step cases. `Tree.check`
validates annotated identity, exchange and tensor-right trees, while
`Tree.check_eq_true_iff` proves exact agreement with the recursive
proposition `Tree.Valid`. `Tree.height` counts only rule nodes.

The positive relation `HeightDerives` independently defines the same
three rules. `Tree.valid_heightDerives` sends every accepted tree to an
exact-height derivation. `Bound` adds an existential accepted tree and a
height limit, and `Bound.heightDerives` sends every bounded proof to a
positive derivation no higher than that bound. A tensor node whose
child context is wrong is rejected. An exchange that drops an occurrence
is also rejected. The executable checker does not depend on the height
relation or on its soundness proof.

The trial selects annotated finite trees for [T01](roadmap-tensor.md#t01-fix-the-interfaces).
Introduction is immediately the tree constructor. Inversion examines
the root constructor and its local validity fields. Structural induction
over the finite tree supplies elimination. The relation remains useful
as an independent comparison target, but using it as the primary kernel
would require separate rules establishing its inductive definitions,
inversion and elimination. Tree data fit the checked R12 structural
definition mechanism, with recursive child checks and a structurally
recursive height. Expressing and proving these clauses inside R, adding
the other 18 propositional rules, relating `PermCode` to list permutation
in both directions, and proving the converse from `HeightDerives` to an
accepted tree remain T02-T06 work. This trial covers three rules only.

Give a finite description of identity, exchange and tensor right.
Try annotated finite proof trees with recursive local checks. Compare
a positive height-indexed relation for those three rules on paper or
with a small derivation. List the extra principles each needs to prove
introduction and inversion. Select one for [T01](roadmap-tensor.md#t01-fix-the-interfaces).
Prefer trees if they support the internal proof directly. A relation
needs its own justification for definition, inversion and induction.
Neither trial establishes agreement for the entire propositional logic.

## R14. Try a typed binder

**Checked.** `Logic/Reasoning/ScopedBinderTrial.lean` gives raw terms with
free positions, named encoded binders and function applications, plus raw
relations and a shallow trial formula with one relation or one quantified
relation. `quoteVar` and `quoteTerm` quote typed R syntax. The theorem
`quoteTerm_open_head` proves that opening the one encoded binder commutes
with quotation, and `quote_open` lifts that equation to relation arguments.
The concrete tests use an application as the argument of an outer binder
and a binary relation containing both a bound and a free occurrence of the
same sort. `quoted_occurrences_distinct` proves that quotation keeps them
different. `opening_instantiates_bound_occurrence` replaces only the bound
position by the quoted application, `opening_retains_free_occurrence`
leaves the older free position unchanged, and `opened_occurrences_distinct`
proves that they remain different.

This is a shallow trial. An encoded body contains no nested encoded binder,
and higher-order substitution or general capture-free quotation is not
claimed. The R formula binder and the encoded binder name are separate
objects. The next task tests binding uniqueness and a shared declaration
history before choosing any new R rule.

Encode a variable, application and one quantified body as data.
Check a free occurrence and a bound occurrence of the same sort
remain distinct after quotation and opening. Prove the equation
`quote(open(body,t)) = openCode(quote(body),quote(t))` on the trial
grammar. Distinguish the binder of R from the encoded binder of SL.

Before R15 compare [Gray and Nadathur, Section 2](https://arxiv.org/pdf/2407.06625#page=2).
Use a small list of bindings `bind(x,t)` as the test case. Encode
variables as scoped data. Give a list predicate requiring each key to
name an in-scope declaration and be absent from the tail. Show that
looking up one key cannot yield two distinct types. Test two distinct
variables of the same type. Keep this trial separate from the general
multiset proof in [T10b](roadmap-tensor.md#t10b-test-a-binding-invariant).

## R15. Try a shared nominal history

**Checked.** `Logic/Reasoning/ScopeHistoryTrial.lean` defines one ordered
history of ordinary-variable and nominal declarations. `Occurs` is an
explicit recursive membership predicate for data lists. `Substitution`
identifies the target declaration by position and requires its replacement
to be available in the strict prefix before that position.
`Binding.Scoped` requires the key's ordinary declaration and an earlier
nominal declaration. `BindingContext` checks every entry against the same
history and requires each key to be absent from the tail.

The concrete history contains `x`, the nominal `n`, and two later ordinary
variables `y` and `z`. `later_reference_respects_support` accepts `y -> n`.
`earlier_reference_value_unavailable` exhibits the exact failed premise for
`x -> n`: a nominal declaration is not available in the empty prefix before
`x`. `earlier_reference_rejected` therefore rejects that substitution.

`Split.left_history` proves that any split's branches use the same full
history. Concrete `sharedReferenceSplit` and `localAbsenceSplit` checks
cover two later variables that denote the same earlier name and a selected
binding list that omits that name. `BindingContext.lookup_unique` and
`lookup_sort_unique` prove that one checked key cannot return two distinct
bindings or sorts. `distinct_keys_same_sort_and_name` checks two distinct
variables of the same sort with the same denoted name. The theorem
`pair_branches_refer_to_same_earlier_name` checks the shared earlier name,
while `name_absent_in_one_selection` checks that one selected list may omit
it. `local_key_absence_is_not_global_declaration_absence` and
`local_lookup_does_not_prove_global_freshness` record the two invalid
inferences from a local lookup to a global declaration claim. `FreshNominal`
is prefix freshness of one nominal declaration, not a global uniqueness or
permission claim.

These are finite data and scope facts in Lean. They add no inference rule
to R, do not establish a partition correspondence for multisets and do not
establish the general translation required by T10b. The next task builds
the concrete model for the declarations used in these trials.

Encode a declaration history with an ordinary variable, a fresh name
and a later ordinary variable. Verify both branches of a split use
the same history. Test a legal later reference to the earlier name.
Reject a substitution that makes the earlier variable use that later
fresh name. Exhibit the precise scope or support premise that fails.
Now repeat R14's binding example at that fixed history. Distinguish
freshness of a declaration from absence of its key in a selected
sublist. A name absent from one branch may occur in the other.
Check a pair of branches that refer to the same earlier name.
Reject a claim of global freshness based only on a local lookup.
Prove these scope facts using the chosen data representation before
considering a new reasoning rule. Leave the general translation of
shared blocks to [Q06](roadmap-quantified.md#q06-add-shared-generic-blocks).

## R16. Prove the data model is usable

**Ordinary R trial checked.** `Logic/Reasoning/UnifiedDataModel.lean` defines a two-sort
signature containing natural-number and list constructors, addition,
append, length, maximum-combination and maximum. `carrier` is `Nat` for
numbers and `List Nat` for lists. `model` interprets every symbol on those
carriers, with `maximumValues` supplying the recursive list maximum.
`emptyEnvironment` is the empty closed-term environment.

`quoteNumber` and `quoteList` turn arbitrary mathematical inputs into
closed typed R terms. `eval_quoteNumber` and `eval_quoteList` prove exact
evaluation agreement for arbitrary inputs. The conjunction
`evaluation_agrees_with_recursive_interpretation` proves the equations for
addition, append, length and maximum on all quoted inputs.
`closed_two_plus_three` and `closed_append_length_maximum` check four
representative closed computations. `consistent` rules out a derivation
of false in either mode of ordinary R in this extended signature by
ordinary soundness. Evaluation and representative checks do not depend on
derivability or a logical metatheorem.

**Joint R12 integration checked for T03.4.** `Declarations/JointRecursion.lean`
defines a finite `DefinitionFamily` indexed by `Fin size`. It requires
one checked rank, distinct function symbols, `DisjointHead` for every
member and one shared `DataRealization` for every supplied
`EquationRealization`. `JointDerives` adds all family equations and
generated induction to the ordinary R rules. Its proof operations,
independent soundness, free proof substitution, cut elimination and
conditional consistency are checked. `PermutationJoint` packages eight
definitions with `permutationJoint`. `ContextJoint` adds append and
length and packages ten definitions with `contextJoint`. The context
realizations agree with `treeData`, and the context induction, common
prefix, common suffix and rotation proofs use the one joint judgment.

This integration is finite and exact. `DefinitionFamily.Index` is the
finite type `Fin family.size`. It does not add arbitrary inductive
relations. `EvidenceFormulas`, `EvidenceJoint`, `EvidenceLaws` and
`EvidenceSelection` extend the family to 16 checks. Exact selection and
ordered partitions are formulas over generated evidence and checked
projection functions. Their R laws are checked without importing the
old Lean `Selection` results. Do not infer relation closure or choice
from the joint function family beyond these proved formulas.

1. List the symbols, constructors and checked definitions needed together.
   Require `DisjointHead` and distinct heads across definitions. Check one rank
   and record the interpretation of every lower-ranked helper. Admission
   of one body alone cannot establish consistency of their union.
2. Supply the same `DataRealization` for all functions used with R12 in
   this model. Its `carrierEquiv` and constructor law connect mathematical
   values to generated trees. For each `EquationRealization.call_agrees`,
   prove agreement with `definition.run` on arbitrary arguments. Start
   with the two endpoint functions and then the two comparison trees.
   Direct truth of the displayed equations is already checked in the
   permutation model. Use it to guide this proof.
3. Specify how evidence from different checked declarations can occur in
   a single R proof with induction. Verify soundness independently of cut,
   structural transport, cut elimination and consistency for that exact
   interface. Require a test combining a lower-ranked function with a
   caller. Reject conflicting equations for the same function.

## R17. Review the evidence before scaling

**Design choice recorded.** [The trial review](reasoning-trial-review.md) records the
smallest successful grammars, every added rule, rejected alternatives,
finite-evidence facts, enforced independence bounds and the existing
standard models. It confirms that R has no primitive specification-logic
judgment and selects finite annotated trees for T01. T01 fixes the three
product boundaries, and T02 supplies the typed propositional data with
checked quotation and evaluation. See the [current permutation proofs](permutation-evidence.md).

Record the smallest successful grammar, all new inference rules, their
dependency audits and failures of the alternatives. Confirm that
proof evidence can be finite, that R does not contain a primitive
SL judgment. Give the exact signature and judgment of each model result.
If a test fails, isolate the exact missing principle and prove it or
revise the representation. Do not add an axiom for the desired result.

## R18. Test the limits of first-order reasoning

**Investigation complete for the two targeted uses.** Read
[the results and adoption tests](reasoning-binders.md). The context
and finite-trace tests both produce closed R proofs from supplied R
formulas. Neither requires a primitive predicate quantifier. The
concrete reusable and unique-binding clients of T10 are still open.

A separate Lean experiment validates generic equality of typed function
syntax modulo beta and eta. It refutes the analogous principle for
arbitrary finitely supported functions. For raw terms, abstraction
commutes with every instance of a substitution exactly when its images
avoid the name. The semantic fixed-point
experiment does not authorize new definition rules.

**Next decision at Q01.** Compare the first-order encoding with an
R19 typed binder judgment. Require a nested capture example, one
shared block across both branches, and an independently checked failure
case. Complete the adoption tests before replacing the reference route.

Use these criteria when a new invariant exceeds the tested cases.

- Quantification over a term of sort `Formula` ranges over syntax.
  Quantification inside a represented SL predicate binder belongs to SL.
  Neither supplies quantification over arbitrary semantic properties in R.
- Use R14-R15 and [T10a](roadmap-tensor.md#t10a-lift-a-context-predicate)
  as a test. Can the first-order theory prove the required instance
  for a particular binding predicate? Can a tactic generate a checked
  proof for each supported predicate? A successful generator still
  leaves open a single R theorem quantifying over all properties.
  Record which test needs stronger binding operations and which needs
  predicate quantification. These are different design questions.
- Try a theorem uniform in a state invariant. Distinguish a schema
  parameterized by an R formula, quantification over encoded invariant
  syntax with a justified interpretation, and a single R theorem
  `forall I : State -> prop. ...`. State which one the caller needs.
- If the actual obligation needs the last form, specify its domain,
  substitution, binding and proof rules. Prove the extended R metatheory
  and checker obligations before claiming support. Use the project's
  candidate discipline for any impredicative extension. Keep the
  first-order fragment and all successful tests available.

## R19. Check higher-order R and simultaneous definitions

**Checked in a separate judgment.** See [higher-order reasoning](higher-reasoning.md)
for the exact grammar, model class, cut argument, proof format and example.
Both least and greatest blocks allow mutually recursive calls between
predicates on different types. The checker requires every invariant.
The two-predicate regression proves different results for the two choices.
The one-fresh-name theorem for supported models covers all formulas and
finite lists, including both choices of simultaneous fixed point.

1. Preserve the first-order generated-data development used in T03-T14.
2. Justify any combined data and parameter model. Recheck support, raising
   and shared histories on the Q01 cases before adopting new binder rules.
3. Prove transfer and conservativity for the selected common fragment.
   Replay the resulting proofs with the exact rules used by the theorem.
4. Establish two-way SL correspondence independently. Higher-order terms
   in R do not give an interpretation of SL proof trees on their own.
