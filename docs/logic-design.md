# Logical design

## Reasoning and specification

Gnosis has an intuitionistic [reasoning core](two-level-logic.md)
above its linear specification logic. A specification formula can assert
ownership or define an operational step. A reasoning theorem can quantify
over the contexts and derivations of such assertions. Lean 4 remains the
external metalogic. The checked [context investigation](context-shape.md)
includes a [tensor height bound](two-level-logic.md#first-reference-theorem)
and a logical frame result using a nullary predicate binder.

The [R18 investigation](reasoning-binders.md) checks that context
lifting and trace invariants can use proof schemas in the existing
first-order R extensions. [R19](higher-reasoning.md) now checks a separate
judgment with simply typed syntax, conversion, generic names, simultaneous
least and greatest definitions, and no quantification over R propositions. Generic agreement at fresh names determines a
syntactic function modulo beta and eta. A checked pair of R models
shows why finite support alone cannot justify that conclusion for all
function domains. The first-order R judgment remains unchanged.

Typed scoped data, reasoning propositions and specification resources
now have an ordered nonrecursive declaration checker. Expansion preserves
renaming, captured substitution and model evaluation. It rejects dangling
and later calls and prevents a reasoning proposition from entering a
resource operand. R11 now checks finite generated data and structural
induction in a separate `GeneratedDerives` extension. Its induction rule
is sound only in models satisfying the explicit `DataRealization`
correspondence, so this does not change soundness for arbitrary models of
ordinary R. Renaming, substitution, cut-preserving reduction and a concrete
natural-tree model are checked. R12 now checks total structural definitions
over generated data, their equations, uniqueness, conditional soundness
and cut preservation. It derives append associativity inside R. The
admitted grammar supports one structural recursive function at a time and
helper calls with a decreasing shared rank. The [constructor clash](roadmap-reasoning.md#r12-admit-terminating-definitions)
shows why a terminating body still needs a compatible interpretation.
Arbitrary mutual recursion and
nonstructural recursion remain outside it. [Propositional correspondence](propositional-bridge.md)
now uses finite positive clauses in higher-order R.
For [quantified sequents](indexed-replay.md#full-correspondence),
the higher-order R definition binds the raw proof witness and checks
every inference, including substitutions, history maps and rewriting.
Lean proves both directions against the independent 37-rule judgment.
The supplied signature determines the available declarations. The
decoder and the R checks on already typed evidence remain independent
comparisons. Keep [transferred results and internal proofs](two-level-logic.md#what-we-can-reuse)
distinct. The checked calculi described below remain the reference.

R13 selects finite annotated proof trees for the future propositional
presentation. The checked trial has executable local checks for identity,
exchange and tensor right, explicit finite permutation codes, structural
height, and a separate positive height relation. Accepted trees map to
that relation. The trial does not cover the other propositional rules,
relate the permutation code to list permutation in both directions, or
prove the height relation complete. Those obligations belong to the
later proof-checking design.

R14 separates the binder of R from one encoded binder name in raw data.
Quotation preserves the distinction between a bound occurrence and an
older free occurrence of the same sort, and the checked opening equation
shows that only the bound occurrence is replaced. This is a shallow trial
with no nested encoded binder. Binding uniqueness and freshness against a
shared declaration history are tested in R15.

R15 supplies that shared-history trial. `Substitution.RespectsSupport`
requires a value to be available in the strict prefix before its target
variable. This accepts a later variable denoting an earlier nominal and
rejects an earlier variable denoting a later, fresh one. `BindingContext`
checks each binding and makes keys unique, while split branches retain the
same full history. Selected branch lists may omit a name or key; the
checked statements do not infer global freshness from that absence. This
remains finite trial data and adds no reasoning rule.

R16 checks an ordinary R model. Natural numbers and lists form two sorts
of one signature with their constructors and all checked recursive
operations. The model uses `Nat` and `List Nat`. Evaluation of every
quoted natural number or list returns that input, and evaluation of each
recursive operation agrees with its mathematical interpretation. Four
representative closed computations and ordinary R consistency are
checked. The model is independent of derivability. It does not replace
R12's explicit `EquationRealization` condition. No instance for the
combined model has been checked.

R17 records the full trial review in [reasoning-trial-review.md](reasoning-trial-review.md).
The accepted evidence remains finite, R gains no primitive specification-logic
judgment, and the combined model gives a standard semantic setting for the
data already used. The review selects annotated finite trees as the proof
representation for T01.

T03 now expresses permutation by a witness, two endpoint equalities
and one equality between trees of intermediate comparisons. All four
functions use the existing single-argument structural recursion check.
The [proof record](permutation-evidence.md) distinguishes the exact
model interpretation from the R derivations under explicit equations.
The joint theory now supports induction with all sixteen equations in
one realized model. [T04](roadmap-tensor.md#t04-define-local-proof-checks-and-height)
separately proves the height bounds for identity and tensor right from
actual trees in R. Closed constructor equality and permutation transport
are checked. The complete proof uses one R19 theory. Its clauses pair
resource lists with explicit height expressions. The closed proofs use
induction on a reusable zone of boxed occurrences, including repeats.

In the proposed notation `G ; D |- F`, `G` contains linear occurrences
and `D` contains finitely many reusable assumptions. A tensor split
partitions `G` and shares `D`. Both zones use one ordered nominal history.
Here `;` marks the boundary between zones. In the checked single-context
rules below, `G` and `D` stand for arbitrary premise contexts.
Neither the new notation nor a theorem about encoded proofs adds an
object-level rule for inspecting the current context.

## Settled and checked

Lean is the metalogic. `Formula` is a deeply embedded inductive syntax with
natural-number atom labels. The multiplicatives are `one` (written 1 below),
tensor (`**`) and linear implication (`-o`). The additives are conjunction
(`&`, pronounced "with"), disjunction (`+`, pronounced "plus"), truth (`top`)
and falsity (`zero`). The exponential `!A` marks a reusable assumption.
Lean implication expresses premises in the metatheory.
Object implication has its own constructor and two inference rules.

### Sequents

A judgment `Derives m G C` has one conclusion. A context is a list of formula
occurrences. A comma joins lists, and a displayed formula stands for a singleton
at that position. Exchange allows any list permutation, preserving multiplicity.
There is no implicit weakening or contraction.

Here `G` and `D` are contexts, `[]` is the empty context, and `G |- C` is a
sequent. In Lean, open `Logic.Formula` for the scoped operators. The binary
operators from tightest to loosest are `**`, `&`, `+` and `-o`. Lean's existing
`+` parser associates to the left. The other binary operators associate to the
right. Use `!A` or `bang A` for the exponential. Lean also parses Boolean
negation with `!`, so parenthesize the exponential before an infix operator,
as in `(!A) ** B` or `(!A) :: G`.

```text
Rule       Premises                       Conclusion
Identity   none                           A |- A
Exchange   G |- C and G permutes to D     D |- C
1R         none                           [] |- 1
1L         G |- C                         1, G |- C
Tensor R   G |- A and D |- B              G, D |- A ** B
Tensor L   A, B, G |- C                   A ** B, G |- C
Lolli R    A, G |- B                      G |- A -o B
Lolli L    G |- A and B, D |- C           A -o B, G, D |- C
With R     G |- A and G |- B              G |- A & B
With L1    A, G |- C                      A & B, G |- C
With L2    B, G |- C                      A & B, G |- C
Plus R1    G |- A                         G |- A + B
Plus R2    G |- B                         G |- A + B
Plus L     A, G |- C and B, G |- C        A + B, G |- C
Top R      none                           G |- top
Zero L     none                           zero, G |- C
Promote    G |- A and Reusable G          G |- !A
Derelict   A, G |- C                      !A, G |- C
Weaken     G |- C                         !A, G |- C
Contract   !A, !A, G |- C                 !A, G |- C
Cut        G |- A and A, D |- C           G, D |- C
```

`Provable` uses full mode. `CutFree` uses free mode. Both share the same
inductive definition so their logical rules cannot drift apart. Cut alone
requires evidence that the mode equals `.full`. In free mode this would equate
distinct constructors, a case Lean eliminates by disjointness. The mode stays
fixed in every premise.

With R offers two alternatives using the same G. The consumer chooses one
by With L1 or With L2. For Plus R1 and Plus R2 the producer chooses, so
Plus L must cover both cases with the same remaining G. Thus `A |- A & A`
follows from identity twice, while Tensor R would need a split of the
single occurrence. Top R and Zero L allow arbitrary surrounding resources
only in the displayed positions. There is no Top L or Zero R.

### Reusable assumptions

`Reusable G` means every occurrence in G has the form `!A`. The empty
context qualifies. A single list with explicit structural rules keeps
the existing exchange and splitting rules intact. Dereliction spends
one copy as A. Weakening allows zero uses, and contraction permits
multiple uses. Each rule acts on an outer bang only. For example,
applying dereliction in both premises of Tensor R gives
`!A, !A |- A ** A`. Contracting yields `!A |- A ** A`.

Promotion checks the entire context. If an ordinary p could yield `!p`,
cutting that result against the duplication proof would yield `p |- p ** p`.
The token model refutes this. The regression suite also checks that a
reusable neighbor such as `!one` leaves p subject to linear accounting.

### Algebraic interpretation

`Logic.AlgebraValid G C` quantifies over bounded commutative residuated
lattices with a linear exponential and a valuation of atoms. Tensor combines
values, linear implication is its residual, and the additives are meet and
join. The order compares a context's product with its conclusion. Lean proves
that this validity is equivalent to both `Provable G C` and `CutFree G C`.
The [completeness proof](completeness.md) gives the exact laws and constructs
a single model that refutes every underivable sequent.

### Resource interpretation

A sequent satisfies `Logic.Valid G C` when it holds in every
[resource model](../logic/Logic/Semantics/Resource.lean). A model
specifies a partial commutative monoid, a predicate D of discardable
resources and a predicate for each atom.

`Join x y r` means the composition of x and y is defined and gives r. Two
resources are compatible if some such r exists. The laws require a unique
result when defined, commutativity and `Join unit x r iff r = x`.

Associativity covers definedness. Given `Join x y xy` and `Join xy z r`,
there must be a yz with `Join y z yz` and `Join x yz r`. Commutativity
gives the converse. Merely requiring equal results when both groupings happen
to exist would leave a gap in the proof of Lolli L. That rule must obtain
a defined join of the function resource and its argument from a split that
initially groups the argument with the continuation's resources.

D contains the monoid unit and is closed under defined joins. A predicate
P is stable if adding discardable resources preserves P. More precisely,
given `Join d x r`, D(d) and P(x), we require P(r). Models require this
property for atoms. Lean proves it for all formulas and contexts.

```text
1         D(r)
P ** Q    exists x y, Join x y r and P(x) and Q(y)
P -o Q    forall x s, Join x r s -> P(x) -> Q(s)
P & Q     P(r) and Q(r)
P + Q     P(r) or Q(r)
top       true
zero      false
!P        some persistent predicate Q contained in P holds at r
```

The empty context denotes 1. A nonempty context folds tensor over its
occurrences. A sequent is valid when its context predicate is included in its
conclusion predicate. The residual law says that `P ** Q` is contained in S
exactly when Q is contained in `P -o S`. Associativity, unit and commutativity lift
to the predicate operation, so list concatenation interprets as tensor and
exchange preserves the context predicate. Stable predicates ordered by
inclusion form an [algebra](../logic/Logic/Semantics/ResourceAlgebra.lean).
Lean proves that this construction preserves formula, context and sequent
interpretations. Algebraic soundness therefore implies resource soundness.

For stable P, tensoring with D leaves P unchanged. In one direction,
stability absorbs the discardable part of a split. Conversely, split off
the monoid unit. This proves the unit law even when D contains more than
the empty resource. This gives no general weakening rule for other resources.

### Discarding and repeated use

A predicate Q is persistent when it satisfies all three conditions.

1. Q is stable under discardable extensions.
2. Every resource satisfying Q is discardable.
3. Every resource satisfying Q splits into two parts that each satisfy Q.

The third condition applies again to both parts. A single split into two
resources satisfying P alone would give no guarantee of repeated reuse.
Define `!P` as the union of all persistent predicates contained in P.
Lean proves that this union is persistent and is the greatest such predicate.

Dereliction follows from inclusion in P. Weakening uses discardability
and stability of the remaining context. Contraction splits the reusable
resource while preserving the linear remainder. For promotion, the
empty context D is persistent and tensor preserves persistence. In the
tensor case, split each factor and exchange the middle parts to form
two copies of the whole predicate. Therefore an all-bang context is
persistent. If it entails P, it is contained in `!P` by greatestness.

### Counterexample to unrestricted reuse

In the [two-count model](../logic/Logic/Semantics/Budget.lean),
a resource is a pair of natural numbers (d, s), with componentwise addition.
The first count tracks disposable tokens. The second tracks strict tokens.
A resource is discardable exactly when s = 0. Choose an atom p requiring
at least one disposable token and no strict tokens. Other atoms require
exactly one strict token and allow any disposable surplus.

At (1, 0), both `one` and p hold, so `one & p` holds. A split satisfying
`p ** p` would require at least two disposable tokens. Thus `p ** p` fails.
If `!p` held, persistence would give such a split, so `!p` fails too.
This refutes both sequents for any choice of atomic p.

```text
one & p |- p ** p
one & p |- !p
```

The converse `!A |- one & A` is derivable by weakening and dereliction
followed by With R. The asymmetry is essential to the account of reuse.

### Exact models

Setting D to the singleton containing the unit embeds the original
[exact partial models](../logic/Logic/Semantics/Partial.lean).
Stability then holds for every predicate. Any persistent Q must be
contained in that singleton, and the unit can always split into two units.
Thus `!P` reduces to `r = unit and P(r)` in this subclass. Lean proves
that the embedding preserves every formula, context and sequent.

### Total models and exclusive slots

The original [total model](../logic/Logic/Semantics.lean) embeds by
defining `Join x y r` as `r = x * y`. Every pair composes, so the implication
clause reduces to `forall x, P(x) -> Q(x * r)`. Lean checks agreement for
formulas, contexts and sequent validity. The original soundness theorem
follows from partial soundness through this embedding.

The natural numbers under addition give a model with `unit = 0` and every atom
denoting {1}. At resource 1 the sequent `p |- p ** p` would require 1 = 2,
and `p |- 1` would require 1 = 0. At resource 0, `[] |- p` would require 0 = 1.
These refute unrestricted copying and discarding. The additive interpretations
also distinguish `top`, which holds at every resource, from 1, which holds
only at the unit. The empty context holds at the unit and `zero` holds
nowhere. Soundness therefore rules out `[] |- zero`, even with cut.

In the [slot model](../logic/Logic/Semantics/Slots.lean), resources are
sets of natural-number indices represented by Boolean membership functions.
The unit is the empty set. Composition is disjoint union. Atom i denotes
exactly the singleton containing i. Thus `atom i ** atom j` requires distinct
indices and exactly those two slots. No finiteness condition is imposed.

This gives a checked separation of the model classes. Consider the sequent

```text
p & (p -o zero) |- zero
```

In any total model, a resource r satisfying both alternatives would satisfy
p and admit itself as an extension. The implication would force `zero` at
`r * r`, an impossibility. The premise therefore has no satisfying resource.
In the slot model, take p to mean slot i and r to be its singleton. Then p
holds, but no resource satisfying p can join r. The implication holds
vacuously, and `zero` fails at r. Partial soundness therefore rules out a
derivation, even with cut. This disproves completeness for the total class.
The example uses ordinary atom indices and makes no claim about allocation,
nominal identity or program safety.

### Why the exact subclass alone was insufficient

The [exactness theorems](../logic/Logic/Metatheory/Exactness.lean)
retain the original result for the restricted class. Exact models all
validate `one & p |- !p`. They also validate `one & p |- p ** p` because the
only possible witness for the premise is the unit. Changing the interpretation
of the exponential alone could never refute the second sequent.

An independent proof of underivability uses cut elimination. A cut-free
proof of `one & p |- !p` cannot promote from the given assumption. After
exchanges it must project either `one` or p. In the exact token model,
`one |- !p` fails at zero tokens and `p |- !p` fails at one token. Neither
projection works. The two-count resource model supplies a direct countermodel.

Even with discardable resources, pointwise intersection distributes over
pointwise union. Thus every resource model validates
`p & (q + r) |- (p & q) + (p & r)`. A six-element algebra refutes this
sequent, so algebraic soundness rules out a proof. This establishes
incompleteness of the resource class independently of the behavior of `!`.

### Syntactic cut reduction

For cut-free proofs of `G |- A` and `A, D |- C`, the target is a cut-free
proof of `G, D |- C`. Three structural inductions organize the argument.

1. Induct on A. The smaller cases supply substitution for each immediate
   subformula, for arbitrary contexts and conclusions.
2. Induct on the producer. Identity returns the consumer. Exchange and left
   rules commute with substitution. A right rule supplies a reduction for the
   case where the consumer acts directly on A.
3. Induct on the consumer, allowing its context to be any permutation of
   `A, D`. When a rule splits a context, expose one matching occurrence in one
   premise and cancel it from the permutation. The remainder must still
   permute to D. Equal formulas in different branches cause no loss of copies.

When both rules are principal, 1 cancels directly. For tensor, substitute
the second component and then the first. For implication, cut the argument
into the body and then cut its result into the continuation.

For a principal cut on `A & B`, the projection picks the matching premise
of With R. For `A + B`, the injection picks the matching premise of Plus L.
Each new principal cut uses a strict subformula. There is no pair of
opposing introduction rules for either additive unit. A producer ending
in Zero L or a consumer ending in Top R can close the result directly.

When commuting a cut through With R or Plus L, substitute in both alternatives
and reconstruct the shared context once. The `onLeft` lemma uses a single
permutation for the remaining assumptions so that both branches agree.
Finally, induction on an arbitrary full derivation replaces each cut with
admissibility on its two transformed premises. This proof in `Prop` establishes
existence of cut-free derivations.

### Cutting a promoted proof

If the producer ends in promotion, a single occurrence of `!X` in the
consumer may come from contracting two copies. Cutting them in sequence
would leave the size of the second consumer uncontrolled. Instead
[simultaneous substitution](../logic/Logic/Metatheory/Exponential.lean)
uses a producer `G |- X` with reusable G and transforms a cut-free proof
of `W |- C` into one of `G, strip(X, W) |- C`. Here `strip` removes every
assumption exactly equal to `!X` from W. It never touches G.

- Contraction and weakening of `!X` disappear. Dereliction of `!X` uses
  admissibility on the strictly smaller X and contracts the two copies of G.
- Tensor R and Lolli L combine two transformed premises and contract their
  duplicate producer contexts. Additive branches already share one G.
- Promotion remains legal because filtering and appending reusable
  contexts preserve the side condition. Introduced assumptions needed to
  reconstruct a premise can be restored by weakening if they were removed.

For an ordinary cut with consumer context `!X, D`, weakening restores
exactly the removed copies in D. This preserves the requested end sequent
even when the producer and the remaining consumer contain identical bangs.

The [inversion proofs](../logic/Logic/Metatheory/Additives.lean) use
admissibility to recover both premises of With R by cutting against the two
projections. Dually, cutting the two injections into a proof with a disjunctive
assumption recovers both premises of Plus L.

## Checked list induction

The [list judgment](list-induction.md) implements the restricted positive
predicate ListOf over finite constructor lists.

[Positive declarations](positive-declarations.md) support finite constructor
signatures and mutually recursive predicates on strict children. Semantic
leastness and syntactic cut elimination are checked for arbitrary declarations
in this fragment.

## Checked nominal semantics experiments

The [name context](../logic/Logic/Nominal/Names.lean) has one name sort.
An ordinary variable can take any name. A fresh declaration must avoid every
earlier value. The history is ordered and simultaneous transposition preserves
admissibility. For a name predicate invariant under swaps outside a finite
parameter list, truth at any one name outside that list is equivalent to truth
at cofinitely many names. Cofinite means that one finite list contains every
possible exception.

In the [finite bag model](../logic/Logic/Nominal/Bags.lean) tensor adds
multiplicities. For any history and composite bag, one fresh declaration avoids
the names in both parts of every split. For supported predicate families,
cofinite quantification commutes with tensor in this model. To see the
difficult direction, choose a name outside the parameters, the composite
resource and the finite exception list. Take a split witnessing tensor there.
Both parts omit that name and any other name outside the same resource
support. Transposing the two names therefore preserves the chosen split.
The same split witnesses the branch predicates cofinitely.

The [cancellation model](../logic/Logic/Nominal/Cancellation.lean) also has
finite support and equivariant composition. It combines counts by exclusive-or.
For every name a, two singleton resources carrying a compose to the empty
resource. Yet no fixed resource equals the singleton at cofinitely many names.
Thus a fresh choice before splitting and a choice after fixing a split can
give different answers. This rules out adopting their interchange as a
general law of equivariant partial commutative monoids.

## Checked typed nominal prefixes

The [prefix calculus](nominal-prefix.md) extends the ordered history to
typed first-order terms and proves freshness-preserving substitution. It
adds cofinite generic quantification at the prefix, typed equality with
linear rewriting, and freshness tests. Goal proofs and entailments with a
distinguished prefix assumption have soundness and cut elimination. The
latter preserves the original first-order sequents. Sort-indexed induction
for [mutually recursive datatypes](positive-declarations.md#mutually-recursive-datatypes)
is checked in its own calculus.

## Checked higher-order terms

The [higher-order term library](higher-order-terms.md) implements simple
arrow types, arity-checked type constructors, explicitly instantiated
polymorphic signatures and typed lambda terms. Renaming, capture-avoiding
substitution, beta/eta conversion soundness, beta confluence, strong
normalization and uniqueness of beta-normal forms are checked. A total beta
normalizer preserves interpretation and agrees with completed fuel-limited
runs. A complete beta-equivalence checker uses proved-injective finite
syntax encodings. The [higher-order linear fragment](higher-order-linear.md)
uses these terms modulo beta/eta conversion as atoms under all propositional
connectives. Resource soundness, term substitution and cut elimination are
checked. The [quantified extension](higher-order-quantifiers.md) allows
universal and existential binders over all simple types under every connective,
including bang. Lean checks soundness, cut elimination, consistency and
conservativity over the propositional fragment, without assuming all term
types inhabited. [Indexed algebraic completeness](higher-order-completeness.md)
and a separation from the incomplete resource subclass are also checked.
[Uniform observation templates](observation-substitution.md) replace atoms by
resource formulas under binders and preserve derivations and interpretations.
[Typed predicate templates](predicate-templates.md) now provide general
formula-valued substitution over the combined inductive kernel. The later
quantified core checks actual impredicative predicate quantification using
reducibility candidates. Complete beta/eta term checking now has independent
strong normalization, confluence and exact acceptance/rejection proofs;
see [the term foundation](higher-order-terms.md). The
[typed certificate API](quantified-certificates.md)
now covers every core rule with executable checking, soundness and coverage.
It assumes intrinsically typed inputs. Executable transport preserves legal
histories, acceptance and cut presence across every rule. A bounded reducer
handles sixteen principal cut patterns, including impredicative predicate
instances and exponential weakening/contraction. Occurrence-sensitive
commutations preserve duplicates, cross binders through legal history maps,
and handle generic and pure-theory side contexts. Principal shared-name cuts
now compose selected bodies in one fresh history. Pure-fact substitution
handles finite evidence and rewrite/contradiction prefixes while retaining
producer resources. Success returns accepted cut-free data after checking
cut absence. Producer rewriting now exposes connectives in captured
replacements, transforms pure evidence, crosses binder scopes and expands
identities without cuts.

The [total certificate algorithm](quantified-certificates.md#total-executable-cut-elimination)
uses structural recursion on the input proof. For each cut it interleaves the
existing reduction strategy with a fair search for a checked free certificate.
Mathematical cut admissibility on the two cut-free premises and certificate
coverage justify search termination. This adds no logical rule.

[Innermost proof reduction](quantified-certificates.md#termination-of-innermost-cut-elimination)
allows any cut with two cut-free premises, anywhere in the certificate.
Each step performs the entire single-cut algorithm. Cut count decreases
by exactly one. Every such run terminates, and a separate confluence
proof gives the same final certificate for every order on accepted input.
The original sweep can increase cut count. Its termination without search
and a checked external decoder remain open.

[Eager inversion](quantified-certificates.md#optional-eager-inversion)
is an optional proof ordering discipline. At each sequent, exhaust invertible
logical rules before choosing a formula or using identity. Exchange preserves
the test. Inversion through a specified number of choices is checked.
Ordinary proof checking requires neither this ordering nor a cut-free tree.
Producing an eager proof for every accepted input remains open.

## Checked generic connective fragment

The [generic connective calculus](nominal-connectives.md) permits binders
beneath every first-order connective and arbitrary linear assumptions. It
supports several designated nominal sorts and finite simultaneous opening.
Soundness, cut elimination and first-order conservativity are checked. A
single-assumption candidate is proved too weak to synchronize two generic
resources; the revised rules strictly extend it. They still reject the
reverse tensor interchange in the cancellation model. Pointwise cofinite
resource semantics remains incomplete because of additive distributivity.
The [scoped extension](scoped-nominal-logic.md) now combines these binders
with one shared ordered history, legal substitution maps and freshness
tests at every formula position. Its soundness, cut elimination and
conservativity are checked. The stronger [equational extension](equational-nominal-logic.md) adds
a reusable side theory with proved cut and legal world transport. General
formula-level equality rewriting and freshness-constraint elimination now
have cut-free derivations; soundness, cut elimination and test-free
conservativity are checked. The [combined higher-order nominal calculus](higher-order-nominal-logic.md)
now extends these results to lambda terms and all simple-type quantifiers.
The [combined inductive kernel](combined-inductive-kernel.md) now integrates
typed positive fixed-point formulas and arbitrary invariant induction.

## Research directions

### Internal language and API operational theories

The architectural decision is that Language's operational semantics and
device/API abstract semantics will be defined in the specification logic.
Lean can quantify over their represented runs. This replaces
the earlier proposal for a separate authoritative Language semantics directly
in Lean. Lean remains the metalogic for the calculus, generic interpretation,
adequacy and verification/refinement theorems. Language typing remains
independent of specification ownership; no linear Language type discipline is
implied. See [logical APIs](logical-apis.md) for the complete future design.

The [checked fragment](api-adequacy.md) compiles positive relational
clauses to SL. Finite evaluations interpret all recursive slots together.
The interpreted ground call holds exactly at the resource unit when a
finite evaluation exists. Separate SL atoms carry ownership. The initial
service bundle uses this distinction to keep a compatible frame unchanged
during a trace.

For the stream fragment, [SL expression rules](../libraries/Libraries/Evaluation.lean)
check the order of operands, reply consumption and the return type tag.
The [execution rules](../libraries/Libraries/Execution.lean) check the
control path and every state join. The standalone expression interface
requires a checked table. [Recursive statements](statement-execution.md)
bind this table inside SL and derive each row from lexical and operator
clauses. The service extension checks a transition for every consumed
call. The [transfer instance](statement-execution.md#buffered-transfers)
relates allocation, release, reads, byte access and writes to replacement
of finite linear facts up to permutation. The history fact orders input
and accepted output across handles. A read replaces the visible prefix
even when it transfers no bytes. These positive
definitions use the existing family rules and cut theorem.
[Agreement](stream-copy.md#proof-boundary) covers successful finite
runs in both directions, with a separate expression rejection theorem.
The [joint R proof](stream-copy.md#joint-entry-proof-in-r) has two
existential path witnesses for each admitted session. The session
induction principle is a closed R derivation. The outer universal
entry theorem over arbitrary sessions is still in Lean.

For the [stream program](stream-copy.md), the initial private heap is
empty. Inherited streams are available at startup. Allocation creates a
private buffer. A read establishes its valid prefix and a short write
advances through that prefix. The caller must account for any unsent
suffix and release the allocation even when a later operation fails.
The descriptor trace and memory path use the same call sequence.

In the [planned source format](architecture.md#gnosis-source-files-and-review),
a `.spec` file defines a Logic contract. A `.bind` file selects a Language
signature and identifies how its arguments and outcomes instantiate the
contract. Lean must justify the translation from each well-typed binding
and implementation to the required judgments. Checking a `.proof` file
must establish those exact judgments for the `.impl` body. A proof of a
weaker statement cannot replace a required claim. The binding adds no
Logic axiom or inference rule.

Proposed definitions include typed state and event data and a relation
`Step : State -> Event -> State -> o`. A configuration is conceptually a
multiset of linear facts, represented by assertions such as
`Exec(t, p) ** Cell(a, v) ** Stream(s, h)`. Preserve multiplicity under exchange
and keep the multiset separate from the ordered shared nominal history.
The representation of state data and its correspondence with resource formulas
must be explicit; arbitrary formulas do not silently become term-level states.

`Step` and finite runs should be defined with the existing admissible
definition facilities, including higher-order parameters and checked positive
induction. New API definitions must neither add project axioms nor extend
the trusted inference rules. Current soundness, cut elimination and induction
theorems justify their stated calculus only. They do not yet prove the
operational adequacy of an arbitrary proposed API encoding.

Keep `G |- A`, `P --event--> Q` and implementation refinement distinct.
An operational rule describes a permitted change of state, not an axiom
`P |- Q`. A proof that a run exists is not a proof that every possible run
is safe. Investigate a generic Lean-checked interpretation of internal
language/API theories and a correspondence with a restricted substructural
operational semantics or linear multiset rewriting system. This interpretation
is shared infrastructure, not a requirement to duplicate each device's
abstract semantics externally in Lean.

Required proof obligations include typed/scoped definition admissibility,
operational adequacy, permutation invariance, coherent fresh names,
configuration invariants, and a conditional locality theorem taking
`P --event--> Q` to `P ** R --event--> Q ** R`. The frame must be compatible
with the source and result, outside the operation's conflicting footprint,
and included in freshness conditions. For concurrency, also establish safety
under frames and stability under permitted interference; one possible framed
step is insufficient. No global negative test or shared-state mutation can
be hidden behind an unqualified frame rule.

Submission and completion must have distinct events and resource transfers.
Cancellation is a request until a proved transition acknowledges cessation of
access. Shared-name coherence must extend across agents and pending operations.
Copyable handles can alias a nominal resource without duplicating authority.
Higher-order mutex invariants, fractional permissions and synchronization
protocols need explicit semantic laws and soundness proofs; existing predicate
quantification alone does not establish them.

Safety reasoning must quantify over every modeled scheduler and environmental
choice. Global observable order, including between streams, cannot be erased
merely because resource contexts admit exchange. Finite reachability, temporal
properties and infinite/maximal executions need distinct definitions. Fairness,
deadlock freedom, liveness and termination are separate obligations. No new
coinductive, temporal, ordered or effect-handler connective is adopted by this
proposal.

For any future implementation, prove a refinement statement with initial-state
and representation relations, ownership, events and failures. Finite trace
inclusion transfers appropriate observable safety properties; it need not
preserve progress or termination. New verified drivers should instantiate
generic results and discharge local proofs without changing Logic's kernel.
Runtime conformance assumptions remain explicit hypotheses at the deployment
boundary, never unconditional logical axioms.

The required metatheorems and research questions are listed in
[the API design](logical-apis.md#required-metatheorems-and-acceptance-gates).
The remaining concurrency and refinement work is separate from the
checked sequential API fragment.

### Nominal formulas inside the ordinary connectives

The equational nominal fragment now has a higher-order extension and a
coherent finite-permutation model. Equality transport through all formulas
and contradiction elimination are now checked. Multiple nominal assumptions,
binders inside ordinary first-order formulas, designated nominal sorts and
one shared ordered history across every split are now checked. Legal
history maps and empty-block scope discharge replace arbitrary fresh-name
retraction in cut elimination. The current left rule chooses a name after fixing a
split. The cancellation countermodel rules out silently moving a choice
across a tensor in arbitrary models. The supported nominal-set interpretation
now supplies a coherent finite permutation action. Compare
[Cheney on freshness contexts](https://arxiv.org/abs/1312.4840),
[Gacek, Miller and Nadathur on nominal abstraction](https://arxiv.org/abs/0908.1390)
and [Gabbay on fresh quantification](https://gabbay.org.uk/papers/semooc.pdf#page=11).

### Higher-order terms, equality and definitions

- Formula-level predicate replacement is now checked using explicit typed
  slots, independently of uniform observation replacement. It covers negative
  occurrences, parameterized definitions, scope laws and variance-sensitive
  sequent transport. Actual predicate quantifiers still need new object rules.
  Those impredicative rules can change cut rank and need a separate candidate
  or well-founded reduction argument. Indexed algebraic completeness is
  checked for the current term-quantified calculus. Full-function-space
  resource validity is a proved incomplete subclass, not an alternative
  completeness theorem.
- The [supported higher-order interpretation](nominal-higher-order-model.md)
  now checks all simple arrow types, abstraction, substitution, beta/eta laws,
  resource soundness and coherent finite permutations. Higher-order history
  substitution and freshness are checked with a common finite support for
  signature parameters. Resource predicates have supported quantifiers and
  all linear connectives, including bang. The combined calculus now retains
  the equational equality/freshness cut invariants and simultaneous generic
  blocks, with checked soundness, cut elimination and countermodels.
- [Supported least fixed points](supported-fixed-points.md) now establish
  monotone recursion and positive operators semantically. Typed positive
  [predicate bodies](predicate-induction-foundation.md) now have syntactic
  substitution, cut-free functorial proof transport and sound induction
  obligations. Their finite principal reductions preserve all linear
  assumptions. The combined inductive kernel now checks fold and arbitrary
  invariant induction using continuation candidates, with no finite-exhaustion
  assumption. Nested definitions are closed with respect to their enclosing
  recursive parameter; mutually dependent nesting remains open.

## Positive fixed-point proof kernel

`Logic.Inductive.General` is a separate propositional extension with
positive least-fixed-point formulas, arbitrary invariant induction and a
checked phase-candidate cut theorem. Syntax and derivability, independent
model semantics, continuation semantics and metatheory are separate modules.
It includes native bang and is conservative over the existing propositional
calculus. Its completeness theorem covers admissible Henkin models, with
ordinary complete resource algebras as a concrete subclass. See
[fixed-point cut elimination](fixed-point-cut-elimination.md) for the rules,
proof, dependency bounds and exact restrictions. The
[combined inductive kernel](combined-inductive-kernel.md) now supplies a separate
typed nominal extension with actual rules and its own cut theorem.

## World-indexed induction candidates

`HigherOrder.Nominal.Inductive.Phase` implements continuation closure indexed
by typed arguments and shared legal worlds. Candidate preservation covers
all existing positive-body constructors, with interpretation substitution
and composition laws. A conditional fixed-point candidate theorem exposes
exactly the fold/induction rule evidence needed by a future object binder.
It neither adds those rules to the combined calculus nor assumes its cut
theorem. See [world-indexed candidates](world-indexed-candidates.md) for the
checked claims and remaining integration.

[Structural equality conversion](equality-conversion.md) now transports
arbitrary derivations across same-shape formula equality, including all
ordinary/generic binders and reusable test assumptions. The proof is by
induction on the derivation generalized over legal world maps; it does not
use cut admissibility. Equality-respecting candidate operators commute
with substitution and predicate composition, and their conditional least
candidate theorem is checked. The
[combined inductive kernel](combined-inductive-kernel.md) now adds actual
typed fixed-point formulas, independent soundness, cut elimination and
conservativity. Its candidate proof uses rule constructors directly; the
earlier conditional interface remains available as a separate foundation.


## Combined typed nominal inductive kernel

`HigherOrder.Nominal.Inductive.Kernel` separates mutual formula/body syntax,
explicit rule constructors, independent supported resource semantics,
world-indexed continuation semantics and metatheory. It reuses the existing
typed terms, ordered histories and equational side theory. All current core
rules and positive fixed-point rules share one judgment. Core embedding and
reflection prove conservativity, and the inherited additive-distribution
counterexample rules out completeness for pointwise supported resource models.
See [combined inductive kernel](combined-inductive-kernel.md) for the exact
rules, principal/commuting cut argument, dependency audit and remaining gaps.


## Checked simultaneous definition semantics

The [simultaneous-family extension](simultaneous-definitions.md) now provides
positive heterogeneous equation families, supported least fixed points,
semantic mutual induction and Bekic decomposition. Formula interpretation is
jointly supported in predicate valuations and term arguments, including under
nested fixed points. Kernel-checkable invariant obligations imply semantic
invariants, and each obligation proof admits cut elimination.

The original `Inductive.Kernel` syntax still uses a single recursive predicate
and closed nesting. The subsequent `Inductive.Mutual` calculus below supplies
actual family-call constructors and their complete candidate/cut proof.
Dependent nested capture now has corresponding syntactic proofs for strictly
positive finite block hierarchies in `Mutual.Nested`. Semantic theorems alone
are still not object inference rules.

[Predicate candidates](predicate-candidates.md) now establish candidate
preservation for all template connectives, replacement and variance, and
cut-independent template proof transport. Simultaneous candidate intersections
have fold and invariant continuations, with exact representation criteria.
General unfolding still needs a represented image of the intersection; upper
invariant proofs alone are demonstrably insufficient. Concrete cyclic and
dependent nested examples discharge that condition, without asserting a
general family-call calculus.


## Checked simultaneous object rules

The [simultaneous inductive kernel](mutual-inductive-kernel.md) now implements
heterogeneous typed family calls and simultaneous fold/induction rules.
Every invariant component has a separate formal-world premise, with no
ambient linear assumptions. Full candidate representation and cut elimination
are checked using those actual constructors; resource soundness is independent.
A negative example proves that checking only the selected component's
induction premise would be unsound.

The family intersection gap is resolved relative to this new syntax and its
candidates. Existing single-definition proofs embed with proof mode preserved.
Primitive nested families remain closed, but the
[dependent nesting extension](dependent-nesting.md) now encodes arbitrary
finite strictly positive block hierarchies with outer predicate capture.
Both Bekic directions, nested induction, fold/unfold, exact-context application
and independent resource agreement are checked. The
[template bridge](simultaneous-template-bridge.md) now accepts arbitrary new
formulas in all old template constructors, with substitution, variance and
independent semantic agreement. Compiling general template-family fixed
points, object predicate quantification and generalized completeness remain
open.

The [checked specification compiler](specification-lowering.md) now covers
strictly positive heterogeneous source families, positive supplied predicates,
and a captured local fixed point at the root of a singleton equation, even
when the outer and inner arities differ. Source fold, unfold and induction
are cut-free derived rules, with exact preservation of linear contexts.
Independent supported semantics proves equality of source and target least
fixed points. A checked syntactic obstruction shows that the positive
double-negative template has no literal filling representation in the
current primitive body grammar. This does not preclude an equivalent
indirect encoding. Arbitrarily placed captured binders and non-strict positive
recursive bodies remain outside that direct compiler's checked coverage;
the later passes below extend its nesting coverage.

The subsequent [contextual extraction](contextual-extraction.md) pass now
handles explicitly grouped local definitions referenced anywhere in a
supported equation context. Outer and local signatures may be heterogeneous.
Source induction and semantic least-point agreement hold for whole families,
and equivalent expanded source equations give both cut-free equivalence and
independent semantic equality. This removes the root-placement limitation
for this structured input. The later automatic and recursive passes below
remove its manual-grouping and local-body depth restrictions.

The [automatic pass](automatic-extraction.md) now removes the need to group
local definitions manually in supported equation trees. It proves exact
reconstruction of each source equation, covers the previous direct compiler,
and derives source induction and independent resource meaning for the original
family. Encountered local bodies still use the strict local-body checker.
The [recursive extraction extension](recursive-extraction.md) now resolves
the deeper-capture restriction through typed dependency chains. Every new
local may capture earlier locals and its own recurrence. Syntactic and
semantic leastness are proved separately by induction on the chain; exact
source reconstruction justifies the recursively generated chains. This
covers arbitrary finite depth in the supported strict grammar. Subsequent
positive and quantified calculi supply non-strict recursion and object
predicate binders; combined algebraic completeness remains open.

The [general positive-body calculus](positive-fixed-points.md) now resolves
the primitive non-strict positivity restriction. Recursive patterns have an
explicit polarity index; implication reverses that index in its domain.
Signed proof and semantic transport justify simultaneous induction. Candidate
representation and interpretation soundness prove cut elimination for the
extended judgment independently of resource semantics. Both arbitrary finite
block nesting and exact signed source elaboration are checked. Old strict
proofs embed with unchanged resource meaning. The subsequent quantified core
and deep bridge supply object predicate quantifiers and integration of the
existing compiler outputs. The [direct signed elaborator](signed-source-elaboration.md)
now accepts every existing positive source-template System, including nested
captured non-strict occurrences. Combined algebraic completeness for this quantified encoding is now
[checked](combined-algebraic-completeness.md) in an independent mixed-history
doctrine class. Full conservativity to the primitive positive calculus remains
open. The [conservativity investigation](conservativity.md) includes a checked
cut-free example that leaves the literal translation image at a predicate
instantiation. Its end sequent also has an old proof, so it identifies an
obstacle to direct proof translation without refuting conservativity.

The [predicate-world foundation](predicate-worlds.md) now formalizes a shared
order of term variables, supported predicate values and fresh names. A new
name is fresh for the whole earlier environment; a later predicate may mention
it. Legal environment maps compose, and predicate lifting is checked. Fresh
lifting requires avoiding the replacement map's support, or choosing a common
cofinite set that avoids it. Concrete ownership predicates refute dropping this
condition and freely interchanging predicate universal binding with `nabla`.
Universal and existential predicate semantics satisfy substitution and their
entailment adjunctions. This layer supplies semantic results; object rules
and their candidate cut proof are supplied by the subsequent quantified core.
Syntactic replacement is supplied by the binding layer below.

The subsequent [predicate-binding layer](predicate-binding.md) now implements
deep binder syntax, captured formula-valued replacement and syntactic world
substitution with supported semantic agreement. Literal replacement and world
action composition, closure opening, and term/predicate instantiation equations
are now checked independently of that agreement. These equations supply the
syntactic part of future cut cases; they do not prove derivation substitution
or representation in a predicate candidate model. Fresh lifting has a checked
sufficient signature-support condition: predicate symbols share the declared
finite support of term constants. The bag model satisfies it; a concrete old
supported model with a hidden name in a closed atomic predicate refutes its
automatic availability. This optional interface has not changed the old model
class. The subsequent quantified core discharges its separate proof-theoretic
obligations; its encoded induction extension below supports captured recursive
predicates. The subsequent deep integration now translates every legacy
positive formula and derivation, including simultaneous definitions.

The [quantified development judgment](quantified-core.md) now supplies explicit
predicate rules, mode-preserving derivation substitution and independent
soundness for the propositional/term/predicate core. Its candidate interpretation,
captured replacement, representation, fundamental lemma and general cut theorem
are now checked. Universal predicates range over arbitrary represented,
equality-respecting candidates; instantiation is impredicative. The proof uses only `propext` and
`Quot.sound`, independently of resource semantics and older cut theorems.
Shared generic blocks and history-generated equality/freshness facts are now
included in the same soundness and cut theorems. Their candidate interpretation
retains shared names and source-history admissibility. Remaining fixed leaves
are opaque except units and tests. Assumed fact worlds now have conditional
soundness, cut and transport, with pure-test contraction and promotion checked
in the core. General predicate congruence now has explicit term-instance
certificates, independent soundness and candidate cut elimination, including
under predicate and generic binders. The subsequent
[encoded induction extension](quantified-induction.md) supports typed
signed-positive recursive predicates capturing term and predicate parameters,
including nested outer capture. Constructor introduction, unfolding, invariant
induction and supported semantic leastness are checked in this same core.
The closure obligation is boxed; the represented inductive resource stays
linear. Candidate variance and semantic minimality have separate independence
audits. The derived source rules may use existing core cut. The [finite-family extension](quantified-families.md) now derives simultaneous
rules and supported leastness for heterogeneous blocks. Old signed equations
translate with equal resource meanings. The [deep integration](deep-legacy-embedding.md) now expands their fixed formula leaves,
transports all old positive derivations to cut-free quantified proofs, and
preserves full formula meanings. Existing recursive compiler outputs are also
connected, retaining their earlier strict accepted domain. The separate
[signed source elaborator](signed-source-elaboration.md) now accepts every old
positive template System, with exact body filling, source induction and original
resource-meaning agreement. No primitive inference rule is added. The
[quantified positivity checker](quantified-positivity-checking.md) decides the
core variance criterion exactly, including predicate binders and non-strict
local self-recursion. Its family compiler returns the same established
encoding, with cut-free rules and semantic leastness for returned formulas. See [equality congruence](quantified-equality.md) and
[the quantified nominal/fact increment](quantified-nominal-facts.md).


## Combined algebraic model class

The [combined completeness theorem](combined-algebraic-completeness.md) now
uses linear algebra fibers indexed by mixed histories. Ordinary and predicate
quantifiers are adjoints to their weakening maps; generic discharge obeys
shared lax monoidal laws. Equality constrains all algebraic reindexings under
pure fact prefixes. A canonical quotient model establishes completeness
without assuming soundness or cut elimination. Independent rule-by-rule
algebraic soundness gives equivalence with full derivability; the existing
candidate theorem then gives equivalence with cut-free derivability.

These are generalized algebraic models, not a completeness assertion for the
earlier supported pointwise resource interpretation. Encoded positive family
unfolding and leastness against formula-denoted invariants are checked in each
algebraic model. Arbitrary non-denotable invariants, nominal-set representation
and full conservativity are separate questions.
