# Captured local definitions inside specification contexts

The later [recursive extraction pass](recursive-extraction.md) builds on this
work to handle captured local dependencies at arbitrary finite depth directly
from source equations. This page describes the earlier independent-local
structured API.

`Mutual.Lowering.Extraction` extends the checked specification compiler from
a local binder at an equation's root to a finite group of local definitions
referenced inside supported formula contexts. It supports heterogeneous
outer and local signatures, multiple outer equations, repeated local
references, and ordinary and nominal binders around those references.

The source is explicit typed Lean data. It separates equation contexts from
their local definitions; this pass does not parse text or automatically
discover every binder in an arbitrary template tree.

The subsequent [automatic pass](automatic-extraction.md) now constructs this
structured source from supported equation trees and proves exact source
reconstruction. It still rejects deeper captures that fail the existing
local-body checker. The structured API described here remains independently
usable.

## Source and target

`Specification S N P Q` contains:

- `context i`, an equation context for each outer predicate in `P`, with
  typed holes for the outer predicates and the local definitions in `Q`.
- `localBody j`, a local recursive body for each coordinate in `Q`, with
  access to every outer predicate in `P` and its own recursive identity.

Each local body is a separate local fixed point. Local bodies do not directly
refer to sibling local predicates. They can interact through the enclosing
outer family. The contexts and local bodies must pass the existing strict
acceptance checks, including closed implication domains.

For outer valuation `X`, write the local solution at coordinate `j` as
`L_j(X) = least Y_j. B_j(X,Y_j)`. The expanded source equations are:

```text
X_i = C_i(X,L_1(X),...,L_n(X))
```

The target is the joint family:

```text
X_i = C_i(X,Y_1,...,Y_n)
Y_j = B_j(X,Y_j)
```

`replacement` expands local references into source `mu` formulas, and `source`
packages the resulting equations with a checked positivity certificate.
`injection` maps each body's own recursive identity into its distinct global
coordinate. `joint` is an ordinary `Mutual.Family`; `result` selects its outer
coordinates. `compile` returns those formulas only when every context and
local body passes its check, even if a declaration happens to be unused.

Arity lists identify the types of arguments, not the identity of predicates.
Two slots with the same arity remain distinct. Actual arguments are
substituted at every occurrence, including below `all`, `ex` and `nabla`.
These signature operations do not change linear-context exchange or permit
contraction of repeated assumptions.

## Checked source rules

`sourceFill` relates expanded source equations to instantiation of their
contexts at the actual local formulas. `localFill` and `innerFill` show that
an extracted inner body has exactly the instances of its source local body.

`innerToLocals` uses simultaneous induction on the extracted inner group,
with the source local formulas as its invariant assignment. `localsToInner`
uses separate source local inductions, with the corresponding extracted
coordinate as each invariant. The equalities of filled bodies discharge
the steps in both directions.

Positive context transport then yields source fold, unfold, and simultaneous
induction for all outer equations. Every invariant component must be proved
in its parameter world, with no ambient linear assumptions. The derived
elimination rule accepts typed argument-equality evidence in the client's
shared world. `sourceApply` accepts producers, obligations and clients in
either proof mode and returns cut-free derivability with exactly `G ++ D`.

No new inference constructor is added. The target calculus's soundness and
cut-elimination theorems therefore cover the generated formulas and proofs.
The derived principal case uses source induction followed by checked cut;
commuting cases are those already proved for the target rules. This is a
proof-existence result, not executable cut elimination of the new proofs.

## Independent resource correctness

The semantic argument ranges over arbitrary supported valuations, without
requiring that they be represented by object formulas.

`localEvaluation` checks evaluation after reindexing a body's own recursive
coordinate. `diagonalLeast` proves a general semantic fact: an independent
family of supported monotone operators has the coordinatewise least fixed
point. One inclusion uses family induction with all local least points as
the invariant; the other uses relation induction at each coordinate.

`innerProjection` applies that fact to the extracted local group at a fixed
outer valuation. `replacementMeaning` identifies the meaning of the source
replacement. `outerOperatorAgreement` proves equality of the full nested
outer operator and the expanded source operator. Supported Bekic decomposition
then gives `resultMeaning`, and `compileMeaning` specializes it to every
successful compiler result.

These proofs use neither object derivations nor cut elimination. A transitive
dependency audit enforces that separation. A separate audit checks that the
source-rule proofs do not depend on resource soundness or resource least
fixed points.

## Presentation independence

`refinement` derives implication between compiled outer fixed points from
source-body implications valid at every invariant assignment. The target
fixed point supplies the source induction invariant. `equivalent` specializes
this to equality of expanded source equations, permitting different local
signatures and declaration orders.

`equivalentMeaning` independently proves equality of resource meanings from
the same source-equation equality. Its proof uses operator equality and
least points, not the syntactic equivalence theorem. A checked example swaps
two same-arity local declarations and rewrites their references; both the
cut-free equivalence and semantic equality hold.

## Examples and limits

Checked examples include:

```text
X = seed + Z ** Y
Y = least Y. X
Z = least Z. one + Z
```

Both local binders occur below tensor. Construction and source induction
prove equivalence with `seed`. The token instance cannot be discarded or
duplicated, and theorem use preserves two identical residual assumptions.
Further examples cover two interacting outer equations with two local
definitions, a unary local binder under an existential in a nullary outer
equation, generic nominal binding, empty signatures, and unsupported unused
local declarations.

The increment contains 7 modules, 37 theorem regressions, 8 executable
compiler checks, and 71 audited public declarations. Of those declarations,
21 use no axioms, 16 use only `propext`, 24 use `propext` and `Quot.sound`, and
10 additionally use `Classical.choice`. Choice occurs in semantic
compatibility and countermodel results through existing semantic machinery;
it is absent from the executable compiler and the source-rule proofs. There
are no new project axioms or incomplete proofs.

Validation from the repository root passed: `lake clean` followed by
`lake build` completed all 958 jobs. `make check` passed the ASCII scan,
complete Lean regression suite, certificate CLI tests, and axiom/dependency
audits. Warnings remain enabled and are treated as errors. A final
`make ascii` also passed after the documentation updates.

This completes contextual placement for explicitly grouped local definitions
with the stated capture discipline. It does not complete arbitrary recursive
template compilation: deeper captured binders inside local bodies, automatic
extraction from arbitrary source trees, and non-strict positive recursion
still need further work. The older double-negative obstruction remains a
literal syntactic result, not semantic non-definability. Object predicate
quantifiers, their eigenvariable support and cut proof, and generalized
algebraic completeness for the combined calculus remain open. The parser
and other toolkit components remain deferred.
