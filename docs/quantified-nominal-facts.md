# Generic blocks and history-generated facts

## Checked scope

`PredicateWorld.Binding.Quantified` now includes shared-name generic block
rules and pure equality/freshness tests alongside multiplicatives, additives,
the exponential, higher-order term quantifiers and impredicative predicate
quantifiers. Mode-preserving substitution, independent resource soundness,
cut admissibility and general cut elimination cover every constructor of
this enlarged judgment. No old cut theorem is imported into its candidate
argument. The result remains existence of a cut-free derivation in `Prop`.

The full intended logic is not complete. The subsequent
[assumed-fact extension](quantified-assumed-facts.md) integrates finite equational
assumptions and a derived side-world interface. The subsequent
[equality extension](quantified-equality.md) checks rewriting through arbitrary
predicate parameters. Signed inductive definitions capturing the new predicate
slots remain unfinished.
The separate `Inductive.Positive` calculus still checks its existing rules;
it has not thereby become an instance of this quantified judgment.

## Shared generic rules

Let `B` be a list of bodies in the extended term context, `shift` weaken the
ordinary context by one term declaration, and `nabla(B)` map the same binder
over every body. The rules are:

```
h,fresh a; B,shift(G) |- b
-------------------------------- blockR
h; nabla(B),G |- nabla a.b

h,fresh a; B,shift(G) |- shift(c)
-------------------------------- blockL
h; nabla(B),G |- c
```

The declaration is shared across all resources. It does not permit opening
different occurrences of one resource at independently chosen names. The
empty and singleton block cases provide `nablaR` and `nablaL`; `generic`
discharges an entire sequent. Context exchange still preserves multiplicity.

Independent soundness gathers a finite exceptional set for each resource in
the interpreted block and takes their finite union. One cofinite choice is
fresh for the full mixed term/predicate environment. For block-left it also
satisfies the assumptions and the unchanged conclusion is transported back.
These proofs hold over the original `Scoped.SupportedModel` class. They do not
add the optional `PredicateParameters` law to that class.

The candidate for `nabla a.b` saturates contexts consisting of a generic block
and a weakened tail whose opening realizes `b` in one fresh target history.
`dischargeFresh` applies cut-free block-left to continuation tests.
`blockProduct`, `nablaMul` and `contextBlock` combine resources at the same
name. Candidate representation checks identity and reflection using block-right.
Term substitution, predicate renaming and arbitrary captured replacement
commute with this interpretation, including closures with distinct formal
arguments and captured variables.

Principal cuts between two generic blocks are therefore included in the
fundamental lemma. Its commuting cases transport whole actions, contexts and
candidate assignments under a fresh declaration. There is no formula-size
induction on an impredicatively instantiated body and no assumed termination
theorem. The proof does not specify an executable reduction strategy.

## Pure facts and scope

`Formula.fact` embeds typed term equality and nominal freshness as pure tests.
`HistoryProves h f` means the existing syntactic `Equational.Entails` proves
`f` from `h.terms` with an empty fact list. Its generators include beta/eta
conversion, typed term congruence, freshness from declaration order and
transport. It is not semantic validity used as an inference premise.

```
HistoryProves h f       h; G |- one
-------------------------------- factR
h; G |- fact f

h; G |- c
-------------------------------- factL
h; fact f,G |- c
```

The right premise accounts for all input resources. A true equality does not
make an unrelated linear resource discardable. The left rule discards the
pure test itself; it does not add the fact to a reusable equational side world
or grant a rewrite rule. The subsequent assumed-fact rules support finite
entailment and contradiction; their side-world interface discharges an assumed
fact by exchanging its explicit prefix. In the resource semantics a test denotes `one`
restricted by its mathematical truth. Soundness uses that interpretation and
the existing, independent term-fact soundness theorem.

The fundamental lemma now records the source history. An admissible candidate
assignment has term and formula labels extracted from one syntactic action
of that entire history. Its predicate values remain arbitrary represented
candidates. Admissibility is preserved by transport, term witnesses, arbitrary
predicate parameters and fresh lifting, and the identity assignment is
admissible. This invariant is necessary: an arbitrary typed assignment could
identify an earlier variable with a later fresh name and turn a valid history
fact into self-freshness. Restricting this intermediate lemma to history maps
does not restrict the final cut theorem or impredicative witnesses.

This increment initially used two fact generators: the singleton assumption
and a proved empty context. The subsequent assumed-fact extension generalizes
them to finite pure contexts with explicit equational entailment. Singleton identity
and reflection follow directly from cut-free rules. A proved empty generator
gives fact-right; discarding either generator gives fact-left. This supplies
the principal fact cut and its commuting cases by continuation saturation,
without postulating that all proof predicates are closed under cut.

## Regression evidence and dependencies

The increment adds 24 theorem regressions. Generic examples cover shared
application and tensor, exponential contraction, a cut retaining two copies
of a linear occurrence, principal block cuts, vacuity and impredicative
instantiation by a formula containing both predicate quantification and `nabla`.
Concrete resource models still refute generic duplication and discarding.

Fact examples check conversion equality, freshness of a new name for an
earlier term, predicate instantiation by equality, and a real fact cut.
`forall x. nabla a. fresh a x` is derivable. The reversed binder order has a
concrete countermodel. A later existential witness can be the earlier name,
and self-freshness is impossible. Adding a true equality does not permit
duplication of an accompanying linear predicate resource.

All 90 new named declarations have printed and checked axiom bounds: 21 have
no axioms, five use only `propext`, one uses only `Quot.sound`, 58 use both,
and five countermodel proofs additionally use `Classical.choice`. The principal
soundness and cut theorems use only `propext` and `Quot.sound`. There are no
project axioms or proof holes. Dependency traversals exclude cut and resource
semantics from candidates and exclude candidates and cut from resource
soundness. Root `make check` verifies these bounds along with regressions.

## Remaining combined-proof obligations

Assumed fact worlds now have a checked pure-prefix realization, conditional
soundness, shared-context cut and theory-preserving transport. The subsequent
[equality extension](quantified-equality.md) adds formal-argument respectfulness,
checks it for arbitrary interpreted witnesses and integrates general rewriting
with independent soundness and cut elimination. Representation alone is still
not claimed to imply that equality law.

Signed inductive definitions need bodies that capture the new predicate
binders as well as formal term arguments, with checked variance and a least
candidate construction admitting identity and cut-free reflection. Existing closed fixed-point leaves do not establish those obligations. The
subsequent [encoded induction](quantified-induction.md), [deep integration](deep-legacy-embedding.md)
and [combined algebraic completeness](combined-algebraic-completeness.md) now
supply that combination. The [typed certificate API](quantified-certificates.md#total-executable-cut-elimination)
separately computes cut-free certificates for the quantified core.
