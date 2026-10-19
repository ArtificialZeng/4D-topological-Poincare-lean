# Actual finite annular stage iteration

Task `CX-FINITE-ANNULAR-STAGE-ITERATION`; import `FiniteAnnularIteration`,
namespace `LashofFiniteAnnularStageIteration`.

`exists_next_exhaustion_stage K n s hcore` now constructs the entire next finite
layer. It first produces actual compact coordinate pieces covering `K (n+2)`
inside `interior (K (n+3))`, then executes the actual single-stage theorem on
every piece. It does not assume availability of those stages.

## Exact state and history

`RecurrenceState φ` is a Type-valued actual record: a finite index type, original
charts/radii, closed carrier D, original unit sources and full shells, pairwise
disjoint doubled holes, actual original-parameter regular f and full-I formal H,
and both germ endpoint equalities with the same global formal representative φ.
Its `holes` are the original OPEN holes. `CoreCoverage K n s` means
`K (n+1) \ s.holes ⊆ s.D`.

`BatchStep K n s p` stores the original compact piece p, its exact deterministic
remainder, U/B and their buffer placement, the actual g/d, exact geometry and
new representative data. `BatchStep.result` extends the index literally by
`Sum s.Index (TopFaces g.S g.L)`; it retains original charts/radii on inl and
original unnormalized charts/radius 1/4 on inr.

`FiniteRun K n s ps t` is an indexed inductive in **Type 1**, with constructors
`emptyHistory` and `extendHistory`. Each nonempty node contains its actual
BatchStep and its actual tail. It is not a Prop that erases batch data. A later
consumer can recurse over it to extract actual g/d records, original normalized
hole identities and their avoidance of K n. This module does not duplicate
DeepSeek's grouped-family local-finiteness or push-off work.

## Terminals

`exists_finite_annular_iteration K n s hcore ps` constructs an actual final t
for any given finite list of admissible pieces. It gives:

* a nonempty actual `FiniteRun K n s ps t`;
* `s.D ⊆ t.D` and `s.holes ⊆ t.holes`;
* every processed piece, minus final OPEN holes, inside t.D;
* the same initial exhaustion-core coverage;
* `WholeOldRepresentativeAgreement s.f s.H t.f t.H`.

The last is proved by the existing representative-agreement transitivity
theorem, not added as an assumption. Both complete old interval data and actual
regular values survive on legitimate common source neighborhoods.

`exists_next_exhaustion_stage` generates its finite pieces using the original
manifold's `exists_annular_chart_pieces`, executes that iteration, and concludes
`CoreCoverage K (n+1) t`, i.e. `K (n+2) \ t.holes ⊆ t.D`. It also returns the
actual piece list, FiniteRun, carrier/hole monotonicity and whole-old agreement.
`coverage_retained` preserves any previously covered set under those monotonic
inclusions. The output endpoint equalities are stored in t and can immediately
serve as the next step's input.

## Verification and provenance

Official Lean 4.35.0: the two mathematical modules and Audit compile with exit 0,
zero warnings. All 55 queried public declarations/projections/constructors have
only propext, Classical.choice and Quot.sound. Exact final receipts and hashes
are in `verification.json`. No predecessor was rebuilt.

```sh
python3 research/git_codex/finite_annular_stage_iteration/compile.py AnnularRecurrenceState FiniteAnnularIteration Audit
```

Consumed: Codex actual single stage `e1aa0b2b`, compact chart cover `64a58bdd`,
original chart recovery `1fdd1c67`, and unchanged DeepSeek DS058/DS059 actual
buffer/separation production. The mathematical source is the existing Lashof
pp.306–309 open-manifold construction, now through an actual finite layer.

This does not construct the initial state, a Nat-indexed infinite sequence,
global local finiteness, a global immersion, smoothing, or Freedman's theorem.
The proof records are author evidence, not independent milestone acceptance.

Implementation note: the inductive is declared before opening imported notation
namespaces; one of the large imported notation sets otherwise captures the
constructor boundary. The fully qualified parameter type is the same original
zero-simplex parameter. This is only a parser accommodation, not a changed model.
