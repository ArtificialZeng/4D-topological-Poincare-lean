# Actual numerable chart-ball cover of the benchmark puncture

The two frozen sources in this directory construct a countable, locally finite
cover by genuine coordinate balls. Each member is open, has compact closure,
and is itself contractible. The family of closures is locally finite as well.
The same cover has an actual subordinate partition of unity whose individual
functions have compact support. No CW, ANR, or global contractibility premise
is used.

## Exact geometry and selection

`CountableChartBallCover.lean` defines
`chartBall φ = φ '' Metric.ball 0 1`, where `φ : Rⁿ → X` is an actual open
embedding of the whole Euclidean model. `chartBall_properties` proves openness,
compactness of its closure, and contractibility from this parametrization.
The compact image of the closed unit ball contains its closure. The restriction
of the embedding is an actual homeomorphism from the ordinary convex open
unit ball onto the selected member.

`nhds_basis_chartBall` proves that these **actual** balls centered at `x` form
a neighborhood basis at every point of a Hausdorff Euclidean-charted space.
It uses the already verified canonical
`Poincare4D.PunctureLocalPrerequisites` theorem
`PunctureCWBridge.exists_precompact_contractible_chart_neighborhood` to place a
full chart inside each prescribed open neighborhood.

The main cover theorem applies Mathlib's proved
`refinement_of_locallyCompact_sigmaCompact_of_nhds_basis`. This is the stronger
basis-preserving refinement theorem: its output consists of the supplied
basis members themselves. It does not replace the chart balls by unspecified
open subsets. The library proof actually uses a compact exhaustion, finitely
many basis members on each compact shell, and avoidance of earlier exhaustion
levels to prove local finiteness.

Local compactness is derived from the Euclidean atlas, and second countability
then gives sigma compactness. Every selected chart ball contains its center.
Thus `LocallyFinite.encodable` proves the index type countable. The standard
`LocallyFinite.closure` theorem proves local finiteness of all the closures.

The principal general endpoint is
`Poincare4D.PunctureNumerableCover.exists_countable_locallyFinite_chartBall_cover`.
It assumes only Hausdorffness, second countability, and a topological Euclidean
atlas, in any finite dimension. Its actual-puncture consumer is
`exists_puncture_chartBall_cover`.

## Actual numerability

`NumerableChartBallCover.lean` derives normality from the actual locally compact,
sigma-compact Hausdorff space's paracompactness. Mathlib's proved locally finite
partition theorem supplies `ρ : PartitionOfUnity ι X univ` for the **same**
chart-ball family, with `tsupport (ρ i) ⊆ chartBall (φ i)` for every index.
Since this topological support is closed and lies in the compact closure of
that chart ball, every weight has actual compact support.

`exists_puncture_numerable_chartBall_cover h p` specializes this full result to
the original benchmark: `M` is a Hausdorff topological four-manifold and
`h : M ≃ₕ S⁴`. Only the actual puncture atlas and the second countability
already derived from those exact hypotheses are used. There is no added
puncture CW-type, ANR, or contractibility input.

This is **not** a good-cover theorem: no assertion about contractibility of
finite intersections is made. No nerve inverse map, CW domination, or homotopy
equivalence with a nerve is constructed here. Those require further proofs.

## Official check and freeze

There are two proof sources, 175 lines and eight named public declarations.
`source-freeze.json` gives exact hashes. Run from the workspace root:

```sh
python3 research/puncture_numerable_cover/verify.py
```

The gate uses the official Lean 4.35.0 binary with the pinned stable project
import path, freshly checks both complete source files and all eight public
axiom queries, scans for forbidden proof tokens, and tracks eleven source/pin
hashes before and after. Raw logs, exact commands and environment, requested
names, and final results are under `evidence/`. Only the required Mathlib
`Compactness.Paracompact` and `PartitionOfUnity` targets were additionally built
(successful 1,803 cached/build jobs); no canonical proof source was edited.
