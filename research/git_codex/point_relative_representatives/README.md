# Original point-parameter relative representatives

Task: `CX-POINT-RELATIVE-REPRESENTATIVES`. Author: Codex.

The original index-two and index-three closed-union comparison now supplies
actual regular and formal representatives, with time in the original closed
unit interval. The old regular map and its entire prescribed formal homotopy
are retained on a common open neighborhood of the old spatial set. The
formal retention includes an open neighborhood of the whole zero section,
membership in both original bundle-map sources, and equality of their values.

## Public consumers

Import `OriginalHandlePointRepresentatives`, namespace
`LashofPointRelativeRepresentatives`.

- `exists_two_union_representatives`
- `exists_three_union_representatives`

These take the original closed old set `D`, an actual chart with the original
core inside its source, the exact whole attaching-image intersection, and
actual `fOld`, `φ`, `hOld` representatives. Their only compatibility conditions
are the prescribed endpoint germ equalities for the original maps
`ContinuousMap.const (Parameter ⦋0⦌) (0/1 : unitInterval)`. They have no
comparison, RLP, fibration, inverse, or homotopy-realization input.

For another already-proved spatial comparison, import
`PointRepresentativeComparison` and use
`exists_interval_representative_comparison hDK comparison fOld φ hOld h₀ h₁`.
Its comparison premise is explicit. The two concrete terminals discharge it
using `OriginalHandleUnionExtension` from proof
`2d73acf7e3f1bb452bc34653d57ab2fbe61e936e`, ultimately using the actual Euclidean4
chart comparison `a654fa944b8cb698b49845c116723a84ed106560`.

`IntervalRepresentativeComparison` is the explicit output proposition:
there exist actual representatives `f` and `H` near the new set; their two
endpoint representatives uniformly agree with the actual microbundle
differential of `f` and with `φ`; and `WholeOldRepresentativeAgreement` supplies
one spatial `W` and one tangent-source `S` retaining the original old data.
The latter proposition is fully expanded in `PointRepresentativeComparison.lean`.
It does not require equality on an old representative's entire original domain.

## Construction and mathematical correspondence

`PointHomotopyCoordinates` applies strict relative comparison at `Δ[0]`,
extracts the degree-one edge of its homotopy, and proves that projection gives
the chosen old edge itself. This uses the genuine product section and Yoneda;
it does not identify `Δ[0]` definitionally with the monoidal unit.

`IntervalCoordinateMaps` proves both inverse laws and all four endpoint laws
for the existing `coordinateHomeomorphI`. `PointIntervalGermComparison` uses
both directions and their cancellation, so the returned old homotopy is on
the original `unitInterval`, with its original parameter unchanged.

`PointRepresentativeComparison` chooses representatives of the resulting
actual quotients. It intersects the regular agreement neighborhood with the
formal agreement neighborhood, and pulls back the existing whole-section
source along the actual spatial inclusion. All physical tangent data remain
the original ambient tangent microbundles. The differential is the existing
microbundle differential, not a smooth derivative.

Source correspondence: Lashof, Aarhus 1970 notes, pp. 292 and 294–296 for
uniform neighborhood germs and the regular/formal comparison; p. 305, step 4,
for preservation of the prescribed old homotopy. Local reference:
`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`.
The generic construction above is the `m = 0` consumer of these existing
formalized definitions and comparisons, not a new theorem about arbitrary
topological realizations of simplicial sets.

## Verification

Five mathematical modules and the public-declaration audit compiled with
official Lean 4.35.0, exit 0, zero warnings. The audit checks all 22 public
declarations of this scope; each uses only `propext`, `Classical.choice`, and
`Quot.sound`. Exact commands, source hashes, loader paths, exit statuses, and
successful logs are recorded in `verification.json` and its listed receipts.
Unchanged producer libraries were imported, not rebuilt. This is author
verification, not an independent mathematical review.

Reproduce using the recorded local object bank:

```sh
python3 research/git_codex/point_relative_representatives/compile.py \
  PointHomotopyCoordinates IntervalCoordinateMaps PointIntervalGermComparison \
  PointRepresentativeComparison OriginalHandlePointRepresentatives Audit
```

## Boundaries and next consumer

This closes the actual representative extraction for one original index-two
or index-three attachment. It does not supply a global handle decomposition,
PL structure, smoothing, global immersion, Casson standardness, or the
Freedman theorem. A global exhaustion still has to produce legitimate spatial
attachment data on the original topological manifold and preserve them through
the limiting construction. No global PL or smooth structure is assumed here.

General positive-dimensional parameter families still need their separate
actual prism-cover and descent bridge. That obligation is unnecessary for the
point-parameter terminal proved here. The existing actual formal finite-closed
representative pasting must be reused if that bridge is undertaken.
