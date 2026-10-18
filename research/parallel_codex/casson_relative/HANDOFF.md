# Relative one-kink checkpoint

The full relative one-kink pair is **unproved**. Neither marking incompatibility
nor compatibility with an arbitrary ball homeomorphism has been established.
Arbitrary Casson-handle relative standardness and four-dimensional Poincare
remain unproved.

## Compiled mathematical result

`ActualOuterCalibration.lean` works on exactly
`FiniteSingleCancellation.Filled sign`, for `sign : Fin 1 → Bool`, the actual
explicit-tube quotient already used by `FiniteSingleCancellation.cancellationBall`.
It does not replace that quotient, its attaching region, or its normal disk.

The consuming result `rescaledCancellation_not_marked` refutes a concrete first
candidate: compose the existing cancellation with independent disk rescalings
to outer radius eight and normal radius `normalRadius`. This is a whole-space
homeomorphism, but it does not satisfy the complete corrected outer marking.
The stronger `no_realLinear_base_normalization` rules out every real-linear
postcomposition of the existing bidisk's complex base coordinate, regardless
of what is done to the normal coordinate.

The geometric computation actually consumed by that result is:

1. `parentComparison_cocore` and `parentCoordinates_cocore` identify the whole
   actual co-core through the already constructed full-foot comparisons.
2. `cancellation_cocore_base` gives the cancellation base as the real number
   `2 - t`, with `t ∈ [0,1]`, for every co-core point and every allowed positive
   restricted tube radius.
3. `correctedEnd_to_cocore` retains the actual correction twist on every normal
   parameter of both outer endpoint disks, at finite base coordinates `±8i`.
4. `cancellation_outerEnd_base` proves that **both complete endpoint disks**
   have base image with imaginary part zero and real part at least one.

A real-linear map sends these positive-real vectors to the same oriented ray;
it cannot send the two endpoint centers to `+8i` and `-8i`. Thus scaling the
known unmarked ball map is a rigorously failed construction, not merely an
unimplemented `simp` step. This is an obstruction to this specified method
class, **not** to existence of another pair homeomorphism. No Kirby-zero
framing claim is made.

## Exact verification

From this directory run, sequentially:

```sh
python3 compile.py ActualOuterCalibration.lean
python3 compile.py AxiomAudit.lean
```

`compile.py` uses the absolute official
`toolchains/lean-4.35.0-darwin_aarch64/bin/lean`, the search path in
`environment.json`, and `-o objects/<source>.olean`. Both commands finished
with exit code zero. The full source log is empty. Every public declaration
is queried in `AxiomAudit.lean`; `AxiomAudit.log` contains only `propext`,
`Classical.choice`, and `Quot.sound`. No prohibited proof placeholder or
additional axiom is used.

The pinned Mathlib revision is
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The old research caches reused are
`ReferenceCancellation`, `SingleKinkCancellation`, `FiniteSingleCancellation`,
`ExplicitCorrectedAttachment`, `FiniteSingleRadial`, `FiniteSingleGlobal`,
`CoreCutNormalization`, `CoreExplicitCancellation`, `SliceFoldComparison`,
`StandardCutTriangularCoordinates`, `TriangularBody`, and `TriangularBodyBall`.
`cache-reuse.json` records their exact paths and hashes and lists all imported
canonical, Mathlib, dependency, and toolchain module caches. The original
finite environment is reused with this worker's `objects` prepended. No old
cache was overwritten. This is direct complete-source compilation with a
transitive axiom audit, not a fresh recursive rebuild of frozen dependencies.

## Missing obligations and next construction

- Establish the full actual outer solid-torus pair, including its closed normal
  disk edge, by an ambient correction beyond real-linear base normalization.
  In the cut-ball description this requires controlling both outer bands
  relative to the complete paired feet and generator tube, then descending
  and filling. The endpoint formulas here impose actual constraints on that
  correction. No such correction is supplied or assumed.
- First determine the setwise unknotted solid-torus pair; the full pointwise
  marked conclusion additionally requires a justified framing normalization.
  Freedman p.394 footnote 8 is a pair statement and does not by itself provide
  the candidate pointwise parametrization. The present negative test does not
  diagnose a wrong twist integer.
- The exact `CandidateFiniteCancellation` still uses the older chosen tubes.
  The explicit filled quotient studied here has no proved full relative
  comparison with that older quotient. Do not transfer the result silently.
- Only after establishing the actual one-kink pair should finite families or
  arbitrary geometric Casson handles be considered. Smooth-model and zero-
  framing authentication, and the infinite relative standardness theorem, are
  still missing.

The targeted reports and Freedman's local primary text pp.393–397 were read;
no external novelty claim is made. `FAILED_ATTEMPTS.md` preserves the failed
construction and repaired elaboration failures. All writes stayed in this
worker directory. No agents, workers, commits, pushes, or submissions were
started. This run stops at this proof checkpoint for root review.
