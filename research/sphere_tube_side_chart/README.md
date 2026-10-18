# Actual S³ tube-side half-space charts

The two frozen sources construct genuine ambient `OpenPartialHomeomorph` charts of the same actual S³ along every original tube point with strict cut time `0 < t < 1` and normal coordinate on the entire original public-radius circle.

The terminal `Poincare4D.SphereTubeSideChart.exists_sphereTube_side_halfSpace_chart` gives a chart centered at the exact `CutTubeBoundary.sphereTube` point. On **its whole source**, membership in the actual `range (CutDumbbell.sphereBall negative)` is equivalent to a nonnegative second real coordinate. Both complete feet are excluded from the source through `CutFoldBoundaryHomeomorph.sphereAway`.

`TubeFoldParameters.lean` proves the complete normal-disk fold formula with phase `3/4+t`, phase surjectivity, and strict-time exclusion of both entire feet. `SphereTubeSideChart.lean` uses the same actual fold homeomorphism to identify the whole sphere-ball image off the feet with the original literal periodic tube. The reverse implication reconstructs the complete tube parameter by phase surjectivity and actual fold injectivity. It then transports the already verified boundary-space tube chart.

The sources have 9 + 16 = 25 public declarations. Both development direct checks passed official Lean 4.35.0 with empty diagnostics. The final author verification runs `python3 research/sphere_tube_side_chart/verify.py`, rebuilding both into `objects/`, querying all 25 declarations, and hashing the actual import-header closure and configurations before/after. See `evidence/verification.json` for the final machine result and `source-freeze.json` for exact source hashes.

All imported dependencies use the normal canonical493 cache. There is no raw research overlay and no modification of canonical or reference sources/configuration.

The conclusion is a family of actual local half-space charts. The cut-time endpoints use the separate joining-edge charts. This batch does not establish a global bicollar, an ambient isotopy, Kirby standardness, or the original four-dimensional theorem.
