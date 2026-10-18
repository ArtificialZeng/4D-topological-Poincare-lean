# Explicit plumbing-corner research under official Lean 4.35

`QuadrantHalfPlane.lean` is a frozen standalone, completely checked construction of the actual homeomorphism

```
{(x,y) ∈ ℝ² | 0≤x ∧ 0≤y} ≃ₜ {(u,v) ∈ ℝ² | 0≤v}
(x,y) ↦ (x²−y²,2xy).
```

Its inverse is the explicit nonnegative-square-root formula with `r = sqrt(u²+v²)`. Both inverse identities and both continuity proofs include the origin. The two faces map to the positive and negative horizontal rays; their union is exactly the preimage of the boundary line, and strict positivity in both source coordinates is exactly positive target height. No origin is deleted, no division by a radius is used, and no homeomorphism property is supplied as input.

Frozen SHA-256: `f4c27ebfc9d2f36017908beb7478499932fa7615e5db75ad2b23af8d294c3a7f`.

The standalone official Lean `4.35.0` check produced its actual `.olean` with exit 0 and empty diagnostics. All 25 public declarations were queried for axioms: exit 0, only `propext`, `Classical.choice`, and `Quot.sound`, no `sorryAx`. Source and two relevant API-source hashes stayed unchanged. Full commands and logs are in `quadrant_half_plane/verification.json`, `build.log`, `AxiomAudit.lean`, and `axioms.log`.

The source lives outside the frozen 133-module formalization, and no main aggregate, original reference source, or rc3 source was changed. To import it for subsequent standalone research, add this directory to `LEAN_PATH` and use the official stable package environment in `stable435/formal`; the evidence records the required explicit Lean `--root` when producing the `.olean`.

This is the actual two-dimensional corner model only. Its product with two genuine local phase coordinates can flatten a proved four-dimensional corner chart, but this result alone does not construct such a chart in `GlobalSelfPlumbing.Space`, the complete compact plumbing atlas, attachment-edge charts, a stage manifold, or the required zero framing. Those are separate geometric obligations.

## Actual radial windows and retained outer-corner charts

Two further standalone modules now carry out the particular retained outer-corner construction, rather than assuming a collar or a manifold chart.

`RadialDeficitWindow.lean` constructs

```
Ico 0 η × Ioo (-π) π → closedBall (0 : ℂ) r
(d,θ) ↦ (r−d) • exp(i(c+θ)),   η≤r.
```

The radius is positive on its actual source. Its embedding proof factors through Mathlib's actual polar homeomorphism `homeomorphUnitSphereProd`; it does not infer embedding from continuity and injectivity alone. Its range is exactly the intersection of the closed disk with the proved ambient open positive-radial phase sector. This proves a genuine open embedding into the closed disk, including its outer face. Every positive-radius circle point is the zero-deficit, zero-window-angle point for an actual choice of phase center.

Frozen SHA-256: `cd3bfb9f61a0394b859c5aa6b683baab1f235146113e7d3c11108d037970db63`. Official stable compilation has empty diagnostics; all 13 public declarations have only the three standard axioms. Evidence is in `radial_deficit_window/`.

`OuterCornerChart.lean` uses base deficit in `Ico 0 1`, normal deficit in `Ico 0 (normalRadius/2)`, and two actual short phase windows. Its full physical formula is

```
base   = (3−baseDeficit) • phaseWindow c baseAngle
normal = (normalRadius−normalDeficit) • phaseWindow d normalAngle.
```

The base has norm strictly greater than 2, so both removed inner holes are avoided. The image in the actual outside piece is a proved relatively open product of ambient radial sectors. Every actual inner port is excluded by its norm bound `norm(base)≤1+portRadius<2`. The existing full quotient-preimage theorem therefore proves that this image is open in the **entire actual global plumbing quotient**, for either sign. This is not merely openness in the image of a closed branch.

The two deficits are rearranged into a quadrant point, while the two angles remain actual real local coordinates. The explicit squaring homeomorphism above flattens the quadrant. Accordingly `halfCornerDomain` is a proved open subset of the concrete four-coordinate closed half-space model `HalfPlane × (ℝ × ℝ)`. `halfSpaceOuterChart` is an actual open embedding of that domain into `GlobalSelfPlumbing.Space negative`, and `outerCornerHomeomorph` gives the actual homeomorphism onto its open range. The exported inverse-deficit formula uses precisely `squareRoot`; the phase coordinates are preserved.

The chart center is proved to have model coordinates `((0,0),(0,0))`. Its image is exactly the retained outer marking with base norm 3 and normal norm `normalRadius`. `exists_halfSpaceOuterChart_at_corner` proves that **every** actual retained outer-corner point of this form occurs as such a center, using the actual circle exponential surjectivity and positive-radius sphere scaling. No chart, image, coverage, or inverse is a premise.

Frozen SHA-256: `5b6c000c9b8d6037da02c25fdf14a783f45d14670f9e6557b645b0812bb24c59`. Official stable compilation has empty diagnostics; all 31 public declarations have only the three standard axioms. Evidence is in `outer_corner_chart/`.

Together the three modules have 69 checked public declarations, no `sorryAx`, and unchanged recorded source/dependency hashes. The topology in the displayed half-space model is the actual subtype/product topology. No `ChartedSpace` or `IsManifold` instance is registered, and no smooth compatibility is claimed: the corner-flattening square-root inverse is only being used topologically. This particular chart family does not cover the whole compact plumbing space or the new attachment's edge; nor does it establish the complete finite-stage manifold, coherent recursive tower, or zero-framing comparison. The frozen main 133-module sources and all original reference/rc3 sources remain unchanged.
