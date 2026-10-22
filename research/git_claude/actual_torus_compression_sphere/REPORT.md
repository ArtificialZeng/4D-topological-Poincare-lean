# CL-ACTUAL-TORUS-COMPRESSION-SPHERE: continuous compression sphere of the actual torus (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/actual_torus_compression_sphere/`. Contract: integration `6b53e1519`
(`coord/lead/tasks/CL-ACTUAL-TORUS-COMPRESSION-SPHERE/TASK.md`). Source: Freedman 1982, Lemma 4.2, p. 388
(`freedman1982.txt` lines 1313–1320): "Use a null homotopy of one generator of τ to surgery τ into an
immersed sphere".

## Status

The three frozen targets are proved (Final), each at its exact frozen type: `genericCompressionTarget`,
`genericFromNullTarget` and `actualCompressionTarget`.

The gate `AuditCompressionSphere-002` passes:
- 76 owned declarations over 4 modules, all std3, none unsafe, partial or implementedBy;
- the exact raw consumer passes.

The freeze files of this scope and of the three earlier scopes verify. Nothing has been independently
reviewed and nothing was pushed. The final original theorem remains INCOMPLETE.

**This is the CONTINUOUS first producer.** It is not an immersed sphere, not oriented, and not an
algebraic dual. No smoothness of the actual model is inferred from the topological open chart.

## The construction

**Sphere.** `S² = CellBoundary 3`, the existing unit sphere of `EuclideanSpace ℝ (Fin 3)`, with
coordinates `(x, y, h)`. The cut angle is a fixed `β : Circle`.

**Bottom cap, `h ≤ −1/2`.** The point goes to `F((2/√3)(x + iy))`. The cap coordinate lies in the closed
unit disk (`capCoord_mem`).

**Cylinder, `|h| ≤ 1/2`.** Here `x + iy ≠ 0`. The point goes to `τ((x + iy)/|x + iy|, β · phase(h + 1/2))`.
The second angle sweeps the whole torus once.

**Top cap, `h ≥ 1/2`.** The point goes to the SAME `F((2/√3)(x + iy))`. Both caps are copies of one disk
`F`.

**Seams `|h| = 1/2`.**
- The cap coordinate IS the unit direction (`capCoord_seam`).
- The cylinder angle is `β`, since `phase(0) = phase(1) = 1` (`cylPhase_seam`).
- So the cap law `F(u) = τ(u, β)` glues them (`seam_value`).

**Poles `h = ±1`.** These are interior points of the caps, at cap coordinate `0`.

The map is glued over the closed cover by `liftClosedCover` (`compressionSphere`). Its exact pointwise
equations are the frozen `IsCompressionSphere`, which is not merely "some sphere exists".

**Coverage (`cylinder_cover`).** The cylinder covers every torus point `(u, w)`. It does so strictly
inside the open cylinder when `w ≠ β`. So a later surface `d` meeting `τ` once at `(u₀, w₀)` keeps that
intersection point on the retained cylinder, by choosing `β ≠ w₀`.

**Actual consumer (`actualCompression_holds`).** This is for the ORIGINAL `T`, `NoTerminalVertices T`, `v`,
`j` and every `β`, on the SAME actual interior torus `innerTorPoint T v j`.
- The cap is derived internally. The proved all-loop π₁-zero `innerPi1Zero_holds` (`5c5d87bc8`), applied
  to the cut loop `θ ↦ (phase θ, β)`, makes the cut generator null (`cutLoop_null`). Then SphereFilling
  (`exists_continuous_closedBall_of_nullhomotopic`) gives `F`.
- `F` and `S` are continuous into the actual `ThreeStageLowSpineComplement T`.
- The open cylinder `|h| < 1/2` is mapped injectively (`cylinder_injective` with
  `collarPoint_injective`). So `S` is not constant.

**Chart readout (`cylinder_chart_readout`).** Every point of the retained cylinder is the value of the
genuinely OPEN product chart `innerOpenPoint` on its zero normal section. Its chart coordinates are
`((x + iy)/|x + iy|, β·phase(h + 1/2))`.

## Exact remaining obligations for Lemma 4.2

These obligations are not proved here. Every one needs genuinely new input.

1. **Ambient structure.** An oriented smooth 4-manifold structure on an open neighbourhood in
   `ThreeStageLowSpineComplement T` of the image of `S`.
   - No `ChartedSpace` or smooth atlas exists on the actual quotient.
   - The existing open charts (`FiniteNormalGerms.localChart`, `innerOpenPoint`) are TOPOLOGICAL open
     embeddings.
   - Their transition maps would have to be shown smooth: real-analytic plumbing coordinates plus the
     corrected seams.
   - The original smooth Kirby marking is separate and still open.
2. **Smoothing and immersion of the sphere.**
   - The retained cylinder is already the zero section of an open product chart (`cylinder_chart_readout`),
     so it is smooth in chart coordinates once (1) supplies smooth transitions.
   - The caps `F` come from SphereFilling. They are only continuous and must be replaced, relative to
     their boundary, by smooth maps. Then they must be made generic immersions (Whitney immersion
     approximation, relative to a collar of the gluing circle), and transverse to themselves and to `d`.
3. **Framing.** A normal framing of the cut circle compatible with the product chart, so that the two
   pushed-off cap copies are disjoint parallel copies, which is the actual "surgery" of `τ`. The chart
   gives a TOPOLOGICAL product framing only.
4. **The surface `d` and a single transverse point.** An actual oriented immersed surface `d` meeting
   `τ` transversely in exactly one point, at `(u₀, w₀)` with `w₀ ≠ β` so that it lies on the retained
   cylinder. Neither `d` nor its incidence exists in the model yet.
5. **Signed intersection count.** The new intersections of `d` with the caps come in pairs of opposite sign.
   Each pair has a Whitney loop homotopic to a dual generator of `π₁(τ)`, hence null by π₁-zero. Their
   count gives `d · S = ±1`, i.e. the algebraic dual. This needs (1)–(4) and an intersection-number theory
   on the actual model.

## Commits and receipts

| Commit | Content |
|---|---|
| `be72587f1` | Scope; targets frozen (`CompressionSphereTarget`) |
| `00515ffac` | Generic and actual compression sphere; gate over 75 declarations |
| this commit | Cylinder chart readout (`ChartReadout`), gate rerun over 76 declarations, this report |

| Receipt | Exit | Notes |
|---|---|---|
| `CompressionSphereTarget-001` | 0 | Targets frozen. |
| `CompressionSphere-001`, `ActualCompression-001` | 0 | |
| `AuditCompressionSphere-001` | 0 | 75 declarations. Prints `GENERIC_AND_ACTUAL_COMPRESSION_SPHERE_PROVED_EXACT_FROZEN_TYPES` and `COMPRESSION_SPHERE_EXACT_RAW_CONSUMER_PASS`. |
| `ChartReadout-001` | 0 | |
| `AuditCompressionSphere-002` | 0 | 76 declarations over 4 modules, std3; same output. |

Development used a scratch probe with the same Lean binary and `LEAN_PATH`, which produced no receipts.
