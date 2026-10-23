# REPORT — CL-ACTUAL-SEAM-CORNER-LOCUS

Contract: integration `62e09bebb`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_seam_corner_locus/`.
Commits: ACK `af16c8904`, freeze `132d022f9`, proof `3576b7b30`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualSeamCornerLocusNext.seamCornerLocusTarget` (sha `5773ab7b`) is PROVED:
`Poincare4D.ActualSeamCornerLocusProof.seamCornerLocusTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `8956ebab`).

For EVERY `n`, `sign : Fin n → Bool` (`n = 0` vacuous) and kink `k`, the ORIGINAL explicit attaching tube
`ExplicitFiniteGeneratorTubes.tube sign k`, on its FULL CLOSED normal disk `closedBall 0 (radius sign k)`, satisfies:
1. `Disjoint (range (tube sign k)) (cornerTorus sign j)` for every `j ≠ k`;
2. `tubeCornerParams sign k = {p | ∃ t : unitInterval, p.1 = ((t/2 : ℝ) : loopCircle) ∧
   (localCoordinates (sign k) (longitudinal (sign k) t, (p.2:Plane).re, (p.2:Plane).im)).1 = 0}`.

Here `cornerTorus sign k = localInclusion sign k '' {‖(closedRealization p).1‖ = ‖(closedRealization p).2‖ =
normalRadius}`, the concave plumbing corner torus.

The proposal formula (`d64b094c4`) holds as stated. Only its ill-typed notation was corrected, to the actual
`loopCircle` (`UnitAddCircle`) coercion. There is no endpoint or gluing failure:
- the port faces `z = 0` and `z = 1/2` are first-half points with `σ = ±gap ≠ 0`;
- second-half points never meet a corner.

## Route (full transverse coordinates and the circle seam, not only the centre line)

1. **Finite transfer** (`tube_mem_corner_iff`).
   - The tube is `actualMap ∘ coordinateLift`, with `coordinateLift_spec`, `oldMap_local` and `actualMap_local`, and
     both `actualMap` and `oldMap` are injective.
   - A meeting with kink `j`'s corner forces `j = k` (the Σ-index), and is equivalent to the protected single-kink
     tube meeting its own corner.
2. **Single-kink formula.**
   - `ExplicitProtectedTube.tube_apply` gives `periodicFamily (z, (Re w, Im w))` on the full closed disk.
   - `periodicFamily_first_half`/`_second_half` hold for EVERY transverse `q` (both are new, by
     `periodicFamily_interval`; the second uses `faces_one` at its seam).
3. **First half.** The point is `localInclusion (localPoint t q)` (`rfl`), and
   `closedRealization (localPoint t q) = polarMap (localCoordinates …)`. The norms are `firstRadius σ` and
   `secondRadius σ`, both equal to `normalRadius` iff `σ = 0` (`polar_corner_iff`).
4. **Second half.** The point is an outside point. It equals a local point only at a port
   (`adjunction_cell_eq_lower_iff`), and every port point has a coordinate of norm `portRadius`
   (`port_not_corner`, via `signedSwap_apply` and the norm-preserving `planeTwist`).

## What this is NOT

- A corner LOCUS is not piecewise smoothness, and not framing. It only locates where the Stage-seam piecewise-smooth
  decomposition must break, and where K1–K4 framing data must be read.
- Sign-specific counts are NOT proved. An unverified computation from the definitions suggests:
  - sign `false`: the positive base map gives `σ = gap·(1−2t)`, so the locus would be `{z = 1/4} ×` the whole closed
    disk;
  - sign `true`: `σ = (graph(s+u/2) − s + u/2)/2`, so for `u = 0` the whole middle arc (compare `04813b84e`), and for
    `u < 0` / `u > 0` single points at `s = π/2` / `s = 3π/2`.
- NOT claimed: 4.3, CH, DET.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| SeamCornerLocusTarget | -001 exit 0, 0 warnings | 5773ab7b | c32f600b |
| SeamCornerLocusRaw | -001 exit 0, 0 warnings | 8956ebab | 1ec8ca82 |
| SeamCornerLocus | -001 exit 0, 0 warnings | c12ed848 | 707b1170 |
| GateSeamCornerLocus | -001 exit 0, 0 warnings | 5933b5d3 | 83ab129e |

- Environment sha `7f609e9e…`: own objects, then root's committed sealed `083d11666` environment. Only canonical
  stable435 modules are imported.
- `SUPPLIER_PINS.json` pins 11 canonical supplier oleans.

Gate results:
- **ALL23** (private 0, generated 4): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 38,270 constants.
- **USES**:
  - `tube`, `coordinateLift_spec`, `oldMap_local`, `actualMap_local`, and injective `actualMap`/`oldMap`;
  - `tube_apply`, `periodicFamily_interval` and `faces_one`;
  - `polarMap`, `localCoordinates`, `longitudinal`, `firstRadius`, `secondRadius`, `closedPlumbingHomeomorph` and
    `signedSwap_apply`;
  - `isClosedEmbedding_localInclusion` and `adjunction_cell_eq_lower_iff`;
  - the frozen `cornerTorus` and `tubeCornerParams`.
- The gate THROWS on any imported module whose name contains `InteriorSmooth`, `PositiveStageCollar` or
  `StageBoundaryLayers`. Root's actual interior module is `FiniteInteriorSmoothMain`; the printed label
  `FiniteInteriorSmoothAtlasMain` is cosmetic, because the substring check covers it.
- Collaring-type names: 0 everywhere.

Development: 5 probe runs, all archived (see `PROBE_PROVENANCE.md`). The Target was frozen after the formula-path
probe 002-F and before any proof run.

## Next

The finite piecewise-smooth decomposition of the parent tube along exactly this locus (B2 in `d64b094c4`), and the
Kirby K1–K4 framing data. Both are open.
