# Compile and axiom receipt 64 — E2.5: the explicit page charts and the middle-quadrant cell, by Jordan–Schoenflies

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipt 63. Route: `E2-TORUS-ROUTE.md`, step 2 (the chart `Θ` of the
  target floor surface onto the torus model).
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiTorusChartPage.lean`, 251 lines, sha256
    `caf510c88960a2258fe28ccfb8fd97ad35ae28ef9469e0443c483684f8422bc5`.
  - `research/git_claude/shrinking/ActualBoundaryPsiTorusChartMid.lean`, 1080 lines, sha256
    `4f084a403251b15939efd7d3c779de1abce0daf184f4604acd532d7c3eef6edd`.
  - They import `ActualBoundaryPsiTorusDescent`, `ActualBoundaryPsiOrient`, `ActualBoundaryPsiMoveIsotopy` and the
    library Schoenflies modules (`Concatenate`, `JordanSchoenflies`, `PlanarJordan.CompactRegion`).
- Official Lean 4.35.0 via `compile-small2.sh`: both exit 0, empty logs (`compile-psi-e2e.txt`, `compile-psi-e2f.txt`).
- Owned audit (`AuditTorusChart.lean.txt`): `AUDIT-TORUSCHART owned declarations=271 nonstandard=0`
  (`audit-psi-e2e.txt`).
  - Only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit` or `axiom` in either file.
- Controls (`ControlPsi-e2e.lean.txt`, `control-psi-e2e.txt`; exit 1). Both fail semantically:
  1. The cell edge on the collar circle is claimed to lie on the hole circle `X = 1/4`. The goal left is
     `↑(3/16) = ↑4⁻¹` in `AddCircle 1`.
  2. The bite about hole I is claimed with radius `1`. Then the bite circle meets `|q| = 2` at `q = 2`: no
     contradiction from `q.re = 2`, `2^2 + q.im^2 = 4`.

## Proved

### Explicit page charts (`…ChartPage`)

- `angCls u = -arg u / 2π mod 1`.
  - `continuousAt_angCls` (away from `0`).
  - `angCls_exp`: `angCls (ρ e^{iα}) = -α/2π`.
- **Ring chart.** `ringLift q = 1/(5q)` and `ringChart = π ∘ ringLift`.
  - `norm_ringLift`.
  - `ringLift_rot`: a rotation by `β` becomes a rotation by `-β`.
  - `ringLift_conj`, `ringLift_neg`, continuity, `ringLift_injective`.
- **Collar charts.**
  - `collarIChart (1 + ρe^{iα}) = (collarX ρ, -α/2π)` and `collarIIIChart (-1 + ρe^{iα}) = (-collarX ρ, 1/2 + α/2π)`.
  - `collarX ρ = 1/4 - (ρ - 1/32)·2/7`. It sends the hole circle to `X = 1/4` and the collar circle `ρ = 1/4` to
    `X = 3/16`.
- **Planar tools.**
  - `exists_homeomorph_images_of_loops`: two loops with the same parameter give a homeomorphism of their images,
    `f t ↦ g t`.
  - `isArcBetween_rep_circleArc`.

### The middle quadrant (`…ChartMid`)

- **The page cell.** `midQ = {re ≥ 0, im ≥ 0, |q| ≤ 2, |q - 1| ≥ 1/4}`.
  - `frontier_midQ`: the frontier is exactly five explicit pieces `MS1..MS5`. These are `[0, 3/4]`, the upper
    collar half-circle, `[5/4, 2]`, the quarter of `|q| = 2` and `[0, 2i]`.
  - They are the images of `mp1..mp5`: `image_mp1..5`.
- **The torus cell.** `midT = {0 ≤ X ≤ 3/16, 1/2 ≤ Y ≤ 1, |w - i| ≥ 1/10}`.
  - `frontier_midT`: the frontier is exactly `TS1..TS5`, the images of `tp1..tp5`.
- **The loops.**
  - `Pent` and `Pent.isLoop`: five pieces that meet cyclically only at their joints form a loop. This uses the
    library concatenation.
  - `Pent.at₁..₅` evaluate the loop at each piece.
  - The two instances are `pentM` and `pentT`. All twenty meet and disjointness conditions are proved explicitly.
- **`exists_midChart`.** There is a homeomorphism `F : ℂ ≃ₜ ℂ` with `F '' midQ = midT` and `F (mp_k τ) = tp_k τ` for
  `k = 1..5` and `τ ∈ [0,1]`.
  - It comes from the library `jordan_schoenflies_of_homeomorph`, `closure_inside_frontier_eq_of_isCompact` and
    `image_inside_homeo`.
  - The three grid edges go to the grid lines `c1` (`Y = 1/2`), `a1` (`Y = 1`) and `a2` (`X = 0`).
- **Compatibility on the shared boundaries, modulo the lattice.**
  - `collarIChart_mp2`: on the collar circle the cell boundary is the collar chart.
  - `ringChart_mp4`: on `|q| = 2` it is the ring chart.

## Not claimed

- The three other quadrants, which are to be transported by `q ↦ q̄, -q̄, -q`.
- The band chart, and the glued chart `Θ : F₀ᵗ ≃ F_tor`.
- `Z`, the normalized pants map, the window map, E2, ψ.
