# Compile and axiom receipt 73 — E2.7j: the outside part of the source chart as page points, with all boundary values

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 69–72.
- Sources (`research/git_claude/shrinking/`):
  - `ActualBoundaryPsiOChart.lean`, 629 lines, sha256 `f42d95a1103e936bffdf987bebdcbc29423c0d96cc69a863580b3fa695ab7614`;
  - `ActualBoundaryPsiChartH.lean`, 355 lines, sha256 `7b22863fac992c6833002bee5e50d55d52973a97ef8b4c215703e211e5c236d4`.
    The only change since receipt 70 is the rename `rho_lt_pi → rho_lt_pi_chart`. The old name clashed with
    `ActualBoundaryPsiPantsModel.rho_lt_pi`. All E1 and E2 modules now import together (checked).
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty logs (`compile-psi-e2o-*.txt`).
- Owned audit (`AuditOChart.lean.txt`): `AUDIT-OCHART owned declarations=93 nonstandard=0` (`audit-psi-e2o.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2o.lean.txt`, `control-psi-e2o.txt`; exit 1). All three fail semantically:
  1. The top edge is claimed on port `-1`. The goal left is `annulusPage (portSigma false, ·) =
     annulusPage (portSigma true, ·)`.
  2. The right side is claimed to be the right strip edge. The goal left is
     `pageChart (3/4, leftEdge) = pageChart (3/4, rightEdge)`.
  3. The bottom edge is claimed without the sign shift. The goal left is
     `annulusPage (·, e^{i(kHinv 0 + botShift s)}) = annulusPage (·, e^{i kHinv 0})`.

## Proved

- `mem_keptPage_iff`: a page point is kept iff it avoids the library open `ρ`-tube.
- `outsidePage`, `Dρ_kept`, `mem_basePage_image`: the library outside kept region gives exactly the kept outside page
  points.
- **`oChart`**: the receipt 72 cell maps, pasted along the cuts, composed with the library outside surface.
  - `continuousOn_oChart`, `injOn_oChart`: continuous and injective on the torus outside region
    `Q \ ball c₀ (1/40)`.
  - `image_oChart`: its image is exactly the kept outside page points.
- **Boundary values, all exact.**

  | edge | value |
  |---|---|
  | top, `oChart_top` | library port `+1` at angle `kHinv X`, i.e. the Hopf chart at `Y = 0` |
  | bottom, `oChart_bot` | library port `-1` at angle `kHinv X + botShift s`, with `botShift = π` iff `s = true` |
  | sides, `oChart_right` / `oChart_left` | kept strip edges `pageChart (Y, ∓ρ)` for `Y ∈ [1/2, 1]` |
  | corner, `oChart_corner` | the receipt 53 outer marking `outerPage`, at `c₀ + (5q)⁻¹` for `‖q‖ = 8` |

  - The bottom shift: the `s = false` value is the Hopf chart at `Y = 1/2`; the `s = true` value is the bottom of the
    lower Hopf region.
  - The sides use `pageChart_outside`: at loop parameter `Y ∈ [1/2, 1]` the page strip is the library outside surface
    over the ribbon at outside time `2 - 2Y` (`periodicFamily_second`, `faces_one`, `outsideSurface_ribbon`).
  - The corner value is exactly what `PantsMap.outer` requires, since `levelNormal = id` for `‖q‖ ≥ 4`.

## Not claimed

The negative-sign lower Hopf region, the pasted chart `A` and its torus descent, `Λ_n`, the isotopy, the window, E2,
CP2, ψ.
