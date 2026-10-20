# Compile and axiom receipt 70 — E2.7e–f: the forced band value; the explicit Hopf and band pieces of the source chart

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 67–69. Design: `E2-SOURCE-CHART-DESIGN.md`.
- Sources (`research/git_claude/shrinking/`):
  - `ActualBoundaryPsiForcedBand.lean`, 117 lines, sha256 `5eaaf1daf3172737dac1de1ff57ae4269a31cdebe9fa32843d32b1e2c890e5e2`;
  - `ActualBoundaryPsiChartH.lean`, 355 lines, sha256 `135085fcade5ca2cc0bc9d3f6533ba0a4254f42514406b4b80f73b968a375c61`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log for both (`compile-psi-e2l-*.txt`).
- Owned audit (`AuditChartH.lean.txt`): `AUDIT-CHARTH owned declarations=61 nonstandard=0` (`audit-psi-e2l.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2l.lean.txt`, `control-psi-e2l.txt`; exit 1). All three fail semantically:
  1. The kept meridian chart is claimed to send the cut abscissa `1/8` to `π`. The goal left is `2π = π`.
  2. The band abscissa chart is claimed reversed. The goal left is
     `-(ρ cos vL(θF)) = ρ cos vR(θF)`, the left and right band edges.
  3. The forced band height is claimed without the loop angle. The goal left is `loopOf z = 0`.

## Proved

- **The forced band value** (`ForcedBand`).
  - `bandPar (u, z) = (2π - u, e^{-2iu} gaugeNormal rN z)` are the tube-chart parameters of the target coface
    `target s true rN (u, z)` (gauge `rL = true`).
  - `bandPar_mem`: they are floor band parameters exactly on the source floor band range `[vR θF, π - vL θF]`.
  - **`bandChart_bandPar`**: for `rN = s`, the receipt 65 band chart value is
    `(bandX (2π - u), loopOf z + ν_C u/π)`, with `ν_C = ±1`.
  - So in the torus model the source loop angle is the height, up to the forced vertical shear `ν_C u/π`.
- **The explicit pieces of the source chart `A' = W⁻¹ ∘ A`** (`ChartH`, torus model to page).
  - `pageChart_hopf'`: before the negative bend, the whole page strip `|x| < 2ρ` crosses the library Hopf annulus
    radially, at the meridian angle `π/2 + x/2`.
  - `hChartInv (X, Y) = annulusPage (sigA (2Y), e^{i kHinv X})`.
    - `kHinv` is a piecewise-linear strictly increasing chart of the kept meridian arc `[π/2 + ρ/2, 5π/2 - ρ/2]`.
    - `hChartInv` is continuous and injective on `[-1/4, 1/4] × (valid heights)`.
    - `hChartInv_right_edge`, `hChartInv_left_edge`: its vertical sides are the kept band edges
      `pageChart (Y, ±ρ)`.
  - `bandPiece (X, ℓ) = pageChart (ℓ, xOfX X)` on `[1/4, 3/4] × loopCircle`. It is continuous and injective.
  - `pageStr_leftEdge`, `pageStr_rightEdge`: the stretched kept edges are exactly the band piece at `X = 1/4` and
    `X = 3/4`. These are the two seams of the chart.

## Not claimed

The outside cell maps, the negative-sign lower region, the global chart `A`, `Λ_n`, the isotopy, the window, E2,
CP2, ψ.
