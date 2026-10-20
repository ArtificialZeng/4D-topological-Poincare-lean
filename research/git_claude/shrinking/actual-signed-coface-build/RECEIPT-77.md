# Compile and axiom receipt 77 — E2.7p: the negative-sign Hopf region; `Λ_n` for both signs

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 72 (cell maps), 74 (the `HRegion` interface), 75 (`Λ_n` for
  any Hopf region) and 76 (the cut at height `ρ`, the rectangle loop).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiHLowMap.lean`, 628 lines, sha256
  `4893102ad3ffa9e3292db7436555d2934811603730846200bf91761b8c45d344`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2s-HLowMap.txt`).
- Owned audit (`AuditHLowMap.lean.txt`): `AUDIT-HLOWMAP owned declarations=92 nonstandard=0` (`audit-psi-e2s.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2s.lean.txt`, `control-psi-e2s.txt`; exit 1). All three fail semantically:
  1. The lower bottom side is claimed without the negative-sign port shift. The goal left is
     `annulusPage (portSigma true, exp (kHinv X + botShift true)) = annulusPage (portSigma true, exp (kHinv X))`.
  2. `hRegTrue` is claimed to take the left strip edge on its side `X = -1/4`. The goal left is
     `pageChart (Y, rightEdge) = pageChart (Y, leftEdge)`.
  3. The lower cell map is claimed to send its top side onto the bottom port. The goal left is
     `Pc (2X + 1/2) = Pport (2X + 1/2)`.

## Proved

**The lower cell map.**
- `Alow'` is the receipt 76 arc `Alow` with its port run by the torus abscissa. It uses
  `(2π - ρ) uOf v = kHinv (-1/4 + v/2) - (π/2 + ρ/2)`; `uOf` is continuous, injective and onto `[0, 1]`.
- `loop_fLow`: `Alow' · Pc⁻¹` is a loop. Its image is `Alow ∪ Pc`.
- `cellLow`: a plane homeomorphism with `cellLow '' rep [-1/4, 1/4] × [eρ, 1/2] = D_low`. Its side pairings are exact
  (`cellLow_sides`, `cellLow_left/right/bot/top`):
  - left side `X = -1/4`: the seam `+ρ` at time `2Y`;
  - right side `X = 1/4`: the seam `-ρ` at time `2Y`;
  - bottom side `Y = 1/2`: the port `-gap` at meridian angle `kHinv X + π`;
  - top side `Y = eρ`: the crosscut at meridian angle `kHinv X`.

**The lower page map** `hLow = annulusPage ∘ planeMap⁻¹ ∘ cellLow`.
- It is continuous and injective on the lower rectangle.
- `image_hLow`: its image is the kept local points at heights `≤ ρ`.
- `hLow_left/right`: on the two vertical sides it takes the strip-edge values `pageChart (Y, rightEdge/leftEdge)`
  (via `pageChart_local`).
- `hLow_bot`: on the bottom side it takes the port value `annulusPage (portSigma true, exp (kHinv X + botShift true))`.
- `hLow_top`: on the top side it agrees with the explicit Hopf chart `hChartInv (X, eρ)`.
- `low_port_edge`: a lower point whose kept point is on the port `-gap` lies on the bottom side.
  - An interior point of the cell is not at the minimal height: a small left shift stays in the cell.
  - A seam reaches `-gap` only at its port end (`localStrip_sigma_neg_gap_iff`).

**`hRegTrue : HRegion true`.** The receipt 74 Hopf chart is used above the level `ρ` and `hLow` below it. Every field
is proved:
- continuity, by pasting two closed pieces;
- injectivity: the two pieces meet only on the level `ρ`, where they agree;
- the image is exactly `keptHopf true`;
- the top, bottom, right and left values;
- `port_edge`.

**Both signs.**
- `hRegion s` is `hRegFalse` (receipt 74) or `hRegTrue`.
- `pantsN s kW := lamNMap s kW (hRegion s) : PantsMap s s`. This is the receipt 75 normalized pants map for both signs
  and every net turn `kW`, with the receipt 53 markings.

## Not claimed

None of the following is proved here:
- the choice of `kW`, which is fixed later by the isotopy chain;
- the band part of the chart and the homeomorphism `A`;
- the source isotopies and the torus isotopy chain;
- the window, E2, CP2 and ψ.
