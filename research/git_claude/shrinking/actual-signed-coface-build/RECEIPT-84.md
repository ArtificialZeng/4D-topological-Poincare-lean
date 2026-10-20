# Compile and axiom receipt 84 — E2.9c–d: Hopf coordinates of the strip; the full chart on the twist band is a product with one circle chart

- Same task, CL-ACTUAL-BOUNDARY-PSI, toward `A τ_a A⁻¹`. Builds on receipts 51, 67, 70, 74, 77 (`hRegion`), 78
  (`AfullHomeo`) and 83 (`τ_a`).
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiTwistConj.lean`, 186 lines, sha256
    `4bd2fa9f324dedf9ddc8a26f114dcbb6eaec85c8a85441b6f6db9d49ac5a81b7`;
  - `research/git_claude/shrinking/ActualBoundaryPsiTwistBand.lean`, 405 lines, sha256
    `c4c4537ab7b0fa34c7673a1f53a7e04439461e603b447ce862c37ec6d7a59bbc`.
- Official Lean 4.35.0 via `compile-small2.sh`: both exit 0 with empty logs (`compile-psi-e2z-TwistConj.txt`,
  `compile-psi-e2z-TwistBand.txt`).
- Owned audit (`AuditTwistBand.lean.txt`, both modules): `AUDIT-TWISTBAND owned declarations=60 nonstandard=0`
  (`audit-psi-e2z.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2z.lean.txt`, `control-psi-e2z.txt`; exit 1). All three fail semantically:
  1. The lift of the angle chart is claimed to close up with no turn. The goal left is `E₀ + 2π = E₀`.
  2. The floor stretch is claimed to fix strip meridian angles. The goal left compares `levelStr θF x` with `x`.
  3. The twist band is claimed to sit at the port height. `rfl` fails on `sigA (2Y) = gap`.

## Proved

**Hopf coordinates of the strip (`ActualBoundaryPsiTwistConj`).**
- `stripHeight_le_true`: for `s = true`, a strip point has Hopf height at most `max (sigA t) (x/2)`, for every real
  `x`.
- `pageChart_outside_arc`: chart points over the outside half of the loop are outside points.
- **`annulus_eq_pageChart`**: suppose a Hopf annulus point of height `ρ < σ < gap` is a chart point
  `pageChart (ℓ, x)`. Then `ℓ` is on the local arc at a time `t` with `σ = sigA t`, and its meridian angle is
  `π/2 + x/2`.
- **`pageStr_annulus`**: at heights `ρ < σ < gap`, `pageStr θF` acts on Hopf points by one map of meridian angles,
  `strAng`. It is `π/2 + x/2 ↦ π/2 + levelStr θF x / 2` on strip angles and the identity on the others.

**The twist band (`ActualBoundaryPsiTwistBand`).**
- `hRegion_f_up`: above the level `ρ`, the Hopf region of each sign is the explicit chart `hChartInv`.
- **`chart_band`**: on the twist band `[Ylo, Yhi]` (Hopf heights `[σ₁, σ₂]`) the full chart is a product
  `AfullHomeo (π (X, Y)) = annulusPage (sigA (2Y), Ec X)`, with ONE angle chart `Ec` independent of `Y`.
- `Elift`: an explicit lift of `Ec`.
  - It is continuous and strictly increasing on `[-1/4, 3/4]`, and `exp ∘ Elift = Ec`.
  - It gains exactly `2π` over the period: `Elift (3/4) = Elift (-1/4) + 2π`.
  - It is `kHinv` followed by the angle stretch on the kept arc, and `5π/2 + xOfX/2` on the band.
- **`eHom : AddCircle 1 ≃ₜ Circle`**: the descended angle chart, an orientation-preserving circle homeomorphism.
  `chart_band'` restates the product form through `eHom`.

## Not claimed

None of the following is proved here:
- the identity `A τ_a A⁻¹ = W ∘ T_e ∘ W⁻¹` on the torus;
- the isotopy `T_e ≃` the standard twist;
- the torus chain and `kW`;
- E2, the window and ψ.
