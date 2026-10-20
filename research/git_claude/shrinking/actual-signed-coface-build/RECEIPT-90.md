# Compile and axiom receipt 90 — E2.10d: the torus chain, second half, and the whole generic chain

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation, in the orientation of `s = false`. Builds on
  receipts 88 (`IsoRel.ofFam`, `exists_inv_family`, `circMap`) and 89 (`chainA`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiChainB.lean`, 402 lines, sha256
  `2fbc7205265cb43a0e5554188be1003355f8b4aef25e493d218e070528573904`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3f-ChainB.txt`).
- Owned audit (`AuditChainB.lean.txt`): `AUDIT-CHAINB owned declarations=96 nonstandard=0` (`audit-psi-e3f.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e3f.lean.txt`, `control-psi-e3f.txt`; exit 1). All three fail semantically:
  1. The circle map at the start of the chart interpolation is claimed to be the identity. The goal left is
     `P₀ x ∈ ℤ`.
  2. The circle-chart twist is claimed to be the identity. The goal left is `(e⁻¹ (a v · e u), v) = (u, v)`.
  3. The conjugated twist is claimed to be the bare horizontal twist. The goal left is
     `π (vShear G (hShear g (vShear (−G) z))) = π (hShear g z)`.

## Proved

- `twTorA e a`: the circle-chart twist with a general continuous angle `a`. `twTor_eq_twTorA`:
  `twTor s e = twTorA e (ahat s)`.
- **`TwData`** packages the profiles:
  - a vertical shear profile `G` of net turn `1`, equal to `b` on `|X| ≤ 1/40`;
  - a horizontal twist profile `h` of net turn `1`, with `h y = stair (y + b)` on the corner rows
    `|y + b| ≤ 1/40`.
- **`TwChart`** packages the charts:
  - a circle chart `e = toCircle ∘ circMap P₀` with `u ↦ u + P₀ u` strictly increasing;
  - an angle `a` with `a y = toCircle (h y)`.
- `conjV G T = vShear G ∘ T ∘ vShear (−G)`, with its inverse, compatibility, joint continuity
  (`continuous_conjV_family`) and the corner fixing `conjV_fix`.
- **`chainB1`**: `T_b⁻¹ T_a T_b ≃ vShear (G − b) ∘ T_a ∘ vShear (−(G − b))`. The conjugating shears are
  interpolated linearly, and they all vanish on the corner column.
- **`chainB2`**: `… = vShear G ∘ hShear (stair (· + b)) ∘ vShear (−G) ≃ vShear G ∘ hShear h ∘ vShear (−G)`, by the
  linear family of twist profiles. These agree on the corner rows.
- **`chainB3`**: `W ∘ twTorA e a ∘ W⁻¹ ≃ vShear G ∘ hShear h ∘ vShear (−G)` for any torus homeomorphism `W` with
  `W (π z) = π (vShear G z)`. The family is `(u, v) ↦ (ψ_t⁻¹ (ψ_t u + α v), v)` with `ψ_t = circMap ((1−t) P₀)`.
  The inverses `ψ_t⁻¹` come from compactness. On the corner rows `α = 0`.
- **`chain`**: `colTor φ g ∘ (−I · spiral β) ≃ W ∘ twTorA e a ∘ W⁻¹` rel the corner disk, for all data
  `ColData`, `SpData`, `TwData`, `TwChart`.

## Not claimed

None of the following is proved here:
- that the actual `Σ'_tor ∘ ρ` and `A τ_a A⁻¹` satisfy the data hypotheses (with `kW = −εS`);
- the mirror for `s = true`;
- `mono ≃ id`, E2, the window and ψ.
