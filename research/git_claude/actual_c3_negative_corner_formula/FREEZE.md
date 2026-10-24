# Freeze — CL-RESUME-C3-NEGATIVE-CORNER

## First target (frozen before any proof)

- `source/NegativeLocalTarget.lean`: built into `build/NegativeLocalTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`.
- Frozen: `negativeLocalTarget`. This is the contract's piecewise formula for the ORIGINAL `localCoordinates true (radialLongitudinal true r, 0, 0)` on `0 < r < 1/4`, plus the two-sided witnesses at `r = 1/16` and `r = 3/16`.
- **Hand check before the freeze**, against the ORIGINAL definitions:
  - `negativeBaseMap (L, 0) = ((graph L - L)/2, (graph L + L)/2)`, where `L = 3π/2 + r - 1/8 ∈ [π/2, 3π/2 + 1/8)`.
  - `angleMap true (s, θ, 0) = (s, θ, θ)`.
  - With `graph_middle` (`r ≤ 1/8`): `(0, L, L)`. With `graph_right` (`r ≥ 1/8`): `(3π/2 - L, 3π/2, 3π/2) = (1/8 - r, 3π/2, 3π/2)`.
  - No counter-calculation was found.
