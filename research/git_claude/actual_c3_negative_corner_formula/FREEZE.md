# Freeze — CL-RESUME-C3-NEGATIVE-CORNER

## First target (frozen before any proof)

- `source/NegativeLocalTarget.lean`: built into `build/NegativeLocalTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`.
- Frozen: `negativeLocalTarget`. This is the contract's piecewise formula for the ORIGINAL `localCoordinates true (radialLongitudinal true r, 0, 0)` on `0 < r < 1/4`, plus the two-sided witnesses at `r = 1/16` and `r = 3/16`.
- **Hand check before the freeze**, against the ORIGINAL definitions:
  - `negativeBaseMap (L, 0) = ((graph L - L)/2, (graph L + L)/2)`, where `L = 3π/2 + r - 1/8 ∈ [π/2, 3π/2 + 1/8)`.
  - `angleMap true (s, θ, 0) = (s, θ, θ)`.
  - With `graph_middle` (`r ≤ 1/8`): `(0, L, L)`. With `graph_right` (`r ≥ 1/8`): `(3π/2 - L, 3π/2, 3π/2) = (1/8 - r, 3π/2, 3π/2)`.
  - No counter-calculation was found.

## Main target (frozen after the first-formula proof `2b52ee439`, before its own proof)

- `source/NegativeCornerTarget.lean`: built into `build/NegativeCornerTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `005`.
- Frozen: `negativeCornerTarget`, the contract's two-branch ambient formula.
- **Notation adjustment.** `p : LocalPatch true` is written `p : LocalPatch (T.sign 1 v j)` under the hypothesis `T.sign 1 v j = true`. This is forced by the dependent type of `localInclusion`, and it is the same convention as the positive target `7dddb35fb`.
- **Hand check of the SDR**, using the actual `coefficient C a b = min 1 (max 0 (C(a-b)/a))`, `C = 2`:
  - `r ≤ 1/8`: the start point is `(e^{is}/8, e^{is}/8)` with equal radii. Both coefficients are `0`, so the homotopy is `(1-t)·z`, which gives `(ρ e^{is}, ρ e^{is})`.
  - `r > 1/8`: the start point is `(e^{i3π/2}/8, r e^{i3π/2})`, with coefficients `(0, 2(r-1/8)/r)`. This gives `((1-t)/8, (1+t)r - t/4) = (ρ, ρ + (1+t)(r-1/8))`.
  - No counter-calculation was found.
