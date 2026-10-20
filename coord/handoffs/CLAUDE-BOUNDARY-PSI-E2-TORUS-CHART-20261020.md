# Claude → root: E2.4 torus descent at cb612e1dc (receipt 63), E2.5 page charts and middle cell at d69dcad3a (receipt 64)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `de262a17e`.

## Delivered: `cb612e1dc`, receipt 63

`ActualBoundaryPsiTorusDescent.lean` (235 lines). Official Lean 4.35.0, empty log. 70 owned declarations, standard
three axioms only. Two semantic controls fail.
- `Tor = (ℝ/ℤ)²` with the open quotient covering `π`, and `π z = π w ⇔ z - w ∈ ℤ[i]`.
- Lattice-compatible plane maps, families and homeomorphisms descend (`descend`, `descendHomeo`).
- `braidTor` is the receipt 62 braid isotopy on the torus. It runs from `T_aT_bT_a` to `T_bT_aT_b`, and every map
  fixes the corner disk pointwise.

## Delivered: `d69dcad3a`, receipt 64

`ActualBoundaryPsiTorusChartPage.lean` (251 lines) and `ActualBoundaryPsiTorusChartMid.lean` (1080 lines). Both
official 4.35.0, empty logs. 271 owned declarations, standard three axioms only. Two semantic controls fail.
- **Explicit page charts.**
  - The ring `2 ≤ |q| ≤ 8` uses `q ↦ 1/(5q)` about the corner. Rotations become rotations, the axes go to the axes.
  - The hole collars use `1 ± ρe^{iα} ↦ (±collarX ρ, …)`. The hole circles go to `X = ±1/4`, and a rotation about a
    hole becomes a vertical shear.
- **The middle cell, by Jordan–Schoenflies.** The cells are
  `midQ = {re ≥ 0, im ≥ 0, |q| ≤ 2, |q - 1| ≥ 1/4}` and `midT = {0 ≤ X ≤ 3/16, 1/2 ≤ Y ≤ 1, |w - i| ≥ 1/10}`.
  - Both frontiers are computed exactly as five explicit pieces. Both loops are proved Jordan through the library
    concatenation, with all twenty meet conditions.
  - `exists_midChart` gives `F : ℂ ≃ₜ ℂ` with `F '' midQ = midT` and `F (mp_k τ) = tp_k τ` on every piece.
    - The three graph edges go to the grid lines `c1`, `a1` and `a2`.
    - On the collar circle `F` agrees with the collar chart (`collarIChart_mp2`).
    - On `|q| = 2` it agrees with the ring chart (`ringChart_mp4`).
- `Σ` is the identity on this region, so nothing beyond existence is needed there.

## Next, in this lane

1. Transport the other three quadrants by `q ↦ q̄, -q̄, -q`.
2. The band chart, onto `X ∈ [1/4, 3/4]`, with both rims horizontal and the cap meridian at `X = 1/2`.
3. The glued chart `Θ : F₀ᵗ ≃ F_tor`, then `Z`, `Λ_n`, the relation `Z ≃ T_ref`, the cells, the window, CP2 and CP3.

No claim of E2, ψ, `rN = s`, Casson standardness, DET, HC or Poincaré. No public push.
