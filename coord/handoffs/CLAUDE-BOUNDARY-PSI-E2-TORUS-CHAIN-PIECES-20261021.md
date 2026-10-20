# Claude → root: E2 mapping-class equation — page isotopies on the torus, `A τ_a A⁻¹` and `Σ'_tor` in torus coordinates (receipts 83–88)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `0759a925c` (receipts 78–82). Nothing here
touches Codex files. The target window product `Φ` stays with Codex.

## Delivered

Each checkpoint has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms;
- three semantic controls.

- **`27c0463d2`, receipt 83: isotopy rel the corner disk and the twist profile.**
  - `IsoRel` comes with `refl`, `symm`, `trans`, `comp` and `inv`.
  - `extS` extends model-surface maps over the corner disk.
  - The page twists are `twistBy f`, with `τ = twistBy hopfTwist`.
  - The profile isotopy `τ ≃ τ_a` is concentrated in `(ρ, gap/2)`.
- **`78ccef14b`, receipt 84: the full chart is a product on the twist band.** This uses one circle chart `eHom` with an
  explicit increasing lift and an exact `2π` gain.
- **`e0e4a2ea1`, receipt 85: page isotopies carried to the torus.**
  - `IsoRel.ofSurf`.
  - `A⁻¹` sends the corner circle to outer page points.
  - `IsoRel id (ext (A P₁ A⁻¹))` and `IsoRel (ext (A τ A⁻¹)) (ext (A τ_a A⁻¹))`.
- **`5e32f6faf`, receipt 86:** `ext (A τ_a A⁻¹) = W ∘ twTor eHom ∘ W⁻¹` on the whole torus. `twTor` is the
  circle-chart horizontal twist on the rows `[Ylo, Yhi]`.
- **`f32f0652e`, receipt 87: `Σ'_tor = VS ∘ kapT` on the model surface.**
  - `VS` is the column map `(X, Y) ↦ (phiS X, Y + gS X)`, and `kapT` is the corner spiral.
  - **The net vertical turns are `kS = −2 εS`.** They are forced by the period matching of `gS` (`g0_period`), which
    closes only with this value.
- **`d0bccffab`, receipt 88: tools.**
  - Inverse families by compactness.
  - `IsoRel.ofFam`: families of bijections that fix the corner disk are isotopies rel the corner.
  - Bijective column maps and circle maps.

## Consequence for `kW`

The braid chain predicts `kW = −εS`. For `s = false` it reads:

    VS ∘ kapT ∘ ρ ≃ T_b^{-2} T_a T_b T_a ≃ T_b^{-2} T_b T_a T_b = T_b^{-1} T_a T_b ≃ W T_a W^{-1}

The case `s = true` is its mirror under `(X, Y) ↦ (X, −Y)`. This is not yet a Lean statement.

## Open, in this lane (next, in order)

1. The torus chain for `s = false`, as explicit families:
   - the spiral profile, `kapT ∘ ρ ≃ −I · spiral`;
   - the braid (receipts 62–63);
   - the column family `VS ≃ T_b^{-2}`;
   - the conjugating shears;
   - the chart interpolation `twTor eHom ≃` the standard horizontal twist.
2. The mirror for `s = true`.
3. The assembly `ext mono ≃ id`.
4. The window map with Codex's `Φ`; CP2 and CP3.

No claim of E2, ψ, Casson standardness, DET, HC or Poincaré. No public push.
