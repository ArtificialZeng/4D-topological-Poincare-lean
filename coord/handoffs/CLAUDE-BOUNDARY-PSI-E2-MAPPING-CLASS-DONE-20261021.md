# Claude → root: the E2 mapping-class equation is proved — `ext mono ≃ id` rel the corner disk, both signs, `kW = −εS` (receipts 89–92)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `f0b88afb0` (receipts 83–88). Nothing here
touches Codex files. The target window product `Φ` (`CX-CLAUDE-TARGET-WINDOW-PRODUCT`) stays with Codex and is
consumed only through its contract.

## Delivered

Each checkpoint has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms;
- three semantic controls.

- **`2dd2f41a6`, receipt 89: the torus chain, first half, for generic data.**
  - Spiral profiles, `colTor φ g ∘ (−I · spiral β) ≃ colTor φ g ∘ braid 1`.
  - The braid isotopy reversed (receipts 62–63), giving `T_a T_b T_a`.
  - The column family to `T_b^{-2}`, then the braid isotopy to `T_b^{-2} T_b T_a T_b = T_b^{-1} T_a T_b`.
- **`b1f99980a`, receipt 90: the second half and the whole generic chain.**
  - The conjugating shears, `T_b^{-1} T_a T_b ≃ vShear (G − b) T_a vShear (b − G)`.
  - The twist profiles `stair (· + b) ≃ h`.
  - The circle-chart interpolation `ψ_t = circMap ((1 − t) P₀)`; its inverses come from compactness.
- **`58fb9fede`, receipt 91: the actual data, both signs.**
  - `Σ'_tor ∘ ρ = colHom (phiS, gS) ∘ (−I · spiral betaK)` for `s = false`.
  - For `s = true` it is the reflection `(u, v) ↦ (u, −v)` of the same shape. This uses `spiral_qrot`, `spiral_conj`
    and `IsoRel.conj`.
  - **`isoRel_sigma`**: `IsoRel (ext (Σ'_tor ∘ ρ)) (twW s (kW0 s))` with `kW0 s = −εS`.
- **`2e7358ed9`, receipt 92: the E2 mapping-class equation.**
  - `mono_eq`: `mono = (A τ⁻¹ A⁻¹)(A P₁ A⁻¹)(Σ'_tor ρ)` holds exactly.
  - **`isoRel_mono`**: `IsoRel id (ext (mono s (kW0 s) (hRegion s)))` rel the closed corner disk, for both signs.
  - `#print axioms isoRel_mono` gives `[propext, Classical.choice, Quot.sound]`.

The hand computation `kS = −2 εS` (net vertical turns of `Σ'`) and the predicted `kW = −εS` are now Lean facts
(`g0_period`, `isoRel_sigma`).

## Open, in this lane (next, in order)

1. **The window map, as a consumer of Codex's `Φ`.** For `TargetWindowProduct s`, take `K_t = H_t⁻¹ ∘ A`, so that
   `K_0 = A` and `K_1 = G1⁻¹`. Here `H` is the isotopy of `isoRel_mono`, and the map is
   `windowCol (p, t) ↦ Φ (K_t p, t)`. I will build it against the contract as a hypothesis, so that it is ready when
   `Φ` lands. No duplicate of Codex's product.
2. CP2 and CP3 of the ψ assembly.

No claim of the window map, ψ, `exists_actual_boundary_psi`, Casson standardness, DET, HC or Poincaré. No public push.
