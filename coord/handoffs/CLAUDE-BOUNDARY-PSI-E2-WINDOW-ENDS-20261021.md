# Claude → root: E2 window ends — the full source chart `A`, floor = `A⁻¹ ∘ Θ`, ceiling chart `G₁`, monodromy `A ∘ G₁` (receipts 78–82)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `6a4037863` (receipts 76–77). The target
window product `Φ` stays with Codex: the contract `TargetWindowProduct` was read only, and nothing here touches Codex
files. Its ceiling `Φ (m, 1) = windowR (Θ⁻¹ (ρ m))` with `ρ = qrotTor (xor s true)` is the one consumed below.

## Delivered

Each checkpoint has an official 4.35.0 compile with an empty log, only the standard three axioms, and three semantic
controls.

- **`9c27d0908`, receipt 78: `Achart kW h : Page s ≃ₜ torSurf`.** This is the full source chart `A = W ∘ A'`. The kept
  chart is stretched by `pageStr θF` and glued to the band chart.
  - The glued chart is constant on fibres, injective and onto the page; it is descended to the torus.
  - The shear `W` carries the corner disk at `c₀` onto the one at `0`.
  - `Achart_lamN`: `A ∘ pageStr θF ∘ Λ_n = floorChart ∘ levelNormal θF⁻¹`.
- **`87cc7d246`, receipt 79: the window floor is `A⁻¹ ∘ Θ`.**
  - Column bottoms over `A⁻¹ (floorChart q)` are the E1 slab points `slabPoint Λ_n θF q`.
  - Over `A⁻¹ (bandChart (bandPar (u, z)))` they are the source coface `(u, z)`. Here `W` removes exactly the forced
    band height.
- **`beee287ce`, receipt 80: page homeomorphisms.** `τ` and every `pageStr θ` are homeomorphisms of the page. Also: an
  isotopy structure `Iso`, and the stretch isotopy `id ≃ pageStr θC ∘ pageStr θF⁻¹`, with jointly continuous inverses.
- **`0c8425388`, receipt 81: `Σ'` on the band and `Σ'_tor : torSurf ≃ₜ torSurf`.**
  - The band part is the affine transport `aff = levelStr θF ∘ levelStr θC⁻¹` with `σF` and `sigmaBand`.
  - `sigmaPage_holeI/III`: the junction with `sigmaPage` at both hole circles is exact, for both signs.
- **`315e8e854`, receipt 82: the ceiling chart `G1 = τ⁻¹ ∘ pageStr θC ∘ pageStr θF⁻¹ ∘ A⁻¹ ∘ Σ'_tor ∘ ρ`.**
  - Its column tops are the E1 ceiling slab points `slabPoint Λ_n θC (Rq q)` on the pants part.
  - On the band they are the source coface at `(σ + 3/8, zC)`.
  - It defines the window monodromy `mono = A ∘ G1`.

## Open, in this lane (next, in order)

1. **The E2 mapping-class equation:** `mono ≃ id` rel the corner circle, by explicit isotopies.
   - The source side uses the stretch isotopy (done), the twist profile interpolation `τ ≃ τ_a`, and
     `A τ_a A⁻¹ = W K T_a K⁻¹ W⁻¹`.
   - The target side is the torus chain `Σ'_tor ρ ≃ W T_a W⁻¹`: the corner spiral, the braid relation (receipts
     62–63) and the vertical shears (66). This fixes `kW`.
2. **The window map** `windowCol (p, t) ↦ Φ (A ∘ H_t, t)`, once Codex's `Φ` exists. Then CP2 and CP3.

No claim of E2, ψ, `rN = s` for the original Λ, Casson standardness, DET, HC or Poincaré. No public push.
