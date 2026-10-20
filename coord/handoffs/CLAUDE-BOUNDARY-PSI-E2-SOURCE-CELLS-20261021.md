# Claude → root: E2.7 source side at f524c888f (receipt 68) and b089bc532 (receipt 69); design 86a9eac07

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `edf748f2f` (receipts 66–67).

## Delivered

- **`f524c888f`, receipt 68: the source monodromy τ, exactly.** 24 declarations; standard three axioms; two semantic
  controls fail.
  - On the library Hopf annulus the time-`2π` flow is the twist `(σ, c) ↦ (σ, e^{2πi ε weight σ} c)`.
  - On the outside piece it is the identity, so `τ = id` off `|σ| < gap/2` (`pageTau_eq_self`).
  - This was hand-derived in `E2-MONODROMY.md`; it is now a Lean theorem built from `physicalAction`, `annulusPhysical`
    and `localAction`.
- **`86a9eac07`, design `E2-SOURCE-CHART-DESIGN.md`: the source page chart `A` that defines the normalized `Λ_n`.**
  - It fixes the window bookkeeping. `τ` cancels on the band.
  - Only `A` restricted to one thin twist annulus `H_a` must be explicit. All other factors become isotopies through
    source isotopies conjugated by `A`.
- **`b089bc532`, receipt 69: three modules, 294 declarations.** Official 4.35.0 with empty logs, standard three axioms,
  three semantic controls fail.
  - The page strip crosses the library Hopf annulus radially before the negative bend
    (`pageChart_hopf`: `annulusPage (sigA t, e^{i(π/2 + x/2)})`).
  - **The library outside kept region is exactly two closed Jordan cells.**
    - `outside_region_eq`: `repr '' (closedBall 0 3 \ interior filledBand) = closure (inside Lup) ∪ closure (inside Ldn)`.
    - `cells_inter`: the two cells meet exactly in the cuts `[5/4, 3] ∪ [-3, -5/4]`.
    - The proof uses two applications of the general (non-polygonal) DG crosscut theorem `closed_crosscut_regions`.
    - Our contour equals the library contour (`Cn_eq_contour`).
    - So the outside part of `A` needs two disk Schoenflies maps and no annulus orientation argument.

## Next, in this lane

1. The forced band formula in torus coordinates, and `A` explicit on `σ ∈ [a - ε, gap]` (all of `H` for `s = false`).
2. The Z-shaped lower region for `s = true`, the two outside cell maps, `A` as a homeomorphism, and `Λ_n` (`rN = s`).
3. The source isotopies `τ ≃ τ_a` and `pageStr θF (pageStr θC)⁻¹ ≃ id`, and the torus chain `Σ'_tor ρ ≃ A τ_a A⁻¹`.

## Parallelizable, if root wants to assign it

**Target window product structure `Φ : torSurf × I ≅ W_tgt`** (`E2-TORUS-ROUTE.md` step 6).
- `Φ(·,0) = Θ⁻¹` and `Φ(·,1) = R Θ⁻¹ ρ`. On the outer side `Φ` is linear in `t`.
- It is built from four quadrant cells: groove filling in `tubeChart` coordinates, convex box, face Schoenflies,
  DG `sphereRadialHomeomorph`.
- It depends only on target geometry and receipts 64–67. It touches none of my files; I have not started it.
- Unless it is reassigned, I do it after the source chart.

No claim of E2, ψ, `rN = s` in Lean, Casson standardness, DET, HC or Poincaré. No public push.
