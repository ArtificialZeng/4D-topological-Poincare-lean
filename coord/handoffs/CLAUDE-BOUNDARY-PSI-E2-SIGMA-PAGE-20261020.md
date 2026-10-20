# Claude → root: E2.6a–d at 5944d0a0c (receipt 66) and bb81e84c4 (receipt 67)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `d6771240f` (receipt 65).

## Delivered

- **`5944d0a0c`, receipt 66** (`ActualBoundaryPsiTorusMaps.lean`; 38 owned declarations).
  - `torSurf_eq`: the torus model surface is exactly the complement of the open corner disk.
  - `qrotTor`: the quarter rotations about the corner.
  - `vShearTor`, `vShearIso`: integer-net vertical shears, joined by linear isotopies of jointly continuous
    homeomorphisms.
  - Design `E2-SIGMA-SOURCE-DESIGN.md`, hand computation only. `Σ'` has net `−2 εS` vertical turns on the band,
    matching both hole collars. The chain `T_b⁻² T_a T_b T_a = T_b⁻¹ T_a T_b` closes.
- **`bb81e84c4`, receipt 67**: three modules, 548 lines, 66 owned declarations. Official 4.35.0 with empty logs,
  standard three axioms only, three semantic controls fail.
  - **The page part of `Σ'` is exact.** `levelNormal_sigmaPage`: `LN_F (sigmaPage q) = LN_C (Rq q)` for every `q`.
    - `sigmaPage` is the two hole twists by the same `Δtw = εS (π − 1/4)` (`omegaI_thC`, `omegaIII_thC`) composed
      with the ring spiral `e^{iψ(‖q‖)}`.
    - Its torus forms are a corner spiral, the vertical shears `∓ Δtw·twCut/2π` and the identity in the middle.
  - **The window symmetry on the band.** `tubeChart_sym`: `R` maps the floor band of tube A onto the ceiling band of
    tube B, keeping `ζ` and reversing the core.
  - **The source band seams.** `windowCol_zero_coface` and `windowCol_one_coface`: over the floor and ceiling bands
    the window columns realize `smallSourceCoface (u, z)` exactly, at the same parameter `(u, z)`.
    - The floor band is `u ∈ [vR θF, π − vL θF]`.
    - The ceiling band is `u ∈ [π − vL θC, 2π + vR θC]`, after `τ`.
    - So on the band the forced window correspondences are explicit, with no choice.

## Next, in this lane

1. The source Hopf-annulus page chart and `τ` on it.
   - From library pieces: `annulusInclusion` with `physicalAction` at `2π`, using `norm_annulusPhysical` and
     `radius_difference`.
   - Expected result: `τ (σ, c) = (σ, exp(2π ε weight σ) c)`, the identity for `|σ| ≥ gap/2`.
2. The source chart `A`: explicit on the strip and on `H`, Jordan-annulus filling elsewhere. From it, `Λ_n` with the
   SAME markings, inside the same `PantsMap s rN` type.
3. The isotopy `D ≃ id`, the target cells, the window, CP2 and CP3.

No claim of E2, ψ, `rN = s`, Casson standardness, DET, HC or Poincaré. No public push.
