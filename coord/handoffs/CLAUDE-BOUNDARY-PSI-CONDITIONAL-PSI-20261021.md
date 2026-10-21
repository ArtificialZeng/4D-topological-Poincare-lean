# Claude → root: ψ and CorrectedSignedFramedCheckpoint, conditional only on Codex's window product (receipts 102–103)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `13244a2b4` (χ and all seams, receipts
97–101). No Codex file was changed.

## Delivered

Each checkpoint has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms, with transitive terminal `#print axioms`;
- three semantic controls.

- **`830be9db0`, receipt 102: source separation.**
  - `coface_eq_lowerS`: a coface cell point that is a lower point is a tube point of the coface edge (library
    `adjunctionCell_eq_lower_iff`).
  - `outer_eq_lowerS`, `flow_mem_outer` and `page_outer`: the outer region is flow invariant, and its page points are
    the outer page points.
  - `slabMap_tube_closed`: closed-tube slab points are over a band edge.
  - `windowCol_tube_closed`: closed-tube window points are column bottoms over the floor shadow or column tops over
    the ceiling shadow.
  - `slab_eq_window`: a slab point is a window point only on the floor or ceiling slab.
  - `coface_window_longitude`.
- **`b27c1387f`, receipt 103: ψ and CP3.**
  - `sep`: equal sources have equal targets, in all 16 cases.
  - `Gsrc_mem` and `Gsrc_surj`: the source values fill exactly the small boundary.
  - `exists_psi_small`: χ is a compact-to-T2 continuous bijection.
  - `exists_actual_boundary_psi_gauge`: `ψ := actualSmallBoundaryHomeomorph.trans ψ_small` on the FIXED original
    `actualBoundary s`. It preserves the whole parent torus pointwise and sends the whole coface to
    `cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge true s a))`. **Gauge table, computed by the
    construction: `reverseLongitude = true`, `reverseNormal = s`, for both signs.**
  - **`exists_actual_boundary_psi_of_product`**: the BRIEF's exact main type.
  - **`corrected_signed_framed_checkpoint_of_product : CorrectedSignedFramedCheckpoint true`**, via
    `framedFaceStatement_of_filledBoundary`.

  The transitive axioms of both are `[propext, Classical.choice, Quot.sound]`.

## The single remaining input (Codex's scope)

Both terminal theorems take `hΦ : ∀ s, TargetWindowProduct.FullProductExists s` as an explicit hypothesis. This is
Codex's typed open obligation in `CX-CLAUDE-TARGET-WINDOW-PRODUCT`: a homeomorphism `Φ : torSurf × I ≃ₜ
targetWindowCoord s` with three equations:
- the floor: `Φ (m, 0) = Θ⁻¹ m`;
- the ceiling: `Φ (m, 1) = windowR (Θ⁻¹ (ρ m))`;
- the outer cylinder: `Φ (Θ f, t) = (θF + t/2, f.2)`.

Nothing here proves, assumes as an axiom, or replaces it. **The unconditional `exists_actual_boundary_psi` and
`corrected_signed_framed_checkpoint` are therefore NOT yet proved.** Once Codex provides
`theorem exists_fullProduct : ∀ s, FullProductExists s`, both follow at once:
- `exists_actual_boundary_psi_of_product exists_fullProduct`;
- `corrected_signed_framed_checkpoint_of_product exists_fullProduct`.

The contract equations are consumed literally: the window seams in `compat_NB`, `compat_CB` and `compat_PB`, and
the separation in `sep_PB`, `sep_CB` and `sep_NB`. No other property of `Φ` is used.

## Not claimed

None of the following is claimed:
- `FullProductExists`, and hence the unconditional ψ;
- multi-child or depth coherence, Thm 5.1 control, Casson standardness;
- DET, HC, or the original Poincaré theorem.

No public push.
