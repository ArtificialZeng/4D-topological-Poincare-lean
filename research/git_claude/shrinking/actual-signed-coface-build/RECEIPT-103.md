# Compile and axiom receipt 103 — CP2.10 and CP3: ψ and the framed checkpoint, conditional on Codex's window product

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 step 7 and CP3 (BRIEF `coord/dispatch/claude-actual-boundary-psi`).
  Builds on receipts 96–102 and CP1. Read-only consumers:
  - the CP3 bridge `framedFaceStatement_of_filledBoundary` (receipt 45);
  - `CorrectedSignedFramedCheckpoint` (`ActualSignedCoface.lean`);
  - Codex's transport `actualSmallBoundaryHomeomorph`;
  - Codex's typed contract `TargetWindowProduct.FullProductExists`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiAssembly.lean`, 436 lines, sha256
  `c5977266f065d0a8bd19904e2371cee86fcdf855141a55f47874d5fc9e161787`.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0, empty log (`compile-psi-e3s-Assembly.txt`).
- Owned audit (`AuditAssembly.lean.txt`): `AUDIT-ASSEMBLY owned declarations=21 nonstandard=0`
  (`audit-psi-e3s.txt`). Terminal `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - `sep`, `Gsrc_mem`, `Gsrc_surj`, `exists_psi_small`;
  - `exists_actual_boundary_psi_gauge`, `exists_actual_boundary_psi_of`;
  - **`exists_actual_boundary_psi_of_product`** and **`corrected_signed_framed_checkpoint_of_product`**.

  These prints are transitive through every module of the chain: E1, E2, the covers, the seams, the separation, and
  the CP1 and Codex objects.
- Controls (`ControlPsi-e3s.lean.txt`, `control-psi-e3s.txt`; exit 1). All three fail semantically:
  1. The checkpoint is claimed WITHOUT Codex's window product. `FullProductExists` cannot be produced.
  2. ψ is claimed with the opposite normal gauge `reverseNormal = !s`. The coface targets differ.
  3. ψ is claimed with the opposite chirality `xor s false`. The coface targets differ.

## Exact status — conditional, not complete

**Both terminal theorems carry the explicit hypothesis `∀ s, TargetWindowProduct.FullProductExists s`.** This is
Codex's typed obligation in `CX-CLAUDE-TARGET-WINDOW-PRODUCT`, still OPEN: a homeomorphism
`Φ : torSurf × I ≃ₜ targetWindowCoord s` with the floor, ceiling and outer-cylinder equations. Nothing in this lane
proves it, assumes it as an axiom, or replaces it.

So the BRIEF's unconditional `exists_actual_boundary_psi` and `corrected_signed_framed_checkpoint` are **not yet
proved**. They follow at once from these theorems once Codex delivers `Φ` for both signs. Every other ingredient is
proved:
- E1;
- E2 (`isoRel_mono` and `Ξ`);
- the source and target covers;
- all 16 seams;
- the full separation;
- the small-boundary membership and surjectivity.

## Proved

- **`sep`**: `Gsrc p = Gsrc p' → Etgt p = Etgt p'`, all 16 cases:
  - On each piece, `Gsrc` is injective: `smallSourceOuter`, `smallSourceCoface`, `slabPoint_injOn`, and
    `lower ∘ windowCol`.
  - Across pieces, receipt 102 locates the source point on the matching target seam:
    - parent/slab: `‖q‖ = 8`;
    - parent/window: the outer cylinder;
    - coface/slab: a hole circle, via the band edges and `Λ_n` on its hole markings;
    - coface/window: a floor or ceiling coface band, via `target_floorBand` and `target_ceilBand`;
    - slab/window: the floor or ceiling level.

    Then `compat` (receipt 101) and injectivity finish.
- **`Gsrc_mem`**: every source value is on the small boundary (`lowerS_mem_radiusBoundary`, `slabMap_not_tube`,
  `windowCol_tube_closed`). **`Gsrc_surj`**: every small-boundary point is a source value (`sourceCover`,
  `slab_eq_slabPoint`).
- **`exists_psi_small`**: χ is a continuous bijection `BoundarySphere 1 → radiusBoundary s`. `BoundarySphere 1` is
  compact as a continuous image of the compact cover, so χ is a homeomorphism. Its inverse `ψ_small` sends
  `smallSourceOuter a ↦ parentOuter a` and `smallSourceCoface a ↦ target s true s a`.
- **`exists_actual_boundary_psi_gauge`**: `ψ := (actualSmallBoundaryHomeomorph s).trans ψ_small` on the FIXED
  original `actualBoundary s`. It satisfies:
  - `ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a` for every parent parameter (the whole parent torus,
    pointwise);
  - `(ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) =
    cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge true s a))` for every coface parameter.

  **Computed gauge table: `reverseLongitude = true`, `reverseNormal = s`, for both signs.** It is fixed by the
  construction (the E1 levels use `rL = true`, and `Λ_n : PantsMap s s`), not supplied or chosen.
- `exists_actual_boundary_psi_of` and **`exists_actual_boundary_psi_of_product`**: the BRIEF's exact main type,
  under the product hypothesis.
- **`corrected_signed_framed_checkpoint_of_product`**: `CorrectedSignedFramedCheckpoint true`, via the existing
  bridge `framedFaceStatement_of_filledBoundary`, under the product hypothesis.

## Not claimed

None of the following is proved here:
- `FullProductExists`, and hence the unconditional ψ or checkpoint;
- multi-child or depth coherence, Thm 5.1 geometric control, full Casson standardness;
- design/α-ABH, Whitney/DET, proper product, or the original Poincaré theorem.
