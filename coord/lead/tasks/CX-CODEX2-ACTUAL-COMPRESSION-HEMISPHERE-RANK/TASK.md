# Root explicit next-task dispatch

Existing C2, worktree /Users/zeng/Lean4D-worktrees/codex-2, new exclusive research/git_codex/actual_compression_hemisphere_rank/. Previous ba52d2b36422c70367417543f2f09a5307c522e6 completed. Specification commit c5921afaba69adea5a3c2b7283a40997cbe0a069 is read at /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_hemisphere_rank_next_spec. Reuse its tested environment and exact source. Root host commits only after completed author gate. Bottom owns actual_incoming_rounded_compression_sphere in codex-desk, do not edit it.

# CX-CODEX2-ACTUAL-COMPRESSION-HEMISPHERE-RANK

Status: frozen specification compiled; proof NOT supplied here. Assigned author: existing idle C2, only after root dispatch. Exclusive implementation scope: `research/git_codex/actual_compression_hemisphere_rank/` in C2. Do not edit the original compression sphere, canonical sphere atlas, arc-normal supplier, or the simultaneous rounded-compression author.

## Literal targets

Copy `source/CompressionHemisphereRankTarget.lean` unchanged, then prove:

- `Poincare4D.ActualCompressionHemisphereRankSpec.compressionCoordinatesSmoothTarget`.
- `Poincare4D.ActualCompressionHemisphereRankSpec.compressionHemisphereRankTarget`.

The second target is exactly

```lean
∀ p : DifferentialGeometry.Topology.CellBoundary 3,
  CompressionSphere.sh p ≠ 0 →
  Function.Injective (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)
    ManifoldRelativeImmersion.IPlane CompressionSphere.capCoord p)
```

The first is the conjunction of GLOBAL `ContMDiff` of the ORIGINAL `sh` to the real model and ORIGINAL `sxy`, `capCoord` to `IPlane`. The domain uses the actual transported canonical `CellBoundary 3` sphere atlas. Do not substitute a new convenient chart or a different cap coordinate. `capCoord p = (2 / Real.sqrt 3 : ℝ) • sxy p` remains literal.

## Minimal existing suppliers

1. Claude `actual_torus_compression_sphere/source/CompressionSphereTarget.lean:55–79`: original sx, sy, sh, sxy and capCoord; `CompressionSphere.lean:43–58` currently gives their continuity, not the requested C∞/native rank. Source commits `be72587f16dc0a3a0fa444b56edc1bf3ae81c2ff` and `00515ffac1fa5949477958800fd55a04276ea2c7`.
2. `actual_smooth_morse_normal_products/CanonicalCellSphere.lean:16–65`: real equality with the ordinary unit sphere, actual transported atlas, manifold instance and `cellBoundary3_val_smooth`.
3. CD `canonical_sphere_arc_normal/source/CellSphereTangent.lean:28–40`: `Poincare4D.CanonicalSphereArcNormal.cell_sphere_inclusion_range` and `cell_sphere_inclusion_injective`. Their range is the orthogonal complement of the actual radial vector, not a guessed coordinate plane. Source commit `fcd9fd595de2b0b21f7049baeff5ff021c477a94`.
4. `canonical_sphere_arc_normal/source/SphereCrossAlgebra.lean:13`, `real_inner_dot`, may shorten the three-coordinate inner-product calculation. Do not rebuild or reprove the CrossProduct or tangent-range supplier.
5. C2 `manifold_relative_immersion/source/ManifoldRelativeTarget.lean:10` defines the exact native `IPlane := 𝓘(ℝ,ℂ)` name used by the real consumer.

Use the tested merged environment in this packet. It retains the existing canonical-sphere CrossProduct namespace overlay and the actual compression-sphere objects. The precise additional original model module path is recorded there. Prepend your owned object directory; do not compile reference dependencies again.

## CP1: actual projection differential and global smoothness

Define only the ordinary real continuous-linear coordinate projections if necessary. Compose them with `Subtype.val : CellBoundary 3 → E3`. The original sh is coordinate 2; sxy consists of coordinates 0 and 1; capCoord is the nonzero scalar `2/√3` times sxy. Prove the exact original equalities, then global native smoothness from `cellBoundary3_val_smooth` and these continuous-linear maps.

Export the exact native chain-rule identities needed in CP2. In particular, the derivative of the original sxy is horizontal projection after the true sphere inclusion derivative. Do not globally identify a moving tangent plane with a fixed horizontal subspace.

## CP2: hemisphere rank, including the poles

For a source tangent vector in the kernel of the cap derivative, nonzero `2/√3` and the chain identity give zero first and second coordinates of its image v under the inclusion derivative. The proved inclusion-range theorem gives `inner p.val v = 0`. The literal three-coordinate calculation reduces this to `(sh p) * v 2 = 0`; the ONLY geometric premise `sh p ≠ 0` gives `v 2 = 0`. Hence v=0, and actual inclusion-derivative injectivity gives the original source tangent vector=0. Finish injectivity of the linear native derivative.

This works at both poles. Do not exclude them by requiring sxy≠0. Do not prove or assume global injectivity of capCoord: the two hemispheres project to the same planar disk, so that claim would be false. No equator-rank statement is required.

## CP3: exact raw consumer and owned verification

Export literal named smoothness theorems and the rank theorem, then prove the two unchanged frozen propositions. Add an expanded original raw consumer and an all-owned gate (all generated/private declarations, standard-three-axiom closure, no new axioms/sorry/unsafe/partial/implementedBy). Preserve failed attempts, use official 4.35, record source/object/log/receipt binding, REPORT and exact host manifest. No original whole-compression theorem is claimed by this leaf.

## Actual simultaneous consumer and boundary condition

Bottom's CD `actual_incoming_rounded_compression_sphere/source/RoundedCompressionTarget.lean`, namespace `Poincare4D.ActualIncomingJointCollar`, target `actualRoundedCompressionSphereTarget`, uses the SAME sphere and coordinates in

```lean
jointCap c d ε β (θ (CompressionSphere.sh p),
  ell (CompressionSphere.sh p) • CompressionSphere.sxy p)
```

Its cap region has `|sh p| ≥ b` with `b>0`, so the rank theorem applies directly. The central/transition region with `|sh p|<b` uses its separately owned angular derivative θ′>0 plus the same inclusion argument. At the exact endpoints ±b, the profile author must use the actual vanishing derivatives of the globally smooth profiles on the closed constant sides; neither author may invent an open constant germ there. This helper does not construct profiles, ambient collar, global sphere immersion, orientation, separation, or an algebraic dual.

Mathematical source: the coordinate leaf of the actual compression construction sourced to Freedman (1982), Lemma 4.2, p.388, as recorded in the unchanged original CompressionSphere report. Here the mathematical calculation is native differential geometry on the standard sphere, not an assumption that a continuous compressed map is immersed.
