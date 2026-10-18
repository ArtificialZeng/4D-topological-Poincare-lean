# Fully marked actual co-core ball pair

**FINAL AUTHOR PASS**, one frozen source / 19 public declarations, official Lean 4.35.0. Final imports use only canonical 456 and its verified dependencies; no raw proof dependency remains. No canonical, reference, configuration, or earlier frozen proof source was edited.

Namespace: `Poincare4D.CocoreMarkedBall`.

`standardSphereDisk negative w` is the actual inverse stereographic chart at the fixed pole `CocorePuncturedChart.pole`, evaluated at the one fixed linear-isometry coordinate `CocorePuncturedChart.coordinates w`. The pole does not depend on the sign. The same `(1,I)` complex linear isometry is used in the actual target disk chart. `standardDisk` includes this very sphere value into the genuine closed Euclidean three-ball. Its actual closed embedding and complete sphere-boundary membership are proved, including the original closed normal-disk edge.

`exists_ballComparison negative` applies the already proved `SphereDiskExtension.exists_ball_homeomorph` with source and target pole both that same concrete pole, actual radius `ExplicitPeriodicTube.radius negative`, and the actual `CocorePuncturedChart.chart`. All hypotheses are discharged by the previously proved natural facts: radius positivity, full closed-disk inclusion in the actual source and exclusion of the pole from the actual disk image. No chart, source inclusion, avoidance, homeomorphism, tameness or desired disk comparison is an extra input.

The chosen actual ball self-homeomorphism satisfies `ballComparison_disk`, pointwise on every original disk parameter; its inverse satisfies `ballComparison_symm_disk`. Composing it with the existing genuine whole co-core ball parameterization gives

`markedBall negative : closedBall (0 : CocoreBall.E3) 1 ≃ₜ Cocore`.

Its exact marked equations are:

- `markedBall_disk negative w`: `markedBall negative (standardDisk negative w) = tubeCutDisk negative w`.
- `markedBall_symm_disk negative w`: the reverse equation, retaining the same complete parameter `w`.
- `image_standardDisk negative`: the entire standard disk image equals the entire actual disk image.
- `preimage_tubeCutDisk negative`: the whole ball preimage of the actual disk image is exactly the standard disk image.

`standardDisk_mem_sphere`, `markedBall_disk_mem_boundary`, `range_standardDisk_subset_sphere`, and `image_standardDisk_subset_boundary` give the complete marked disks' boundary membership on both sides. These statements concern the full closed disk, rather than just its center, boundary circle, or an unmarked equality of ranges.

The preliminary development freshly rebuilt the raw actual chart and the two generic spherical-extension sources, then checked the consumer. The final migration changed only the two imports to canonical modules; its proof body was compared byte-for-byte to the direct-development body. The final author gate freshly recompiles only the final canonical-import source and every public declaration.

Evidence: `evidence/verification.json` records fresh whole-source exit 0 with empty diagnostics; all 19 public queries use only `propext`, `Classical.choice` and `Quot.sound`; 5,150 actual import-header sources and 5,186 tracked source/configuration/provenance hashes remain unchanged; exact freeze match; no forbidden tokens or unresolved imports. Exact commands, queries, logs, environment, before/after hashes and the fresh object are retained. `precanonical-source.json` records the import-only migration comparison. Repeat with `python3 research/cocore_marked_ball/verify.py` from the workspace root.

This is an actual marked ball-pair comparison to a fixed stereographic disk. It is not yet a comparison to the standard flat end face, a proof that the full joining union is D³, a standard ambient placement of the feet and cylinder, a preferred longitude or Kirby zero-framing statement, or Casson-handle standardness. Those are separate geometric obligations.
