# The actual co-core as a Euclidean closed three-ball

The frozen source `CocoreBall.lean` proves the requested result for the existing actual

```text
ActualParentKirbyBridge.Cocore
  = Icc (-3:ℝ) 3 × closedBall (0:ℂ) GlobalSelfPlumbing.normalRadius,
normalRadius = 1/8.
```

It assumes no ball model, standard foot, local flatness, or framing statement. The namespace is `Poincare4D.CocoreBall`; the main APIs are:

- `homeomorph : Cocore ≃ₜ closedBall (0:E3) 1`, where `E3 = EuclideanSpace ℝ (Fin 3)`.
- `parameterization : closedBall (0:E3) 1 ≃ₜ Cocore`, its actual inverse.
- `homeomorph_mem_sphere_iff p`: the ball value lies in the unit two-sphere **if and only if** `height p = -3 ∨ height p = 3 ∨ ‖normal p‖ = 1/8`.
- `parameterization_boundary_iff`: the corresponding whole-source inverse statement.
- `tubeCutDisk_boundary`, `tubeCutDisk_mem_sphere`, and `range_tubeCutDisk_subset_boundary`: the **entire** existing closed normal-disk parameter of `GeneratorCocore.tubeCutDisk` lies in this boundary, for both plumbing signs.

The proof uses the actual ordered real coordinate homeomorphism `(h,z) ↦ (h,re z,im z)`. Its linearity is proved, and `norm_linearCoordinates_sq` verifies the Euclidean norm identity. The actual product cylinder is convex and compact, and its interior contains zero. Its image in `E3` therefore satisfies the hypotheses of Mathlib's proved `exists_homeomorph_image_interior_closure_frontier_eq_unitBall`. The source chooses an ambient homeomorphism from that theorem with its complete interior/closure/frontier contract, then restricts it to the closed actual cylinder. This use of choice selects a proved comparison, not an assumed geometric field.

`frontier_prod_eq`, `frontier_Icc`, and the actual complex closed-ball frontier prove the complete source boundary predicate. Ambient frontier transport gives the biconditional, including all product corners and closed disk edges. The existing literal formula for `tubeCutDisk_normal` is `normalRadius • Circle.exp (...)`, whose norm is exactly `normalRadius` for every allowed parameter, so the entire disk image is on the product boundary. No condition on its real or imaginary parameter is added.

This is a ball parameterization and a full boundary identification. The ambient comparison is selected by the proved convex-set theorem; it does not give prescribed coordinates for the cut-tube disk within the two-sphere. This batch does not prove standard placement of the co-core feet, local flatness of an additional ambient embedding, a dumbbell-gluing ball theorem, a Kirby framing comparison, or ambient isotopy.

## Reproduction and frozen verification

From the workspace root:

```text
python3 research/cocore_ball/verify.py
```

The final author gate PASS is recorded in `evidence/verification.json`: official Lean 4.35.0, fresh whole-source compilation with empty diagnostics, all **33** public declarations queried, no warnings, and only `propext`, `Classical.choice`, and `Quot.sound`. The actual header closure has **4,990** source files; **5,027** total source/configuration/manifest/checker hashes are unchanged. Forbidden tokens and unresolved imports are absent. `evidence/AxiomAudit.lean` contains all queries. Commands, environment, logs, before/after hashes, and fresh object hash are retained in `evidence/`.

Frozen source SHA-256: `d64431a027117d668b599463e757de6ad6aa08843d94a5c762ed66eed671548e`. Canonical dependencies were checked on the stable **442 / 7,464** baseline. No canonical, reference, or configuration source was edited. An independent peer review is still required; this README records the author gate only.
