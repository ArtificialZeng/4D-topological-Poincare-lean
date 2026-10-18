# Actual integer twists of the finite outer solid torus

`FiniteOuterTorusTwist.lean` transports the **existing** reference smooth integer twist `DifferentialGeometry.Topology.Manifold.closedSolidTorusTwist` through explicit disk and circle homeomorphisms. It does not redefine the integer twist, assign a framing to an attaching map, identify a preferred longitude, or prove any zero-framing statement.

The reference reused verbatim is `stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/ClosedSolidTorusTwist.lean` (its hash is pinned in `source-freeze.json`). Its underlying model is `ClosedCell 2 × Circle`; the new disk coordinates are the actual map `x ↦ r • Complex.orthonormalBasisOneI.repr.symm x.val`, with the explicit inverse. `phaseCoordinate` is the existing period-one `AddCircle.homeomorphCircle one_ne_zero`.

The 29 public declarations establish:

- `productTwist r hr m` is an actual homeomorphism on `loopCircle × closedBall (0 : ℂ) r`, for every positive `r` and every integer `m`.
- It preserves the first coordinate and multiplies the actual complex normal coordinate by `phaseCoordinate z ^ m`. On a real representative `t`, that multiplier is exactly `Circle.exp (m * (2 * π * t))`.
- The entire central circle is fixed pointwise. Normal length and hence the normal-disk boundary are preserved. The inverse is the negative integer twist, and successive twists satisfy the integer addition law.
- `outerTwist n m` is the corresponding actual homeomorphism of `FiniteKinkPorts.OuterTorus n`, including `n = 0`. It keeps the actual sphere point unchanged, not just its circle coordinate. Its normal disk is retained without rescaling, and all the preceding identities are proved in these actual coordinates.

The proof of `diskModel_rotation` is a compatibility calculation with the existing `closedDiskRotation_complex`; continuity and invertibility of the twist come from conjugating the reference diffeomorphism. The extra identities are derived from its actual coordinate formula. No desired twist, embedding, framing, or homotopy data are accepted as input fields.

## Verification

From the repository root:

```
python3 research/finite_outer_torus_twist/verify.py
```

The verifier uses official Lean 4.35.0, freshly compiles the entire new source into its own object directory, and checks all 29 public declarations with `#print axioms`. It hashes the complete recursively resolved actual source-header import closure and configurations before and after, checks the frozen source and reused-reference hashes, and rejects proof placeholders and unresolved imports. Results and commands are in `evidence/verification.json`; the complete public query file is `evidence/AxiomAudit.lean`.

The missing reference dependency was built using the targeted command `lake build DifferentialGeometry.Topology.Manifold.ClosedSolidTorusTwist`, which succeeded (2665 jobs). Its legacy module-import warnings are distinct from the new source gate, whose complete source diagnostics must be empty. No reference source or canonical source was edited.

An author gate is not an independent peer review. No independent-review claim is made in this README.
