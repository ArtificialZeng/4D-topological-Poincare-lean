# Actual boundary port flowboxes

Frozen `Poincare4D.BoundaryPortFlowbox` constructs actual open embeddings from explicit open subsets of `(Real × Real) × Real` into the actual plumbing boundary.

The planar L-corner map is `((t+abs(t)+u)/2, (t-abs(t)-u)/2)` with proved inverse `(x+y, x-y-abs(x+y))`. Reflection in the first coordinate chooses the two actual port sides. Translation to imaginary height `portRadius` and the actual short normal-phase window give exact product coordinates. Restriction is by the actual seam annulus; the source is proved open, contains the origin, and contains the explicit box `abs(t),abs(u)<width/4`, `abs(v)<pi`.

The map composes with the proved actual boundary seam open embedding. Its full transverse lower-tube realization and upper outside-piece coordinates are stated exactly, including the actual signed swap on the right port. Membership retains both annulus inequalities and the actual angular window. No unrestricted strip through a deleted hole is asserted.

The central-section theorems identify the original left radial path for parameter `<1/4`, the original signed right radial path for parameter `>3/4`, and both near-end portions of the original outside boundary path. The right radial identity uses the actual signed swap and canonical seam coordinates, including in the conjugating case. At the origin the map equals the actual marked port point.

Scope: these are local flowboxes at the two L-corner joins. No periodic disk neighborhood, equality of disk-face transitions with the other flowboxes, global solid torus, framing, or infinite handle-tower theorem is assumed or asserted.

Lean 4.35.0-rc3 build: 3426 jobs, exit 0, zero warnings. All 60 public definitions and theorems were audited and use only `propext`, `Classical.choice`, `Quot.sound` (or no axioms). Source SHA256: `8144605e1afea1724d8d726f96222e6748468d23f352a5e43b37a72bc8100810`. See `verification.json`, `build.log`, `axioms.log`, and `research/BoundaryPortFlowboxAxiomAudit.lean`.
