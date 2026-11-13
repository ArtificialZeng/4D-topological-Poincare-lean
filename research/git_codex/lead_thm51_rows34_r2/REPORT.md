# LEAD-CX-ROWS34-R2

Claude leads. This package freezes statements for independent review. Theorem 5.1 and the original `poincare_4d_topological` remain incomplete. No revised deep target is proved.

## Delivered statements

`PLAN.md` accounts for all ten revision-1 targets and gives the Freedman page and OCR lines. The three mathematical modules are frozen by `TARGET_FREEZE.sha256`.

- `R34Row3R2` uses the imported `SpinesR3Assembly.finiteSpines`. The old meridian, inclusion-isomorphism and avoidance statements retain their auxiliary roles. `row3OutputTarget` supplies nullhomotopy data.
- `torusTransverseOnceTarget` replaces parameter counting with a properly parametrized extended-core surface and a transverse oriented single sheet intersection. Its extended core is the particular third-stage core plus its connecting cylinder, with the lower spine deleted. The parametrization is a proper immersed open disk with exactly that image. Different core components have separate duals.
- `Row3AlgebraicDualOutput` supplies immersed spheres, finite transverse intersections and the Kronecker group-ring pairing with all extended-core components. Its `from_compression` field relates each immersed sphere by homotopy to the actual defined `TorusCompression.sphere`. Regularization at the continuous surgery sphere’s seams remains an explicit obligation. `torusCompressionBridgeTarget` explicitly leaves regularization and algebraic duality open.
- Every row-4 geometric consumer takes `G` and the explicit block pin. Output towers also carry the pin. 
- `theorem42Target` uses `BasedImageContainment`. `CommonWordSystem` fixes one ambient basepoint, one free-group identification, component anchors and whiskers before quantifying over loops. Each new upper component maps into a fixed old upper component. The actual root meridian reads as the distinguished X letter, while the old upper image generates the Y subgroup. `basedContainmentNoLinkingTarget` leaves the auxiliary free-loop consequence as a separate open statement.
- `EmbeddedShadowAnnulus`, `EmbeddedShadowCollar` and `embeddedShadowTarget` retain the earlier embedded-shadow role at F1354–1369. `ImmersedCleanCollar` represents corrected immersed annuli at F1369–1378, with the same shadow boundary, transverse Kronecker torus incidence, disjoint annulus images, immersed geometric spherical duals and pi1-negligibility of the annulus union in the actual collar.

## Intersection definitions and choices

No ready-made oriented immersed-surface/group-ring intersection interface was located among the supplied imports. `R34IntersectionDefs` therefore supplies a local interface from Mathlib primitives.

`OrientedCharts` requires smooth coordinate transitions with positive real Jacobian determinant. `ImmersedSurface` requires smooth real rank-two local parametrizations. `TransverseAt` requires a nonzero determinant of the ordered pair of tangent planes in one ambient chart. The sign is derived from that determinant. `FiniteIntersections` enumerates every intersecting parameter pair exactly once. `groupRingPairing` sums the resulting signed actual fundamental-group labels in `MonoidAlgebra ℤ (FundamentalGroup X base)`. Each label comes from source access paths and one fixed surface whisker.

The containing root handle supplies intersection charts across finite-stage boundaries. The group-ring paths remain in the original complement. Corrected annuli have smooth extensions across both boundary circles into the root handle. `RootChartsCompatible` ties the clean-collar charts to the consumer's rounded `SmoothStage` by smoothness and an invertible four-dimensional differential. These are explicit geometric inputs to be constructed.

The compiled honest example consists of two nonconstant coordinate planes in `ℂ × ℂ`, each of real rank two, with exactly one transverse crossing. Their ordered intersection determinant is positive. `coordinatePlaneSingle`, `coordinatePlaneIntersections` and `coordinatePlaneSign` check those assertions. The sanity module also instantiates `coordinatePlanePairingExample` using straight source access paths, giving a concrete group-ring sum with one positive transverse term. No algebraic-dual or reembedding target is discharged by this example.

The clean-collar target covers one collar and all its fifth-stage ports. A compatible iterated collar chain is a further open construction.

## Named OPEN bridges from review item 5

| Named obligation | Frozen form and remaining content |
|---|---|
| `visibleInfiniteBridgeTarget` | Prop in `R34Row3R2`. Every visible-positive finite prefix needs an infinite nonterminal extension, a homeomorphism of the finite carriers, preservation of every low spine and the actual linking circles. No producer is supplied. |
| `terminalReductionTarget` | Prop in `R34Row3R2`. The visible-positive row-3 statements must extend to arbitrary finite prefixes, including terminal branches, with their prescribed circles, inclusion map and dual output. This records the row-3 reduction only. |
| `TerminalRow4Reduction` | OPEN statement in prose. Extend the row-4 conclusions to the finite geometric inputs with terminal branches by a branchwise reduction preserving agreement, root marking and the negligible-complement map. The frozen `GeometricTower` requires positive counts at every visible vertex. The existing definitions have no terminal finite-geometric input or branch-pruning/reassembly interface for this reduction. A full Lean Prop is deferred to that interface design under the lead. |
| `rootNormalizationTarget` | Candidate-specific Prop in `R34Row4R2`, taking pinned old/new towers, a setwise-boundary candidate, equal root counts and first-core agreement. It asks for a pointwise marked presentation with the same image and first-core agreement. No universal normalization theorem is asserted. |
| `connectedExteriorNormalizationTarget` | Candidate-specific Prop in `R34Row4R2`, asking that the actual exterior be path connected. The construction must supply this additional normalization. Connectedness requires its own producer in the actual construction. |

Further OPEN producers include geometric coverage of pinned `GeometricTower`, realization of the common word system from Freedman's dual three-manifolds, the extended-core parametrizations, surgery regularization, Lemma 3.1, the iterated collar chain, the homeomorphism from `CylinderSphere` to the sphere model used by the geometric-dual supplier, moved-core neighborhoods, the Norman/framing steps and the Addendum to Theorem 3.2.

A supplied term of `SmoothStage` or `GeometricTower` and non-vacuity of the quantified input class remain open in this package.

## Sanity and negative probe

`R34R2Sanity` checks equality against the actual imported official spine constant, the review's block-pin adapter with the revised auxiliary target and consumer inputs, the accepted torus avoidance supplier, and the accepted second-meridian supplier with its explicit infinite nonterminal hypothesis. It also checks the linear-tree filling, transverse coordinate-plane examples and the retained shadow-record type.

`dev/probe/runs/019-FalseVariant/` archives the deliberately false sign variant. Its proof reduces to `False` and exits 1. The probe remains outside the official mathematical modules.

## Verification

Final official receipts and audit totals are recorded in `HANDOFF.md`. All official builds use the prepared runner with the 240-second and 8-GiB watchdogs. Superseded successful statement snapshots remain in `build/`.

`R34R2Audit` throws on a changed freeze hash, a missing module or declaration, a disallowed owned declaration, any unsafe/partial declaration in the mathematical constant closure, an unknown closure constant, or an axiom outside `propext`, `Classical.choice`, `Quot.sound`. The closure includes types, bodies, constructors and recursor rules. The audit also checks the Prop-valued target definitions, absence of target-producing theorems in the frozen modules, consumer pins and the intersection/duality/collar dependencies.

All writes were confined to this scope. No Git mutation, installation, environment edit, sub-agent or network access occurred. Revision-1 sources and other scopes remain read-only inputs.


Final official results are `R34IntersectionDefs-001`, `R34Row3R2-003`, `R34Row4R2-004`, `R34R2Sanity-002` and `R34R2Audit-001`, each exit 0. All 11 official attempts succeeded. The final audit reports 443 owned declarations, closure 83,166 and 18 target definitions, with exactly the three standard axioms. The 25 task probes include seven nonzero exits, with the deliberately false variant included in that count. Failed development probes are archived. No module reached either strike cap. Source snapshots, current sources, objects, logs and freeze digests were checked against the receipts.
