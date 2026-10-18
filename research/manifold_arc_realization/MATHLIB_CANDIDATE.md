# Independent library candidate: compact-core inverse charts

The smallest immediately useful candidate is **gluing local diffeomorphisms near
a compact injective core**, followed by its compact-arc application. The present
four-dimensional disk-clearing tree should not be proposed as one Mathlib
contribution. It is application-specific and its local-exponential closure is
not currently Mathlib-only.

## What already exists

Local audit pin: Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Required step | Existing source/API | Consequence |
|---|---|---|
| Compact-core injectivity extends to an open neighborhood | `Mathlib/Topology/Separation/Hausdorff.lean:258`, `Set.InjOn.exists_isOpen_superset` | Do not propose or reprove this as new. |
| A compact set in an open metric set has one positive closed thickening | `Mathlib/Topology/MetricSpace/Thickening.lean:426`, `IsCompact.exists_cthickening_subset_open` | The uniform normal radius is an existing short corollary. |
| Local diffeomorphism and smooth local inverse structures | `Mathlib/Geometry/Manifold/LocalDiffeomorph.lean:85,184` | Existing native structures should be reused. |
| Euclidean inverse function theorem | `Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean`, `HasStrictFDerivAt.toOpenPartialHomeomorph` | The analytic inverse theorem is already available. |
| Smooth bundle metric and smooth inner products | `Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean` | Metric evaluation is available; geodesic flow is not thereby supplied. |

The live official [local-diffeomorphism documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/LocalDiffeomorph.html)
was also checked on 2026-10-17: it still lists injective local diffeomorphisms
being diffeomorphisms to their images, and the manifold inverse-function bridge,
among its TODOs. This is evidence for a candidate API gap, not a repository-wide
proof that no equivalent combination exists.

## Exact small candidate and provenance

The qinz reference already proves, with only Mathlib imports,
`IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn` and
`IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact` in
`stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/PartialDiffeomorph.lean:67,139`.
The compact statement assumes local diffeomorphism on compact nonempty `K`,
injectivity on `K`, and a Hausdorff target; it returns one actual partial
diffeomorphism whose source contains `K` and whose whole forward function is
the original function. This is the minimal **project-independent** piece used at
`LocalExponentialArc.lean:159`. It is existing reference work, not a new theorem
discovered here. Any extraction/upstream proposal must preserve author/license
credit and agree with Mathlib's preference concerning its currently auxiliary
`PartialDiffeomorph` structure; a diffeomorphism between open subtypes may be the
preferred public formulation. No PR has been opened.

The reference's `Topology/Manifold/InverseFunction.lean:20,33` is another small,
Mathlib-import-only bridge worth auditing with that candidate. It should be
reviewed as a separate API addition, rather than importing the whole geodesic
development.

## What the completed arc result adds, and what blocks a standalone submission

`LocalExponentialArc.lean:21–169` constructs the genuine local exponential along
a compact arc, derives its derivative (velocity plus the three actual normal
columns), proves local invertibility, and applies the compact-core theorem.
The ambient manifold need not be compact or complete. This application has an
actual successful nine-source consumer chain and 22 standard-axiom checks;
`NONCOMPACT_REPORT.md` states the exact validation scope.

It still depends on qinz's local geodesic/exponential theory and smooth parallel
transport, as well as the project's four-dimensional transverse-frame
construction. The necessary metric identities were source-preservingly
extracted and compatibility-adjusted; `local-metric-extraction.json` records
their provenance. They are not newly claimed metric identities. The entire arc
theorem is therefore **not yet a self-contained Mathlib contribution**.

A later clean split would (1) upstream/audit the small compact-core inverse-chart
API; (2) formulate the arc argument for any dimension using a genuine smooth
local addition and a constructed smooth complementary frame; (3) independently
decide how much metric/parallel-transport infrastructure belongs upstream.
The local addition would be explicit reusable geometric input to that general
library theorem, not an assumed target tubular chart. This report does not
claim those generalizations have been compiled. The seven real-CLM compatibility
instances and the dedicated finite-disk family consumers are not proposed as
new mathematical contributions. Root's compact C1 immersion-stability work is
separate and is not duplicated here.
