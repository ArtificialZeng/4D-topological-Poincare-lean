# Same marked dumbbell: whole Euclidean chart

This is an author batch of two new research proof sources. It uses the normal canonical imports; no canonical, reference, configuration, or earlier frozen proof was edited. The source bodies are frozen in `source-freeze.json`. Independent peer review is still required before promotion.

## Files and actual interfaces

1. `OuterRadialCoordinates.lean` (19 public declarations): the closed outer domain `outerRegion={x:E3 | 1≤‖x‖}`, continuous actual unit direction and interval time, the strict time bound `<1`, the exact zero-time characterization, and injectivity of the combined radial parameters.
2. `DumbbellWholeChart.lean` (12 public declarations): the actual outside map, agreement at radius one, closed pasting to the full `wholeChart`, full injectivity, and openness for every open source subset by three-dimensional invariance of domain.

Namespace: `Poincare4D.DumbbellWholeChart`. Here `E3=CocoreBall.E3` and `S3=DumbbellExteriorLocalCollar.S3`, the same original ambient sphere.

- `wholeChart negative : C(E3,S3)`.
- `wholeChart_closedBall negative (x:ClosedUnitBall)`: its value equals `CutDumbbell.sphereBall negative x` point by point on the entire original unit closed ball.
- `wholeChart_sphere negative (x:UnitSphere)`: its value equals the original `CutDumbbell.sphereBoundary negative x` point by point.
- `wholeChart_outer`: at `‖x‖≥1`, the map is the actual exterior tube at unit direction `‖x‖⁻¹ • x` and time `1−‖x‖⁻¹`.
- `isOpenEmbedding_wholeChart negative`: a proved open embedding, not a supplied hypothesis.
- `image_closedBall` and `image_sphere`: exact image equalities for the original actual ball and marking.

The outer formula never divides by zero on its closed source domain. At radius one, the actual exterior collar's zero-section theorem agrees with the literal sphereBoundary parameterization. Cross-side injectivity uses the previously proved membership in the entire original ball iff exterior time is zero. Invariance of domain is applied separately to every open Euclidean source subset, and hence proves an open map; openness of the total range alone is not substituted for this step.

## Validation and scope

The official Lean 4.35.0 author fresh check is recorded in `evidence/verification.json`, with all 31 public declarations checked by `#print axioms`. The checker records the actual recursive import-header source closure, configuration hashes, source freeze, forbidden-token scan, diagnostics, and before/after equality. `objects/` are freshly generated author objects; they are not independent peer objects.

This batch proves the actual whole chart and complete original closed-ball marking. It does not itself assert an ambient sphere homeomorphism, complementary disk, simultaneous foot standardization, a Kirby framing, or the complete four-dimensional theorem. The Brown/complementary-disk consumer is owned by the parent/geometry branch.
