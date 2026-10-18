# Actual S3 half-space charts at cut-tube endpoint edges

Status: **FINAL author PASS**, frozen three-source batch, all normal canonical479 dependencies. Three fresh complete source checks have empty diagnostics; all 23 public declarations use only the standard three axioms. 5,232 actual import-header sources and 5,269 tracked records are hash-stable. Independent peer review is separate.

The intended terminal is `CutSeamEdgeChart.exists_edge_halfSpace_chart`: for either sign, either endpoint, and every original complex parameter on the closed normal disk's edge, it constructs an actual `OpenPartialHomeomorph S3 ((ℝ×ℝ)×ℝ)` containing the real endpoint in its source, carrying that point to zero, and satisfying whole-source membership in the actual `range sphereBall` exactly when the second flattened coordinate is nonnegative.

The construction compares the actual open embedding from `localizedSource` into S3 with its actual underlying spatial coordinates, then composes the actual change from `parameterMap` to `flatMap`. Open partial composition automatically restricts to the shared valid domain. It consumes the separately proved full geometric union predicate; no desired local-flatness/half-space/coordinate identity is inserted as a new hypothesis in the terminal.

Sources:

- `OpenCoordinateComparison.lean`: genuine two-open-maps comparison.
- `CornerFlatteningCoordinates.lean`: actual corner change of coordinates and complete nonnegative-coordinate predicate.
- `CutSeamEdgeChart.lean`: proved actual endpoint half-space chart consumer, normal canonical imports only.

No frozen canonical or reference source, project configuration, or delivered archive is modified. A frontier/interior consumer and global bicollar construction are outside this batch's scope.
