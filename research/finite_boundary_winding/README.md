# Finite-kink boundary winding and actual count

This source reads the entire normal boundary value of an actual finite-kink push-off in the original outer marking. Its circular parameter is exactly `FiniteOuterCoordinates.circleCoordinate`; the positive radius is `outerRadius n`, with no reversed source orientation or chosen target phase.

`actual_push_boundary` proves the pointwise whole-normal-value formula in the original quotient. `normalAngle_boundaryMap` identifies those values with the already proved complex boundary-degree map. The native winding at the actual target basepoint therefore equals the complex normal index for a finite regular zero set.

The final formula is

    actual signed count = actual normal boundary winding + 2 * sum(kink signs).

The source proves both directions of the zero-count condition, and both directions of equality of counts versus equality of windings for two fields. The latter allows different nonzero constant hole values. It includes n=0; no positivity assumption on a boundary basepoint is introduced.

Natural hypotheses: continuity on the full source closed disk, bounded normal values, nonzero values on its outer circle, a common nonzero constant on every whole hole, a finite zero set, and differentiability with nonzero real determinant at each zero. These are the established normal-graph class, not an arbitrary ambient perturbation. The count is the genuine geometric image-point sum using the specified actual charts in the independently reviewed FiniteSignedCount source. Its separate strong actual-chart endpoint supplies the complete open germs under the same natural assumptions.

No preferred longitude, parent Kirby framing, ambient isotopy or general relative-intersection invariant is asserted. In particular the algebraic correction integer does not construct a finite corrected field; that remains a separate explicit construction.

The author gate recompiles all seven raw dependencies and this full source into fresh objects before checking every public declaration. Frozen source/dependency hashes and actual import closure are recorded in source-freeze.json and evidence/. Independent review is required before canonical integration.
