# Partial native prescribed-germ handoff

FULL RAW TARGET OPEN. Preserve SmoothPrescribedGermTarget.lean byte-for-byte.
Its recorded SHA is724aca207e3b9a9a13fd11ce40a0077358e2650b88b314b59c8270bf5aca39e2.
No full `_holds` proof or conditional full-target success wrapper is exported.

Actual proved APIs, namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm:

* OriginalCornerFields: originalZeroField_smooth/originalOneField_smooth,
  originalZeroField_axes/originalOneField_axes, edgeCurve_zero_corner/one_corner.
* ActualMiddleSmooth: middleNative_smooth for BOTH literal native middle curves.
* AnchorSupportGerms: actual_corner_equality_room from actual fitting + G.outside_germ.
* LiteralAnchorValues: prescribed_zero_anchor/one_anchor/middle_anchor, SAME G/theta.
* CornerPullbackGerms: zeroSourceField_smoothAt/oneSourceField_smoothAt in ACTUAL B' fibers.
* MovingCornerCoefficients: actual D' smooth coefficient germs and literal disk-coordinate equation.
* CornerAnchorCoefficients: zero_anchor_coefficient/one_anchor_coefficient for ALL
  four corner segments, including vertices; exact original prescribed coefficient values.
* ActualCoefficientMargin: prescribedCoefficient_continuous/nonzero/uniform_margin.
* ActualContinuousExtension: prescribedCoefficient_continuous_extension on the WHOLE actual Frontier.

Next genuine missing leaf: smooth SAME D' coefficient along each actual middle
edge, extended as SCALAR coefficients into a real ambient source strip. Native
middle-curve smoothness and its literal theta value are proved; do not mistake
these for the missing strip coefficient germ. Then finite anchor-germ gluing,
existing relative approximation, new native section/open nonzero room, and explicit
joint relative nonzero homotopy remain. See REPORT.md for the precise missing
proposition and verified source geometry.

ALL46 -> ALL63 -> ALL65, standard3/safety. This is partial CP1 progress; full CP1
and task CP2 remain OPEN. All failed source/log/receipt history is retained.
No Git/models/foreign edits. Root commits after this writer exits.
