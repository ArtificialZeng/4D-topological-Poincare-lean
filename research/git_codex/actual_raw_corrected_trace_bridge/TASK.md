# Actual raw/corrected full-trace bridge: proof or model obstruction

Attack the exact original `ActualGeometricControlContract.RawCorrectedFullTraceQuestion s m t`: produce parent `P`, child maps `C k` and the SAME per-port trace maps `a k`, satisfying all three whole original equations. Original spaces/maps remain read-only. No desired P, ambient extension, framing equivalence or smallness certificate may be assumed.

Original equations:

```lean
P (FiniteKinkPlumbing.outerMark s z) = FiniteCorrectedOuterMark.correctedMark s z
C k (FiniteKinkPlumbing.outerMark (t k) z) =
  FiniteCorrectedOuterMark.correctedMark (t k) (a k z)
P (FiniteKinkActualChildren.attachMap s m k z) =
  CoreFramedTubeBridge.explicitAttachMap s m k (a k z)
```

First compute `n=1` for both original signs using `correction = -2 * signed sum`: false→-2 and true→+2. Retain the entire closed normal disk/rim in the marking equation and the original center circle. Compile the first actual calculation immediately.

The child leg can be solved without conditions by `C k = refl`, `a k = markingTwist(t k).symm`. With that choice, constructing parent P sending the raw generator attachment to `inverseTwistedAttachMap` is sufficient, not claimed equivalent to the original unrestricted problem.

Unknown: whether the raw parent marking can be changed by a self-homeomorphism of the original plumbed space, simultaneously with the raw-generator/explicit-generator neighborhood change. Coordinate winding relative to the existing core alone does NOT refute arbitrary P, which need not preserve that core or normal projection. A genuine obstruction must use an invariant forced by the original pair, e.g. a verified boundary-exterior peripheral calculation. Conversely, an even ±2 twist alone does NOT prove ambient extensibility.

The actual raw tube is selected from `BoundaryPeriodicTube`, while the corrected explicit tube is a literal `BoundaryPeriodicFamily` parametrization. Their center circles agree, but whole tubes/framing are not definitionally identical. Existing `reparamHomeomorph` only compares to inverse-twisted explicit legs; that gap must be solved, not renamed.

Consumer: recognition of original raw finite kinky towers in the actual corrected filling model before Mitosis/Thm5.1 geometry. This is a question about this precise model bridge, not a verdict on Freedman's theorem. No unrelated extension API, weaker target, or library scan. Only this new scope writes; official435 new-source compilation/audit; root owns Git.
