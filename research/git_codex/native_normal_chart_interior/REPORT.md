# Whole native normal-chart target interior — author PASS

`Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior.morseNormalChart_target_interior`
proves that every point of the WHOLE target of any actual MorseNormalChart fiveModel g p lies in the
native interior of the literal capped cylinder. `morseNormalChart_ball_interior` immediately supplies
the full Rprime-ball hint for a new strip even when its numerical Rprime was hidden by its producer:

```lean
fun r hr x hx => NormalChartInterior.morseNormalChart_ball_interior (Dprime.chart r hr) hx
```

The stronger generic theorem applies to any open partial homeomorphism from real finite-dimensional
normed F to a space modeled on corner model I in E, provided finrank F=finrank E. It assumes no
interiority, differentiability, IsManifold, T2, or ambient Boundaryless. In the native specialization,
P needs only TopologicalSpace and ChartedSpace Euclidean4; the dimension equality is supplied by
fiveCoordinates.symm.toLinearEquiv.finrank_eq.

The proof restricts to the OPEN overlap of the Euclidean source and the preimage of the actual chartAt
source. The actual composite I∘chartAt∘e is continuous and injective there. The existing genuine
finite-dimensional equal-finrank invariance-of-domain theorem makes its image open in E. This open
image lies inside range I and contains the extended-chart coordinate, which is exactly the native
interior criterion. No invariance-of-domain theorem is reproved or assumed as a new axiom.

| Check | Status | Evidence |
|---|---|---|
| Generic topology and actual chart consumers | PASS | NativeNormalChartInterior-001, empty log |
| Sole ALL-owned axiom/safety/full-type gate | PASS | AuditNormalChartInterior-001, all 4 declarations, std3 |
| Independent semantics | NOT_REVIEWED | Author checkpoint only |
| Human expert | NOT_REVIEWED | No acceptance inferred |

The existing NativeNormalCharts/DG strip API was checked: its interiority is construction-specific;
this new result covers the entire target of an arbitrary actual chart. Only this new scope was written;
no old source, producer chain or build bank was changed. No cancellation, product, DET or original
Freedman completion is claimed. Exact statements and the scoped source manifest are preserved.
