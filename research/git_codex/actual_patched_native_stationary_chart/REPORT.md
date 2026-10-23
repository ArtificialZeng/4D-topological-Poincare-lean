# Same patched stationary chart in the original manifold

PROVED: `Poincare4D.ActualPatchedNativeStationaryChart.patchedNativeStationaryTarget_holds`. The SAME Fs composed with the SAME Φ gives a native partial diffeomorphism and its entire source has the complete original stationary range iff. A uniform closed-axis box is produced. Actual chart target membership is used before applying Φ.right_inv. InjOn on the compact axis is derived from full original fibers; it is not added as a premise.

Reuses `patchedNativeBandChartTarget_holds` (6fda28c3d) and `localNativeStationaryChartCleanTarget_holds` (60cf09e52); imports the original boundary-band definitions (59dd1d641) and physical-band library (4a1ba78f3). No suppliers rebuilt. Four final modules pass with zero warnings, ALL4/private0/generated1 and standard axioms only. Exact raw telescope and frozen target type checked by Lean.

Audit001 failed solely because its name lookup said Pair instead of Chart. Audit002 fixes that spelling; no mathematical source or target changed. Failed receipt and source snapshot retained. Author mechanical gate only; not independent semantic acceptance. Original application is the next assembly: open geometry and full original fibers must be supplied from the same witnesses. No embedded Whitney disk, DET, Casson standardness, actual cancellation or Poincare completion follows yet.
