# Native ExitData handoff

Status: both frozen targets author-proved; actual ALL 20 std3/safety and both exact literal gates PASS, 196 receipt/source checks PASS; proof commit `2944e275b999fdb6c9de3f1b85288e1587a144a3` (exact 90-file manifest). The exact actual gate and receipt results are in VERIFICATION.json. No shared Git index was used during proof development.

## Consumer APIs

Import `OriginalExitMain` from this scope's objects directory, preceding the preserved environment/environment.json LEAN_PATH. Namespace: `Poincare4D.ActualNativeExitData`.

`exists_exit_data_of_interior` / `nativeExitDataTarget_holds`: arbitrary complex-model source and arbitrary target model J. The selected source point is interior. Disk smoothness is localized to MDifferentiableAt at q. Output is the original `ManifoldArcRealization.FiniteFamilyDiskClearing.ExitData`, with chart restricted to the given U, chart.symm 0 = gamma 0, and injective parameter derivative. No target Boundaryless or target-global chart is assumed.

`exists_exit_data_native`: original E2 source model, changed to the already-existing sphereComplexModel without changing the source space or source atlas. Takes actual sheet and lifted-boundary derivative injectivity, and derives the model-adapted immersion inputs.

`actual_original_round_exit_data` / `originalRoundExitDataTarget_holds`: for the original W/E/A/gammaL/gammaR, a ProtectedGenericDisk B, RichBoundaryGeometry W, alpha smooth off roundCorners, alpha equal to roundLensFormula on the whole closed unit disk, and injective fderiv alpha (-I), yields:

```lean
∃ d : ExitData (I := sphereComplexModel) (J := JFour)
  (normalSlice O T a) (roundDiskMap B.beta α) (-Complex.I),
  d.chart.source ⊆ U ∧ d.chart.symm 0 = γL (1/2) ∧
  Function.Injective (mfderiv 𝓘(ℝ, ℂ) JFour d.param 0)
```

U is any open subset of the unchanged CellBoundary 3 containing gammaL(1/2). For an unrestricted endpoint producer use U = univ. All original sheet uniqueness, actual curve regularity, exact boundary germ, actual disk local smoothness and tangent noncontainment are proved in this scope from the stated suppliers.

The round source existence theorem supplies alpha and the required exit rank because -I lies on the unit sphere and is not a round corner. No inverse-function-theorem clock extension is needed: the existing source-axis chart supplier directly accepts the clocked regular curve and constructs a genuine two-dimensional chart.

## Next mathematical boundary

This delivers the missing native/original lower ExitData. Combining it with the actual StartData and original round preparation is subsequent consumer work. It does not deliver the clearing isotopy or an embedded Whitney disk, DET, infinite Casson, handle cancellation or the full original theorem. No target JFour.Boundaryless was assumed.

## Reproducible bounded checks

Use `python3 environment/build.py MODULE` from this scope for one owned module only. Source order: NativeExitTarget; NativeExitCore; NativeExitMain; NativeExitModel; OriginalExitTarget; OriginalExitCore; OriginalExitMain; NativeExitRaw; ExitProbe; AuditNativeExit. `python3 verify_recorded_evidence.py` checks actual current receipts and preserved failures without rebuilding suppliers. Do not repeat the old bank or mutate supplier scopes.
