import RemainingManifoldTasks
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ManifoldRelativeTarget, `ChartCoordinateExtension,
    `CompactImmersionStability, `ChartRelativePasting, `ChartSupportedReplacement,
    `FiniteNativeChartCover, `ChartPatchSmoothing, `RelativeReplacementComposition,
    `ChartInteriorControl, `ManifoldRelativeConsumer, `RemainingManifoldTasks,
    `AuditManifoldRelativeImmersion]
  for n in #[
    `Poincare4D.ManifoldRelativeImmersion.chartSupportedSmoothTarget_holds,
    `Poincare4D.ManifoldRelativeImmersion.chartSupportedImmersionTarget_holds,
    `Poincare4D.ManifoldRelativeImmersion.chart_patch_smoothing,
    `Poincare4D.ManifoldRelativeImmersion.finite_native_chart_cover,
    `Poincare4D.ManifoldRelativeImmersion.finite_chain_replacement,
    `Poincare4D.ManifoldRelativeImmersion.chartPath_interior,
    `Poincare4D.ManifoldRelativeImmersion.exact_raw_chart_patch_smoothing,
    `Poincare4D.ManifoldRelativeImmersion.exact_raw_chart_immersion,
    `Poincare4D.ManifoldRelativeImmersion.original_raw_finite_cover,
    `Poincare4D.ManifoldRelativeImmersion.empty_raw_modification] do
    let some (.thmInfo _) := env.find? n | throwError "Missing actual local/cover/empty theorem: {n}"
  for n in #[
    `Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget,
    `Poincare4D.ManifoldRelativeImmersion.nativeInteriorChartTarget,
    `Poincare4D.ManifoldRelativeImmersion.finiteManifoldSmoothingTarget,
    `Poincare4D.ManifoldRelativeImmersion.finiteManifoldImmersionTarget] do
    let some (.defnInfo _) := env.find? n | throwError "Open target must remain a definition: {n}"
  unless (env.find? `Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget_holds).isNone do
    throwError "This partial packet must not claim a full raw Final"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditManifoldRelativeImmersion
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditManifoldRelativeImmersion
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert modName (counts.getD modName 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditManifoldRelativeImmersion then throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`Poincare4D.CoreReembedding.ContinuousWhitneyFilling.exists_smooth_relative_filling, `ContinuousWhitneyFilling),
    (`Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_small_preserving_compact, `RelativeWhitneyImmersion),
    (`Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_relative_immersion, `RelativeWhitneyImmersion),
    (`Poincare4D.CoreReembedding.RelativeWhitneyFilling.exists_interior_cutoff, `RelativeWhitneyFilling),
    (`Continuous.exists_contDiff_approx, `Mathlib.Geometry.Manifold.SmoothApprox)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original API: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original API replaced: {n}"
  for (n,c) in #[
    (`Poincare4D.ManifoldRelativeImmersion.euclidean_repair_preserving_compact,
      `Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_small_preserving_compact),
    (`Poincare4D.ManifoldRelativeImmersion.euclidean_repair_preserving_compact,
      `Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_relative_immersion),
    (`Poincare4D.ManifoldRelativeImmersion.chartSupportedSmoothTarget_holds,
      `Poincare4D.CoreReembedding.ContinuousWhitneyFilling.exists_smooth_relative_filling),
    (`Poincare4D.ManifoldRelativeImmersion.chartSupportedImmersionTarget_holds,
      `Poincare4D.ManifoldRelativeImmersion.euclidean_repair_preserving_compact),
    (`Poincare4D.ManifoldRelativeImmersion.chartSupportedImmersionTarget_holds,
      `Poincare4D.ManifoldRelativeImmersion.chartPaste_injective_at),
    (`Poincare4D.ManifoldRelativeImmersion.chartPaste_replacement,
      `Poincare4D.ManifoldRelativeImmersion.chartPath_continuous),
    (`Poincare4D.ManifoldRelativeImmersion.chart_patch_smoothing,
      `Continuous.exists_contDiff_approx),
    (`Poincare4D.ManifoldRelativeImmersion.chart_patch_smoothing,
      `Poincare4D.ManifoldRelativeImmersion.chartPaste_replacement),
    (`Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans,
      `ContinuousMap.Homotopy.trans),
    (`Poincare4D.ManifoldRelativeImmersion.finite_chain_replacement,
      `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans),
    (`Poincare4D.ManifoldRelativeImmersion.chartPath_interior,
      `Poincare4D.ManifoldRelativeImmersion.inverse_chart_interior),
    (`Poincare4D.ManifoldRelativeImmersion.exact_raw_chart_patch_smoothing,
      `Poincare4D.ManifoldRelativeImmersion.chart_patch_smoothing),
    (`Poincare4D.ManifoldRelativeImmersion.exact_raw_chart_immersion,
      `Poincare4D.ManifoldRelativeImmersion.chartSupportedImmersionTarget_holds),
    (`Poincare4D.ManifoldRelativeImmersion.original_raw_finite_cover,
      `Poincare4D.ManifoldRelativeImmersion.finite_native_chart_cover),
    (`Poincare4D.ManifoldRelativeImmersion.empty_raw_modification,
      `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_refl)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual theorem: {n}"
    unless info.value.getUsedConstants.contains c do
      throwError "Proof omits required actual producer: {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "MANIFOLD_RELATIVE_IMMERSION_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "MANIFOLD_RELATIVE_IMMERSION_LOCAL_CP1_NATIVE_COVER_CONSUMERS_PASS"
  liftIO <| IO.println "FULL_RAW_MANIFOLD_RELATIVE_IMMERSION_TARGET_REMAINS_OPEN"
