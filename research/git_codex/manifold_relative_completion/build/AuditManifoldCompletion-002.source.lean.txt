import ManifoldCompletionConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ManifoldCompletionTarget, `NativeInteriorCharts,
    `NativeRankCore, `FiniteConstraintReplacements, `FiniteChartPatches,
    `FiniteManifoldSmoothing, `FiniteManifoldImmersion, `ManifoldRelativeFinal,
    `ManifoldCompletionConsumer, `AuditManifoldCompletion]
  for n in #[
    `Poincare4D.ManifoldRelativeCompletion.nativeChartTarget_holds,
    `Poincare4D.ManifoldRelativeCompletion.finite_euclidean_chart_cover,
    `Poincare4D.ManifoldRelativeCompletion.isOpen_interior_immersed,
    `Poincare4D.ManifoldRelativeCompletion.compact_native_bad_rank,
    `Poincare4D.ManifoldRelativeCompletion.smooth_patch_with_constraints,
    `Poincare4D.ManifoldRelativeCompletion.immerse_patch_with_constraints,
    `Poincare4D.ManifoldRelativeCompletion.choose_chart_patches,
    `Poincare4D.ManifoldRelativeCompletion.finite_family_smoothing,
    `Poincare4D.ManifoldRelativeCompletion.finiteSmoothingTarget_holds,
    `Poincare4D.ManifoldRelativeCompletion.finite_family_immersion,
    `Poincare4D.ManifoldRelativeCompletion.finiteImmersionTarget_holds,
    `Poincare4D.ManifoldRelativeCompletion.rawTarget_holds,
    `Poincare4D.ManifoldRelativeCompletion.exact_original_target,
    `Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer,
    `Poincare4D.ManifoldRelativeCompletion.exact_empty_unsmoothed_core,
    `Poincare4D.ManifoldRelativeCompletion.actual_empty_family_immersion] do
    let some (.thmInfo _) := env.find? n | throwError "Missing actual theorem: {n}"
  let some (.thmInfo original) := env.find? `Poincare4D.ManifoldRelativeCompletion.exact_original_target
    | throwError "Missing original target consumer"
  unless original.type == mkConst `Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget do
    throwError "Original raw target was changed or extra hypotheses were added"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditManifoldCompletion
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing enumerated declaration: {n}"
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditManifoldCompletion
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
    if count==0 && m != `AuditManifoldCompletion then throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,m) in #[
    (`DifferentialGeometry.Manifold.interiorChart, `DifferentialGeometry.Topology.Manifold.InteriorChart),
    (`DifferentialGeometry.Manifold.mem_interiorChart_source_iff,
      `DifferentialGeometry.Topology.Manifold.InteriorChart),
    (`Poincare4D.ManifoldRelativeImmersion.euclidean_repair_preserving_compact, `CompactImmersionStability),
    (`Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_small_preserving_compact, `RelativeWhitneyImmersion),
    (`Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl.chartPath_preserves_finite_constraints,
      `FiniteChartRangeControl),
    (`Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl.exists_finite_chart_margin,
      `FiniteChartRangeControl),
    (`Poincare4D.ManifoldRelativeImmersion.chartPaste_replacement, `ChartRelativePasting),
    (`Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans, `RelativeReplacementComposition)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing actual supplier: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Supplier replaced: {n}"
  for (n,c) in #[
    (`Poincare4D.ManifoldRelativeCompletion.nativeInteriorChart,
      `DifferentialGeometry.Manifold.interiorChart),
    (`Poincare4D.ManifoldRelativeCompletion.nativeInteriorChart,
      `Poincare4D.ManifoldRelativeCompletion.fourCoordinateChart),
    (`Poincare4D.ManifoldRelativeCompletion.fourCoordinateEquiv,
      `ContinuousLinearEquiv.ofFinrankEq),
    (`Poincare4D.ManifoldRelativeCompletion.nativeChartTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.nativeInteriorChart),
    (`Poincare4D.ManifoldRelativeCompletion.compact_native_bad_rank,
      `Poincare4D.ManifoldRelativeCompletion.isOpen_interior_immersed),
    (`Poincare4D.ManifoldRelativeCompletion.smooth_patch_with_constraints,
      `Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl.chartPath_preserves_finite_constraints),
    (`Poincare4D.ManifoldRelativeCompletion.smooth_patch_with_constraints,
      `Continuous.exists_contDiff_approx),
    (`Poincare4D.ManifoldRelativeCompletion.immerse_patch_with_constraints,
      `Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl.chartPath_preserves_finite_constraints),
    (`Poincare4D.ManifoldRelativeCompletion.immerse_patch_with_constraints,
      `Poincare4D.ManifoldRelativeImmersion.euclidean_repair_preserving_compact),
    (`Poincare4D.ManifoldRelativeCompletion.choose_chart_patches,
      `Poincare4D.ManifoldRelativeCompletion.finite_euclidean_chart_cover),
    (`Poincare4D.ManifoldRelativeCompletion.finite_family_smoothing,
      `Poincare4D.ManifoldRelativeCompletion.smooth_patch_with_constraints),
    (`Poincare4D.ManifoldRelativeCompletion.finite_family_smoothing,
      `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans),
    (`Poincare4D.ManifoldRelativeCompletion.finiteSmoothingTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.choose_chart_patches),
    (`Poincare4D.ManifoldRelativeCompletion.finiteSmoothingTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.finite_family_smoothing),
    (`Poincare4D.ManifoldRelativeCompletion.finite_family_immersion,
      `Poincare4D.ManifoldRelativeCompletion.immerse_patch_with_constraints),
    (`Poincare4D.ManifoldRelativeCompletion.finite_family_immersion,
      `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans),
    (`Poincare4D.ManifoldRelativeCompletion.finiteImmersionTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.compact_native_bad_rank),
    (`Poincare4D.ManifoldRelativeCompletion.finiteImmersionTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.choose_chart_patches),
    (`Poincare4D.ManifoldRelativeCompletion.finiteImmersionTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.finite_family_immersion),
    (`Poincare4D.ManifoldRelativeCompletion.rawTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.finiteSmoothingTarget_holds),
    (`Poincare4D.ManifoldRelativeCompletion.rawTarget_holds,
      `Poincare4D.ManifoldRelativeCompletion.finiteImmersionTarget_holds),
    (`Poincare4D.ManifoldRelativeCompletion.rawTarget_holds,
      `Poincare4D.ManifoldRelativeImmersion.relativeReplacement_trans),
    (`Poincare4D.ManifoldRelativeCompletion.exact_original_target,
      `Poincare4D.ManifoldRelativeCompletion.rawTarget_holds),
    (`Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer,
      `Poincare4D.ManifoldRelativeCompletion.rawTarget_holds),
    (`Poincare4D.ManifoldRelativeCompletion.exact_empty_unsmoothed_core,
      `Poincare4D.ManifoldRelativeCompletion.rawTarget_holds),
    (`Poincare4D.ManifoldRelativeCompletion.actual_empty_family_immersion,
      `Poincare4D.ManifoldRelativeCompletion.finite_family_immersion)] do
    let some ci := env.find? n | throwError "Missing actual declaration: {n}"
    let value ← match ci with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "Missing actual proof/body: {n}"
    unless value.getUsedConstants.contains c do
      throwError "Proof/body omits required actual producer: {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "MANIFOLD_RELATIVE_COMPLETION_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "IDENTICAL_ORIGINAL_FULL_RAW_TARGET_ACTUALLY_PROVED"
  liftIO <| IO.println "NATIVE_CHART_FINITE_SMOOTHING_COMPACT_BAD_RANK_FINITE_IMMERSION_PASS"
  liftIO <| IO.println "EXPANDED_RAW_AND_EMPTY_FAMILY_CONSUMERS_PASS"
