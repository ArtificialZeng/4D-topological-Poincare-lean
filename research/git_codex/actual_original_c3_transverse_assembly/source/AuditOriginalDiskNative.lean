import OriginalDiskNativeMain
import Lean
set_option autoImplicit false
example : Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget :=
  Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnit_exact_consumer
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalC3TransverseAssemblyTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_germ
#print axioms Poincare4D.ActualPhaseLiftCompression.compactLocalTransverseTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_unit
example : Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientationTarget :=
  Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientation_exact_consumer
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientationTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryCurve_derivative
example : Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollarTarget :=
  Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollar_exact_consumer
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollarTarget_holds
example : Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget :=
  Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSource_exact_consumer
example : Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget :=
  Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidence_exact_consumer
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDisk_retains_noncap_ledger
example : Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget :=
  Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNative_exact_consumer
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget_holds
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`CompactLocalTarget, `CompactLocalCore, `OriginalC3AssemblyTarget, `OriginalC3Germ, `OriginalC3AssemblyMain, `RetainedUnitTarget, `RetainedUnitCore, `RetainedUnitMain, `OriginalBoundaryOrientationTarget, `OriginalBoundaryOrientationCore, `OriginalBoundaryOrientationMain, `OriginalSourceCollarTarget, `OriginalSourceCollarCore, `OriginalSourceCollarMain, `OriginalDiskSourceTarget, `OriginalDiskSourceCore, `OriginalDiskSourceMain, `OriginalDiskIncidenceTarget, `OriginalDiskIncidenceMain, `OriginalDiskNativeTarget, `OriginalDiskNativeCore, `OriginalDiskNativeMain, `AuditOriginalDiskNative]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut stack : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditOriginalDiskNative
    if owned.contains m then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      stack := stack.push n
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"OWNED\t{m}\t{n}"
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | none => throwError "Unknown proof dependency: {n}"
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe dependency: {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "Nonstandard transitive axiom: {n}"
          axs := axs.insert n
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for dep in e.getUsedConstants do
            unless seen.contains dep do stack := stack.push dep
  for required in #[`Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map,
    `Poincare4D.ActualThirdCoreTrack.thirdCoreNativeTarget_holds,
    `Poincare4D.ActualThirdCoreTrack.native_track_transverse,
    `Poincare4D.ActualThirdCoreTrack.nativeTrack_original,
    `Poincare4D.ActualPhaseLiftCompression.compactLocalTransverseTarget_holds,
    `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
    `Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_germ,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalC3TransverseAssemblyTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_unit,
    `Poincare4D.ActualIntersectionSign.euclideanSheetDifferenceTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientationTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryCurve_derivative,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.track_zero_seam,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollarTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollar_derivative,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.diskGluing_surjective,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalMap_cross,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget_holds,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDisk_retains_noncap_ledger,
    `Poincare4D.ActualOriginalC3TransverseAssembly.quotient_chart_of_singleton_fibers,
    `Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_singleton_gluing_fibers,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget_holds] do
    unless seen.contains required do throwError "Missing actual supplier: {required}"
  for m in owned do
    if m != `AuditOriginalDiskNative && counts.getD m 0 == 0 then
      throwError "Missing owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println s!"UNION_CLOSURE\t{seen.size}\tAXIOMS\t{axs.toArray}"
  liftIO <| IO.println "GENUINE_ORIGINAL_DISK_POSITIVE_LOCAL_CHART_NATIVE_TRANSVERSE_RETAINED_HIT_STD3_SAFETY_EXACT_RAW_PASS; GLOBAL_SMOOTH_IMMERSION_GENERIC_FINITE_FRAMING_DET_NOT_CLAIMED"
