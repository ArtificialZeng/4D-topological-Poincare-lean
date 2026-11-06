import NativeInteriorRawConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open,`DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens,`NativeAuxiliaryDiskCore,`NativeAuxiliaryDiskMain,`NativeAuxiliaryDiskTarget,`NativeCompactDiskWorkingCore,`NativeCompactDiskWorkingTarget,`NativeDiskInteriorPreparation,`NativeFiniteWorkingCore,`NativeFiniteWorkingTarget,`NativeInteriorLiftCore,`NativeInteriorLiftTarget,`NativeInteriorRawConsumers,`NativeInteriorWorkingCore,`NativeInteriorWorkingTarget,`NativeWorkingMapSmooth,`OriginalInteriorMaps,`OriginalNativeWorkingMain,`OriginalNativeWorkingTarget,`SourceSaturationTarget,`AuditNativeInteriorWorking]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let entries : Array (Name × ConstantInfo) := env.constants.fold (init := #[]) fun acc n ci =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeInteriorWorking
    if owned.contains m then acc.push (n,ci) else acc
  let mut counts : NameMap Nat := {}
  for (n,ci) in entries do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditNativeInteriorWorking
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    counts := counts.insert m ((counts.find? m).getD 0 + 1)
    liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.NativeInteriorWorkingRegion.nativeFiniteWorkingRegionTarget_holds,
      `Poincare4D.NativeInteriorWorkingRegion.nativeCompactDiskWorkingTarget_holds,
      `Poincare4D.NativeInteriorWorkingRegion.originalNativeDiskWorkingTarget_holds,
      `Poincare4D.NativeInteriorWorkingRegion.nativeAuxiliaryDiskLiftTarget_holds,
      `Poincare4D.NativeInteriorWorkingRegion.originalNativeDiskWorkingTarget_expanded] do
    unless env.contains n do throwError "Missing actual producer {n}"
  liftIO <| IO.println s!"COUNT\t{entries.size}"
  liftIO <| IO.println "ACTUAL_NATIVE_FINITE_INTERIOR_WORKING_REGION_ALL_OWNED_STD3_SAFETY_PASS"
