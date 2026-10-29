import OriginalIncomingOrientationMain
import AuditLocalFamilyNativeOrientation
import AuditIncomingPositivePhysicalChanges
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientationAssemblyGate
theorem original_only : ActualOriginalIncomingOrientation.originalIncomingOrientationTarget :=
  ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds
end Poincare4D.ActualOriginalIncomingOrientationAssemblyGate
#print axioms Poincare4D.ActualOriginalIncomingOrientationAssemblyGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalIncomingOrientationAssemblyTarget, `OriginalIncomingOrientationAssemblyCore, `OriginalIncomingOrientationMain, `AuditOriginalIncomingOrientation, `LocalFamilyNativeOrientationTarget, `NativeTangentCoordinateCore, `LocalFamilyNativePositiveCore, `LocalFamilyOrientationCore, `LocalFamilyNativeOrientationMain, `AuditLocalFamilyNativeOrientation, `HalfAxisScaleCore, `HalfExpLogJacobianCore, `HalfModelPositiveMain, `AuditHalfModelPositive, `OriginalIncomingOrientationTarget, `IncomingNativeOrientationCore, `IncomingParentDeterminantCore, `IncomingOrientationProbe, `AuditIncomingOrientationPartial, `IncomingChildDeterminantTarget, `IncomingChildDeterminantCore, `AuditIncomingChildOrientation, `IncomingChildInverseTarget, `IncomingChildInverseCore, `AuditIncomingChildInverse, `IncomingSeamSignsTarget, `IncomingSeamInverseCalculusCore, `IncomingChildSeamCore, `IncomingParentSeamCore, `AuditIncomingSeamSigns, `IncomingChildCrossTarget, `IncomingChildCrossCore, `AuditIncomingChildCross, `IncomingJunctionParentTarget, `IncomingJunctionParentCore, `AuditIncomingJunctionParent, `OldJunctionParentTarget, `OldJunctionParentCore, `AuditOldJunctionParent, `IncomingPositiveCompatibilityTarget, `PhysicalPositiveCompatibilityCore, `IncomingJunctionSeamPositiveCore, `OldPositiveCompatibilityTarget, `OldParentSeamInverseCore, `OldJunctionSeamPositiveCore, `AuditPhysicalSeamCompatibility, `CrossParentPhysicalTarget, `CrossParentInversePhysicalCore, `IncomingRootCrossPositiveCore, `OldRootCrossPositiveCore, `AuditPhysicalRootCross, `JunctionCrossPositiveTarget, `IncomingJunctionCrossPositiveCore, `OldJunctionCrossPositiveCore, `AuditPhysicalJunctionCross, `CP3BasePositiveTarget, `CP3PositiveCompatibilityTools, `IncomingCP3BasePositiveCore, `OldCP3BasePositiveCore, `AuditPhysicalCP3Base, `JunctionJunctionPositiveTarget, `PositiveCompatibilityCompositionCore, `IncomingJunctionJunctionPositiveCore, `OldJunctionJunctionPositiveCore, `AuditPhysicalJunctionJunction, `IncomingPositivePhysicalChangesTarget, `PhysicalFamilyAssemblyTools, `OutsideSeamPositiveAssembly, `LocalArcPositiveAssembly, `SeamPositiveAssembly, `IncomingNewPositiveAssembly, `IncomingPositivePhysicalChangesMain, `AuditIncomingPositivePhysicalChanges]
  let rootOwned : Array Name := #[`OriginalIncomingOrientationAssemblyTarget, `OriginalIncomingOrientationAssemblyCore, `OriginalIncomingOrientationMain, `AuditOriginalIncomingOrientation]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalIncomingOrientation
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in rootOwned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing root module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationFromPhysicalTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_ie_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_sa_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_las_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_os_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_las_junction_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_os_cross_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_old_new_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_new_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_of_actual_equations,
    `Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_mono,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingCP3BasePositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldCP3BasePositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionJunctionPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionJunctionPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionSeamPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionSeamPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingRootCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldRootCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyOrientationTarget_holds,
    `Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyNativePositiveTarget_holds,
    `Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyNativePositive_from_model,
    `Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyOrientation_from_native,
    `Poincare4D.ActualLocalFamilyNativeOrientation.tangent_chart_linear_eq,
    `Poincare4D.ActualHalfModelPositiveDeterminant.halfModelCoordinatePositiveTarget_holds,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.fMap,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.fSrc,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.fVal,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.nRsrc_sub,
    `Poincare4D.ThreeStageSmoothAtlas.lChartedSpace,
    `Poincare4D.ThreeStageSmoothAtlas.lIsManifold,
    `Poincare4D.ThreeStageSmoothAtlas.lTransition_eq,
    `DifferentialGeometry.ManifoldOrientation.mk,
    `DifferentialGeometry.tangentChartEquiv,
    `Orientation.map_eq_iff_det_pos]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
    (`Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds, `Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationFromPhysicalTarget_holds, `Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationFromPhysicalTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds, `Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen exact type changed {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
