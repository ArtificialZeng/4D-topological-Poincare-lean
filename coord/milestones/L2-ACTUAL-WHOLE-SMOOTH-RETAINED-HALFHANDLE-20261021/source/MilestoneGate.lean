import ActualCompactEndCollar
import LiteralCompactEndCollar
import RelativeNormalHeightCalibration
import ActualHeightCompensatedFoot
import CompensatedFootParameters
import FootCalibrationWindow
import WholeFootBaseBox
import ActualNativeSmoothEndCollar
import NativeIntervalCompression
import NativeProductEndCharts
import CompensatedRetainedSide
import NormalPreservingNativeLift
import ActualCompensatedRetainedFoot
import ActualCompensatedRetainedFootLaws
import InwardFootBoxRestriction
import OriginalFootEndpointGeometry
import GlobalScalarNormalMonotonicity
import GlobalScalarNormalSplice
import GlobalScalarNormalIntervalControl
import GlobalNormalRetimingControl
import GlobalNormalRetimingDiffeomorph
import ActualWholeCalibratedHalfhandle
import ActualWholeCalibratedHalfhandleLaws
import WholeHalfHandleBase
import WholeHalfHandleParameters
import CalibratedNativeChart
import NativeArcNormalLift
import TopCalibratedNativeChart
import UniformNativeFootBox
import WholeHalfhandleClockRestriction
import ActualCompactMiddleAvoidance
import ActualWholeAttachedFeet
import ActualWholeMiddleAvoidance
import ActualWholeNearFeet
import ActualWholeRetainedHalfhandle
import ActualWholeRetainedIntersection
import InwardScaleChoice
import RetainedHalfhandleScalarControl
import WholeNormalScale
import ActualWholeHalfhandleNativeExtension
import WholeNativeRawCompatibility
import ActualSmoothRetainedHalfhandle
import ActualWholeHalfhandleSeparation
import ActualWholeHalfhandleTailAdjunction
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualCompactEndCollar, `LiteralCompactEndCollar, `RelativeNormalHeightCalibration, `ActualHeightCompensatedFoot, `CompensatedFootParameters, `FootCalibrationWindow, `WholeFootBaseBox, `ActualNativeSmoothEndCollar, `NativeIntervalCompression, `NativeProductEndCharts, `CompensatedRetainedSide, `NormalPreservingNativeLift, `ActualCompensatedRetainedFoot, `ActualCompensatedRetainedFootLaws, `InwardFootBoxRestriction, `OriginalFootEndpointGeometry, `GlobalScalarNormalMonotonicity, `GlobalScalarNormalSplice, `GlobalScalarNormalIntervalControl, `GlobalNormalRetimingControl, `GlobalNormalRetimingDiffeomorph, `ActualWholeCalibratedHalfhandle, `ActualWholeCalibratedHalfhandleLaws, `WholeHalfHandleBase, `WholeHalfHandleParameters, `CalibratedNativeChart, `NativeArcNormalLift, `TopCalibratedNativeChart, `UniformNativeFootBox, `WholeHalfhandleClockRestriction, `ActualCompactMiddleAvoidance, `ActualWholeAttachedFeet, `ActualWholeMiddleAvoidance, `ActualWholeNearFeet, `ActualWholeRetainedHalfhandle, `ActualWholeRetainedIntersection, `InwardScaleChoice, `RetainedHalfhandleScalarControl, `WholeNormalScale, `ActualWholeHalfhandleNativeExtension, `WholeNativeRawCompatibility, `ActualSmoothRetainedHalfhandle, `ActualWholeHalfhandleSeparation, `ActualWholeHalfhandleTailAdjunction]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.ActualSmoothRetainedHalfhandle.exists_original_bottom_smooth_retained_halfhandle
#print axioms Poincare4D.ActualSmoothRetainedHalfhandle.exists_original_bottom_smooth_retained_halfhandle

#check @Poincare4D.ActualSmoothRetainedHalfhandle.exists_original_top_smooth_retained_halfhandle
#print axioms Poincare4D.ActualSmoothRetainedHalfhandle.exists_original_top_smooth_retained_halfhandle
