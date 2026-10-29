import OriginalMarkedComparisonMain
import AuditOriginalMarkedBoundary
import AuditNativeFreeBoundaryJet
import MarkedComparisonRoomAudit
import GFrameBoundaryObstructionAudit
import AuditOriginalSameCapCanonical
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapMarkedComparisonGate
open ActualOriginalSameCapBoundaryFrame
theorem original_only : originalSameCapMarkedComparisonPairTarget := originalSameCapMarkedComparisonPairTarget_holds
theorem preserve_same_witness : originalSameCapMarkedComparisonForgetTarget := originalSameCapMarkedComparisonForgetTarget_holds
end Poincare4D.ActualOriginalSameCapMarkedComparisonGate
#print axioms Poincare4D.ActualOriginalSameCapMarkedComparisonGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MarkedBoundaryFrameTarget, `MarkedChartSplittingCore, `MarkedBoundaryContinuityCore, `OriginalMarkedBoundaryTarget, `MarkedQuotientBasisAlgebra, `MarkedQuotientBasisCore, `MarkedBoundaryFrameMain, `OriginalMarkedBoundaryReadyCore, `OriginalMarkedBoundaryMain, `OriginalMarkedBoundaryForget, `AuditOriginalMarkedBoundary, `NativeFreeBoundaryJetTarget, `NormalizedMarkedComparisonTarget, `OriginalMarkedComparisonTarget, `NativeFreeBoundaryJetCore, `AuditNativeFreeBoundaryJet, `MarkedComparisonDerivativeBridge, `MarkedComparisonNormalCore, `MarkedComparisonQuotientCore, `NormalizedMarkedComparisonMain, `OriginalMarkedComparisonMain, `MarkedComparisonRoomTarget, `MarkedComparisonRoomCore, `MarkedComparisonRoomMain, `MarkedComparisonRoomAudit, `MarkedComparisonInverseContinuity, `GFrameBoundaryObstructionTarget, `GFrameBoundaryObstructionCore, `GFrameBoundaryObstructionMain, `GFrameBoundaryObstructionAudit, `OriginalMarkedComparisonAssembly, `AuditOriginalMarkedComparison]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMarkedComparison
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
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairForgetTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonForgetTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget_holds,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonFromReady_of_compare,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPair_of_compare,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonForget,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget_holds,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoomTarget_holds,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.continuous_inverse_operators,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedComparison_fderiv,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedSplitInverse_actual,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.product_mfderiv_eq_fderiv,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedNormalTransition,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedNormalTransition_actual,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedNormalTransition_continuous,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedSigma_coordinate_one,
    `Poincare4D.ActualNormalTransition.trueNormalQuotientEquiv_change,
    `Poincare4D.ActualNormalTransition.normalChangeEquiv,
    `Poincare4D.ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget_holds,
    `Poincare4D.ActualGFrameBoundaryObstruction.gFrameCoordinates_boundary_reading,
    `Poincare4D.ActualIntegerFramingObstruction.integerLoopTarget_holds,
    `Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget_holds,
    `mfderiv_comp,
    `OpenPartialHomeomorph.MDifferentiable.mfderiv,
    `Exists.imp,
    `And.imp_right]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonFromReadyTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonFromReadyTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonForgetTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonForgetTarget),
    (`Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairForgetTarget_holds, `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
