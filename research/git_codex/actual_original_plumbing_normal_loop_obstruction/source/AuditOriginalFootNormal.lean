import OriginalFootNormalForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoopGate
open Poincare4D.ActualOriginalPlumbingNormalLoop
theorem gate_actual_original_inputs : originalFootNormalPairTarget := originalFootNormalPairTarget_holds
example : fullFootNormalTarget := fullFootNormalTarget_holds
example : footLoopCertificateTarget := footLoopCertificateTarget_holds
example : originalFootNormalFromReadyTarget := originalFootNormalFromReadyTarget_holds
example := originalFootNormalCapReady_forget
example := originalFootNormalCapPair_forget
end Poincare4D.ActualOriginalPlumbingNormalLoopGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FullFootNormalTarget, `OriginalFootNormalTarget, `FullFootRoomCore, `FullFootDerivativeCore, `FullFootNormalCore, `FootLoopAgreementCore, `FootLoopNativeCore, `OriginalFootSupplyCore, `OriginalFootNormalCore, `OriginalFootNormalMain, `OriginalFootNormalForget, `AuditOriginalFootNormal]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFootNormal
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalPairTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalPairTarget_holds,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.fullFootNormalTarget_holds,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.full_foot_room_from_plumbing,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.full_foot_room,
    `Poincare4D.ActualOriginalResidualNormalTubes.sameFamilySubcoreTubeTarget_holds,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.footDerivative_horizontal,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.footDerivative_continuous,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.footNormalBlock_inverse_continuous,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.full_foot_normal_agreement,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.selectedInverseLoop,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.fullFootInverseExtension,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.selectedInverseLoop_nullhomotopic,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.native_inverse_loop_coefficient,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.actualChartDifferential,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.nativeChartNormalVector,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.footLoopCertificateTarget_holds,
    `Poincare4D.ActualIntegerFramingObstruction.integerLoopTarget_holds,
    `Poincare4D.ActualIntegerFramingObstruction.IntegerLoopData.null_iff,
    `Metric.contractibleSpace_closedBall,
    `id_nullhomotopic,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cap_feet_interior,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.opposing_feet_interior,
    `Poincare4D.ActualDoublePointNormalForm.DoublePointNormalForm.left_axis,
    `Poincare4D.ActualDoublePointNormalForm.DoublePointNormalForm.right_axis,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.left_source_mapsTo,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.right_source_mapsTo,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.all_original_foot_loops,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalFromReadyTarget_holds,
    `Poincare4D.ActualNormalTransition.normalChangeEquiv,
    `NormedRing.inverse_continuousAt]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalPlumbingNormalLoop.fullFootNormalTarget_holds,
        `Poincare4D.ActualOriginalPlumbingNormalLoop.fullFootNormalTarget),
      (`Poincare4D.ActualOriginalPlumbingNormalLoop.footLoopCertificateTarget_holds,
        `Poincare4D.ActualOriginalPlumbingNormalLoop.footLoopCertificateTarget),
      (`Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalFromReadyTarget_holds,
        `Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalFromReadyTarget),
      (`Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalPairTarget_holds,
        `Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
