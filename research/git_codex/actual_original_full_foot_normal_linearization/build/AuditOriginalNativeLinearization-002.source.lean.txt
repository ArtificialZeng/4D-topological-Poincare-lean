import OriginalNativeLinearizationForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearizationGate
open Poincare4D.ActualNativeNormalLinearization
theorem gate_original : originalNativeLinearizationPairTarget := originalNativeLinearizationPairTarget_holds
example : nativeNormalInterpolationTarget := nativeNormalInterpolationTarget_holds
example : uniformNativeLinearizationTarget := uniformNativeLinearizationTarget_holds
example : actualFootLinearizationTarget := actualFootLinearizationTarget_holds
example : allOriginalNativeLinearizationsTarget := allOriginalNativeLinearizationsTarget_holds
example : originalNativeLinearizationFromReadyTarget := originalNativeLinearizationFromReadyTarget_holds
example := originalNativeLinearizationReady_forget
example := originalNativeLinearizationPair_forget
end Poincare4D.ActualNativeNormalLinearizationGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualFootLinearizationMain, `ActualFootLinearizationTarget, `ActualFootNativeJetCore, `ActualFootPhysicalCore, `ActualFootRoomCore, `NativeAugmentedJetCore, `NativeNormalInterpolationMain, `NativeNormalInterpolationTarget, `NativeNormalJetCore, `NativeNormalSmoothCore, `OriginalNativeFootCore, `OriginalNativeFootTarget, `OriginalNativeLinearizationCore, `OriginalNativeLinearizationForget, `OriginalNativeLinearizationMain, `OriginalNativeLinearizationTarget, `UniformNativeLinearizationTarget, `UniformNativeRoomCore, `AuditOriginalNativeLinearization]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalNativeLinearization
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
  let mut stack : Array Name := #[`Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationPairTarget_holds, `Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationPair_forget]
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
    `Poincare4D.ActualNativeNormalLinearization.native_derivative_smooth,
    `Poincare4D.ActualNativeNormalLinearization.native_linear_smooth,
    `Poincare4D.ActualNativeNormalLinearization.native_interpolation_joint_smooth,
    `Poincare4D.ActualNativeNormalLinearization.native_linear_zero,
    `Poincare4D.ActualNativeNormalLinearization.native_interpolation_zero,
    `Poincare4D.ActualNativeNormalLinearization.native_horizontal_jet,
    `Poincare4D.ActualNativeNormalLinearization.native_linear_hasFDeriv,
    `Poincare4D.ActualNativeNormalLinearization.native_interpolation_jet,
    `Poincare4D.ActualNativeNormalLinearization.native_joint_zero_fderiv,
    `Poincare4D.ActualNativeNormalLinearization.native_slice_derivative_eq,
    `Poincare4D.ActualNativeNormalLinearization.native_slice_derivative_continuous,
    `Poincare4D.ActualNativeNormalLinearization.augmented_joint_smooth,
    `Poincare4D.ActualNativeNormalLinearization.augmented_zero_hasFDeriv,
    `Poincare4D.ActualNativeNormalLinearization.smooth_local_homeomorph,
    `Poincare4D.ActualNativeNormalLinearization.uniformNativeLinearizationTarget_holds,
    `Poincare4D.ActualNativeNormalLinearization.native_foot_caller_open,
    `Poincare4D.ActualNativeNormalLinearization.native_axis_in_foot_caller,
    `Poincare4D.ActualNativeNormalLinearization.actual_foot_uniform,
    `Poincare4D.ActualNativeNormalLinearization.physical_foot_smooth,
    `Poincare4D.ActualNativeNormalLinearization.physical_foot_in,
    `Poincare4D.ActualNativeNormalLinearization.physical_foot_zero,
    `Poincare4D.ActualNativeNormalLinearization.physical_foot_one,
    `Poincare4D.ActualNativeNormalLinearization.physical_foot_embedding,
    `Poincare4D.ActualNativeNormalLinearization.physical_foot_complete_jet,
    `Poincare4D.ActualNativeNormalLinearization.actualFootLinearizationTarget_holds,
    `Poincare4D.ActualNativeNormalLinearization.allOriginalNativeLinearizationsTarget_holds,
    `Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationFromReadyTarget_holds,
    `Poincare4D.ActualNativeNormalLinearization.nativeInterpolation,
    `Poincare4D.ActualNativeNormalLinearization.augmentedInterpolation,
    `Poincare4D.ActualNativeNormalLinearization.nativeSliceDerivative,
    `Poincare4D.ActualEmbeddedNormalNeighborhood.compact_injection_room,
    `Poincare4D.ActualEmbeddedNormalNeighborhood.open_embedding_of_local_homeomorph_on,
    `generalized_tube_lemma,
    `ContDiffAt.toOpenPartialHomeomorph,
    `ContinuousLinearMap.isOpen_setOfPred_isInvertible,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootNormalData.derivative_eq,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.foot_inside,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.image_chart,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.image_neighborhood,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.foot_coordinate_smooth,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.foot_normalized_zero,
    `Poincare4D.ActualOriginalFiniteCollars.branchBundle,
    `Poincare4D.ActualOriginalFiniteCollars.SelectedBranchPacket.foot,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.IsolatedMixedPlumbing.neighborhood_open,
    `Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchPairTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualNativeNormalLinearization.nativeNormalInterpolationTarget_holds,
        `Poincare4D.ActualNativeNormalLinearization.nativeNormalInterpolationTarget),
      (`Poincare4D.ActualNativeNormalLinearization.uniformNativeLinearizationTarget_holds,
        `Poincare4D.ActualNativeNormalLinearization.uniformNativeLinearizationTarget),
      (`Poincare4D.ActualNativeNormalLinearization.actualFootLinearizationTarget_holds,
        `Poincare4D.ActualNativeNormalLinearization.actualFootLinearizationTarget),
      (`Poincare4D.ActualNativeNormalLinearization.allOriginalNativeLinearizationsTarget_holds,
        `Poincare4D.ActualNativeNormalLinearization.allOriginalNativeLinearizationsTarget),
      (`Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationFromReadyTarget_holds,
        `Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationFromReadyTarget),
      (`Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationPairTarget_holds,
        `Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
