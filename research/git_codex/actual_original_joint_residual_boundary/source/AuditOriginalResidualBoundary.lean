import OriginalResidualBoundaryForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualBoundaryGate
open Poincare4D.ActualOriginalResidualBoundary
theorem gate_actual_original_inputs : originalResidualBoundaryCapPairTarget :=
  originalResidualBoundaryCapPairTarget_holds
example : residualSourceBoundaryTarget := residualSourceBoundaryTarget_holds
example : residualModelBoundaryTarget := residualModelBoundaryTarget_holds
example : originalResidualBoundaryCapFromReadyTarget := originalResidualBoundaryCapFromReadyTarget_holds
example := originalResidualBoundaryCapReady_forget
example := originalResidualBoundaryCapPair_forget
end Poincare4D.ActualOriginalResidualBoundaryGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ResidualBoundaryTarget, `OriginalResidualBoundaryTarget, `FootExcisionCore, `ResidualCellSourceBoundaryCore, `NativeSourceSphereCoordinates, `ResidualCellModelBoundaryCore, `OriginalResidualBoundaryCore, `OriginalResidualBoundaryMain, `OriginalResidualBoundaryForget, `AuditOriginalResidualBoundary]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalResidualBoundary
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalJointResidual.originalResidualCapPairTarget_holds,
    `Poincare4D.ActualOriginalJointResidual.residualEmbeddedTarget_holds,
    `Poincare4D.ActualOriginalResidualBoundary.residualSourceBoundaryTarget_holds,
    `Poincare4D.ActualOriginalResidualBoundary.residualModelBoundaryTarget_holds,
    `Poincare4D.ActualOriginalResidualBoundary.disjoint_family_excision,
    `Poincare4D.ActualOriginalResidualBoundary.disjoint_pair_excision,
    `Poincare4D.ActualOriginalResidualBoundary.excised_preimage,
    `Poincare4D.ActualOriginalResidualBoundary.cap_foot_excision,
    `Poincare4D.ActualOriginalResidualBoundary.opposing_foot_excision,
    `Poincare4D.ActualOriginalResidualBoundary.native_left_sphere_coordinates,
    `Poincare4D.ActualOriginalResidualBoundary.native_right_sphere_coordinates,
    `Poincare4D.ActualOriginalResidualBoundary.native_left_sphere_image,
    `Poincare4D.ActualOriginalResidualBoundary.native_right_sphere_image,
    `Poincare4D.ActualOriginalResidualBoundary.image_slice,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.IsolatedSelfPlumbing.source_footprints_disjoint,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cap_source_disjoint,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.opposing_source_disjoint,
    `Poincare4D.ActualOriginalJointPlumbing.actual_left_foot,
    `Poincare4D.ActualOriginalJointPlumbing.actual_right_foot,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.left_source_mapsTo,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.right_source_mapsTo,
    `Metric.closedBall_sdiff_ball,
    `Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapFromReadyTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalResidualBoundary.residualSourceBoundaryTarget_holds,
        `Poincare4D.ActualOriginalResidualBoundary.residualSourceBoundaryTarget),
      (`Poincare4D.ActualOriginalResidualBoundary.residualModelBoundaryTarget_holds,
        `Poincare4D.ActualOriginalResidualBoundary.residualModelBoundaryTarget),
      (`Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapFromReadyTarget_holds,
        `Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapFromReadyTarget),
      (`Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapPairTarget_holds,
        `Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
