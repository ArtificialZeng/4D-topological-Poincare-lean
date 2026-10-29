import ResidualFamilyPhysicalCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualResidualFamilyPhysicalRoomGate
open ActualResidualFamilyPhysicalRoom
theorem gate : residualFamilyPhysicalRoomTarget := residualFamilyPhysicalRoomTarget_holds
end Poincare4D.ActualResidualFamilyPhysicalRoomGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ResidualFamilyPhysicalTarget, `ResidualFamilyPhysicalCore, `ResidualFamilyNativeCore,
    `AuditResidualFamilyPhysical]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditResidualFamilyPhysical
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generated := generated + 1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget_holds]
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
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_slice_smooth,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_coordinate_native,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_coordinate_local,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_embedding,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_native,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_local,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_chain,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_rank,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_zero_chain,
    `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.image_in,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.derivative_invertible,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.open_embedding,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.source_contains,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.radius_pos,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.base_open,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.smooth_on,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.full_rank,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.local_diffeomorph,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.open_embedding,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.image_in,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalFootProduct.product_native_smooth,
    `Poincare4D.ActualOriginalFootProduct.product_native_derivative,
    `mfderiv_comp,
    `DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv,
    `IsLocalDiffeomorphAt.comp,
    `Topology.IsOpenEmbedding.of_comp,
    `Topology.IsOpenEmbedding.comp]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget_holds
  let t := `Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget
  let some ci := env.find? p | throwError "Missing producer {p}"
  unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
