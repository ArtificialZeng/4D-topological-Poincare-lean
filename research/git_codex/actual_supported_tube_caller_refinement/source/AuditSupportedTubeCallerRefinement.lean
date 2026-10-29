import SupportedTubeCallerRefinementCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedTubeCallerRefinementGate
open ActualSupportedTubeCallerRefinement
theorem gate : supportedTubeCallerRefinementTarget := supportedTubeCallerRefinementTarget_holds
end Poincare4D.ActualSupportedTubeCallerRefinementGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedTubeCallerRefinementTarget, `SupportedTubeCallerRefinementCore, `SupportedRoomRestrictionCore,
    `AuditSupportedTubeCallerRefinement]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedTubeCallerRefinement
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
    `Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget_holds]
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
    `Poincare4D.ActualSupportedTubeCallerRefinement.supported_physical_joint_continuous,
    `Poincare4D.ActualSupportedTubeCallerRefinement.restrictResidualFamilyRoom,
    `Poincare4D.ActualSupportedTubeCallerRefinement.produce_supported_tube_caller_refinement,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.smooth_on,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.joint_smooth,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.image_in,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.source_contains,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.augmented_injective,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.time_contains,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_zero,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_open_embedding,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_native_smooth,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_local_diffeomorph,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_full_rank,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_chain,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.zero_chain,
    `generalized_tube_lemma,
    `ContinuousOn.comp,
    `ContinuousOn.isOpen_inter_preimage,
    `Topology.IsOpenEmbedding.of_comp,
    `Topology.IsOpenEmbedding.comp]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget_holds
  let t := `Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget
  let some ci := env.find? p | throwError "Missing producer {p}"
  unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
