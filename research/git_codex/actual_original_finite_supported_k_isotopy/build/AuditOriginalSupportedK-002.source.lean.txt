import OriginalSupportedKForget
import AuditOriginalFiniteSupportedK
import AuditResidualFamilyPhysical
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSupportedKIsotopyGate
open Poincare4D.ActualOriginalFiniteSupportedKIsotopy
theorem gate_original : originalSupportedKPairTarget := originalSupportedKPairTarget_holds
example : supportedKTubePairTarget := supportedKTubePairTarget_holds
example : originalSupportedKFromReadyTarget := originalSupportedKFromReadyTarget_holds
example : originalSupportedKForgetTarget := originalSupportedKForgetTarget_holds
example : originalSupportedKPairForgetTarget := originalSupportedKPairForgetTarget_holds
end Poincare4D.ActualOriginalFiniteSupportedKIsotopyGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedKTubeTarget, `SupportedKTubeCore, `OriginalSupportedKReadyTarget, `OriginalSupportedKForgetTarget, `OriginalSupportedKReadyCore, `OriginalSupportedKMain, `OriginalSupportedKForget, `AuditOriginalSupportedK, `OriginalFiniteSupportedKTarget, `OriginalTaggedSupportCore, `TaggedAggregateJetCore, `OriginalFiniteSupportedKMain, `AuditOriginalFiniteSupportedK, `ResidualFamilyPhysicalTarget, `ResidualFamilyNativeCore, `ResidualFamilyPhysicalCore, `AuditResidualFamilyPhysical, `OriginalSupportedEndpointCollarsTarget, `EndpointSourceResidualCore, `OriginalSupportedEndpointCollarsCore]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSupportedK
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairForgetTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.commonSupportedKRoomTarget_holds]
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
    `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.supportedKTubePairTarget_holds,
    `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.commonSupportedKRoomTarget_holds,
    `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKFromReadyTarget_holds,
    `Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget_holds,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget_holds,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget_holds,
    `Poincare4D.ActualSourceSupportedKFamily.produce_source_supported_k_family,
    `Poincare4D.ActualFootSourceCircleCutoff.produce_foot_source_circle_cutoff,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget_holds,
    `Poincare4D.ActualZeroFixedSourceTimeJet.source_time_complete_zero_jet,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget_holds,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget_holds,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_embedding,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_chain,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_zero_chain,
    `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.source_branch_residual_inclusion,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.endpointPhysical_injOn_new_domain,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget_holds,
    `Poincare4D.ActualOriginalTubeWindows.cap_source_boundary_subset,
    `Poincare4D.ActualOriginalTubeWindows.opposing_source_boundary_subset,
    `Poincare4D.ActualOriginalFootProduct.product_native_derivative]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalFiniteSupportedKIsotopy.supportedKTubePairTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.supportedKTubePairTarget),
      (`Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKFromReadyTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKFromReadyTarget),
      (`Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairTarget),
      (`Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKForgetTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKForgetTarget),
      (`Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairForgetTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairForgetTarget),
      (`Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget_holds, `Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget),
      (`Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget_holds, `Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget),
      (`Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget_holds, `Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
