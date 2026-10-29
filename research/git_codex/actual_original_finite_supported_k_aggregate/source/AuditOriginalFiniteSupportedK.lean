import OriginalFiniteSupportedKMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSupportedKAggregateGate
open Poincare4D.ActualOriginalFiniteSupportedKAggregate
theorem gate_original_aggregate : originalFiniteSupportedKAggregateTarget := originalFiniteSupportedKAggregateTarget_holds
end Poincare4D.ActualOriginalFiniteSupportedKAggregateGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalFiniteSupportedKTarget, `OriginalTaggedSupportCore, `TaggedAggregateJetCore, `OriginalFiniteSupportedKMain, `AuditOriginalFiniteSupportedK]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFiniteSupportedK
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget_holds]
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
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.familyBranchFintype,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.taggedSingleFamily,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.taggedSingleSupport,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.taggedKAggregate,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.taggedKSupport,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.common_positive_normal_radius,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.single_support_in_actual_caller,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_single_supports_same_family_disjoint,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.tagged_single_supports_disjoint,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_tagged_support_compact,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_tagged_support_in_callers,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.single_family_radius_restriction,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.produce_actual_tagged_aggregate,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.one_mem_tsupport,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_tagged_aggregate_horizontal,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_tagged_aggregate_finish_closed_collar,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_tagged_aggregate_finish_radial,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget_holds,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.branch_source_family_map,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.source_circle_physical_core,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.core_disjoint,
    `Poincare4D.ActualOriginalTubeWindows.branchIsCap,
    `Poincare4D.ActualSourceSupportedKFamily.produce_source_supported_k_family,
    `Poincare4D.ActualSourceSupportedKFamily.sourceSupportedKFamily,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.joint_smooth,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.zero,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.zero_invertible,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.horizontal,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.start,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.outside_support,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.finish_closed_collar,
    `Poincare4D.ActualSourceSupportedKFamily.SourceSupportedKFamily.finish_radial,
    `Poincare4D.ActualFootSourceCircleCutoff.produce_foot_source_circle_cutoff,
    `Poincare4D.ActualFootSourceCircleCutoff.FootSourceCircleCutoff.support_caller_annulus,
    `Poincare4D.ActualFootSourceCircleCutoff.FootSourceCircleCutoff.compact_tsupport,
    `Poincare4D.ActualFootSourceCircleCutoff.FootSourceCircleCutoff.one_cthickening,
    `Poincare4D.ActualFootSourceCircleCutoff.FootSourceCircleCutoff.one_radial,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedAggregate,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget_holds,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_germ_on_source_support,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_germ_outside_source_union,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_empty,
    `Poincare4D.ActualZeroFixedSourceTimeJet.open_time_zero_time_hasFDeriv,
    `Poincare4D.ActualKIsotopyNativeZeroJet.actual_k_isotopy_native_zero_jet,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget_holds,
    `Poincare4D.ActualNativeNormalLinearization.native_interpolation_jet,
    `Filter.EventuallyEq.fderiv_eq,
    `isClosed_tsupport,
    `isCompact_iUnion]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget_holds
  let raw := `Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
