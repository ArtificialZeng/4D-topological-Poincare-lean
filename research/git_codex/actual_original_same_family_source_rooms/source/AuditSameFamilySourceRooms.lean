import SameFamilySourceRoomsMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameFamilySourceRoomsGate
open Poincare4D.ActualOriginalSameFamilySourceRooms
theorem gate_source_rooms : originalSameFamilySourceRoomsTarget := originalSameFamilySourceRoomsTarget_holds
end Poincare4D.ActualOriginalSameFamilySourceRoomsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameFamilySourceRoomsTarget, `OriginalSourceCircleSeparationCore, `SameFamilySourceRoomsMain, `AuditSameFamilySourceRooms]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameFamilySourceRooms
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget_holds]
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
    `Poincare4D.ActualOriginalSameFamilySourceRooms.sourceBranchCircle,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.sourceBranchAnnulus,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.taggedSourceCircle,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.branch_source_family_map,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.same_family_source_map,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.source_circle_physical_core,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.source_circle_compact,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.original_same_family_circle_disjoint,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.tagged_source_circle_compact,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.tagged_source_circles_disjoint,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.source_branch_annulus_open,
    `Poincare4D.ActualOriginalSameFamilySourceRooms.source_circle_in_actual_annulus,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.core_disjoint,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.index_finite,
    `Poincare4D.ActualOriginalFiniteCollars.branchBundle,
    `Poincare4D.ActualOriginalFiniteCollars.bundleCore,
    `Poincare4D.ActualOriginalFiniteCollars.finite_compact_open_separation,
    `Poincare4D.ActualOriginalFootCell.footCircle_surjective,
    `Poincare4D.ActualOriginalTubeWindows.branchIsCap,
    `Poincare4D.ActualFootProductIsotopy.OriginalKFootBranch.annulus,
    `Poincare4D.ActualFootIsotopyAnnularControl.FootIsotopyAnnularControl.width_pos,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.sourceAnnulus,
    `Metric.self_subset_thickening,
    `Metric.isOpen_thickening,
    `isCompact_sphere]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget_holds
  let raw := `Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
