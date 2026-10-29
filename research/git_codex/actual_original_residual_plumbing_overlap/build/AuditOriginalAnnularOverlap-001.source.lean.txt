import OriginalAnnularOverlapForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualPlumbingOverlapGate
open Poincare4D.ActualOriginalResidualPlumbingOverlap
theorem gate_actual_original_inputs : originalAnnularOverlapPairTarget :=
  originalAnnularOverlapPairTarget_holds
example : leftAnnularOverlapTarget := leftAnnularOverlapTarget_holds
example : rightAnnularOverlapTarget := rightAnnularOverlapTarget_holds
example : originalAnnularOverlapFromReadyTarget := originalAnnularOverlapFromReadyTarget_holds
example := originalAnnularOverlapCapReady_forget
example := originalAnnularOverlapCapPair_forget
end Poincare4D.ActualOriginalResidualPlumbingOverlapGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AnnularPlumbingOverlapTarget, `OriginalAnnularOverlapTarget, `AnnularChartRoomCore, `LeftRightAnnularOverlapCore, `OriginalCircleResidualSupply, `OriginalAnnularOverlapCore, `OriginalAnnularOverlapMain, `OriginalAnnularOverlapForget, `AuditOriginalAnnularOverlap]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalAnnularOverlap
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapPairTarget_holds]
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
    `Poincare4D.ActualOriginalResidualNormalTubes.originalResidualTubesPairTarget_holds,
    `Poincare4D.ActualOriginalResidualNormalTubes.sameFamilySubcoreTubeTarget_holds,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.annular_chart_room,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.leftAnnularOverlapTarget_holds,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.rightAnnularOverlapTarget_holds,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.actual_all_annular_overlaps,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapFromReadyTarget_holds,
    `Metric.thickening_mono,
    `IsCompact.exists_thickening_subset_open,
    `IsLocalDiffeomorphAt.comp,
    `IsLocalDiffeomorphOn.contMDiffOn,
    `Poincare4D.ActualEmbeddedNormalNeighborhood.open_embedding_of_local_homeomorph_on,
    `Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius,
    `Poincare4D.ActualDoublePointNormalForm.DoublePointNormalForm.left_axis,
    `Poincare4D.ActualDoublePointNormalForm.DoublePointNormalForm.right_axis,
    `Poincare4D.ActualDoublePointPlumbing.LocalPlumbing.radius_lt,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.left_source_mapsTo,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.right_source_mapsTo,
    `Poincare4D.ActualOriginalResidualBoundary.residualSourceBoundaryTarget_holds,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.sourceAnnulus,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.open_embedding,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.local_diffeomorph]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalResidualPlumbingOverlap.leftAnnularOverlapTarget_holds,
        `Poincare4D.ActualOriginalResidualPlumbingOverlap.leftAnnularOverlapTarget),
      (`Poincare4D.ActualOriginalResidualPlumbingOverlap.rightAnnularOverlapTarget_holds,
        `Poincare4D.ActualOriginalResidualPlumbingOverlap.rightAnnularOverlapTarget),
      (`Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapFromReadyTarget_holds,
        `Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapFromReadyTarget),
      (`Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapPairTarget_holds,
        `Poincare4D.ActualOriginalResidualPlumbingOverlap.originalAnnularOverlapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
