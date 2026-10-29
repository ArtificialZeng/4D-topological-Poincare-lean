import FootIsotopyClosedCollar
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootIsotopyAnnularGate
open ActualFootIsotopyAnnularControl
theorem gate : footIsotopyAnnularControlTarget := footIsotopyAnnularControlTarget_holds
end Poincare4D.ActualFootIsotopyAnnularGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FootIsotopyAnnularTarget, `FootIsotopyAnnularCore, `FootIsotopyClosedCollar, `AuditFootIsotopyAnnular]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditFootIsotopyAnnular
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
  let mut stack : Array Name := #[`Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget_holds,
    `Poincare4D.ActualFootIsotopyAnnularControl.produce_closed_foot_isotopy_annular_control]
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
    `Poincare4D.ActualFootIsotopyAnnularControl.actual_source_circle_compact,
    `Poincare4D.ActualFootIsotopyAnnularControl.actual_circle_zero_in_old,
    `Poincare4D.ActualFootIsotopyAnnularControl.produce_foot_isotopy_annular_control,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.joint_smooth,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.zero,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.foot_inside,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.time_contains,
    `Poincare4D.ActualFootProductIsotopy.kIsotopy,
    `Poincare4D.ActualOriginalFiniteCollars.CollarBundle.selected,
    `Poincare4D.ActualOriginalFiniteCollars.SelectedBranchPacket.annular,
    `Poincare4D.ActualOriginalFiniteCollars.SelectedBranchPacket.product,
    `Poincare4D.ActualOriginalFiniteCollars.SelectedBranchPacket.overlap,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.AnnularOverlap.circle_inside,
    `Poincare4D.ActualOriginalResidualPlumbingOverlap.AnnularOverlap.annulus_base,
    `Poincare4D.ActualOriginalFootCell.FootResidualOverlap.width_pos,
    `Poincare4D.ActualOriginalFootCell.FootResidualOverlap.radius_pos,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.base_open,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.radius_pos,
    `Poincare4D.ActualFootIsotopyAnnularControl.produce_closed_foot_isotopy_annular_control,
    `Poincare4D.ActualOriginalFiniteCollars.parameterInclusion,
    `Poincare4D.ActualOriginalAttachingCollar.collarSource,
    `Poincare4D.ActualOriginalAttachingCollar.collar_radial_distance,
    `generalized_tube_lemma,
    `isCompact_sphere,
    `IsCompact.exists_thickening_subset_open]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget_holds
  let t := `Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget
  let some ci := env.find? p | throwError "Missing producer {p}"
  unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
