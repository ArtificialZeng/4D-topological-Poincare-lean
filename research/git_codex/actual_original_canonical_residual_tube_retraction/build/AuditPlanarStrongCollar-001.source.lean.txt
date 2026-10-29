import PlanarStrongCollarMain
import PlanarTargetV1Defect
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubesGate
open Poincare4D.ActualCanonicalResidualTubes
theorem gate_planar_only : planarStrongCollarTargetV2 := planarStrongCollarTargetV2_holds
example : ¬planarStrongCollarTarget := old_planar_target_false
end Poincare4D.ActualCanonicalResidualTubesGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PlanarResidualCollarTarget, `PlanarResidualCollarTargetV2, `PlanarTargetV1Defect, `PlanarRadialAlgebraCore, `PlanarRadialGeometryCore, `PlanarRadialHomotopyCore, `PlanarRadialControlCore, `PlanarStrongCollarMain, `AuditPlanarStrongCollar]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditPlanarStrongCollar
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
  let mut stack : Array Name := #[`Poincare4D.ActualCanonicalResidualTubes.planarStrongCollarTargetV2_holds]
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
    `Poincare4D.ActualCanonicalResidualTubes.radialRetractionV2,
    `Poincare4D.ActualCanonicalResidualTubes.finite_positive_bound,
    `Poincare4D.ActualCanonicalResidualTubes.controlled_delta,
    `Poincare4D.ActualCanonicalResidualTubes.radial_continuous_on_collar,
    `Poincare4D.ActualCanonicalResidualTubes.radial_range_distance,
    `Poincare4D.ActualCanonicalResidualTubes.radial_line_in_collar,
    `Poincare4D.ActualCanonicalResidualTubes.residual_compact,
    `Poincare4D.ActualCanonicalResidualTubes.collar_open,
    `Poincare4D.ActualCanonicalResidualTubes.residual_in_collar,
    `Poincare4D.ActualCanonicalResidualTubes.collar_ne_centers,
    `Poincare4D.ActualCanonicalResidualTubes.radial_residual_fixed,
    `Poincare4D.ActualCanonicalResidualTubes.radial_outer,
    `Poincare4D.ActualCanonicalResidualTubes.radial_hole,
    `Poincare4D.ActualCanonicalResidualTubes.outer_circle_residual,
    `Poincare4D.ActualCanonicalResidualTubes.hole_circle_residual,
    `Poincare4D.ActualCanonicalResidualTubes.outer_projection_dist,
    `Poincare4D.ActualCanonicalResidualTubes.hole_projection_dist,
    `Poincare4D.ActualCanonicalResidualTubes.outer_projection_continuous,
    `Poincare4D.ActualCanonicalResidualTubes.hole_projection_continuousOn,
    `Poincare4D.ActualCanonicalResidualTubes.outer_line_norm,
    `Poincare4D.ActualCanonicalResidualTubes.hole_line_norm,
    `IsCompact.exists_thickening_subset_open,
    `Metric.mem_thickening_iff]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualCanonicalResidualTubes.planarStrongCollarTargetV2_holds,
        `Poincare4D.ActualCanonicalResidualTubes.planarStrongCollarTargetV2)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
