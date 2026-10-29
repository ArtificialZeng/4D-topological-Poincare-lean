import CrossParentPositiveMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCrossParentPositiveDeterminantGate
open Poincare4D.ActualCrossParentPositiveDeterminant
theorem gate_cross_parent : crossParentCoordinateOrientationTarget := crossParentCoordinateOrientationTarget_holds
end Poincare4D.ActualCrossParentPositiveDeterminantGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CrossParentPositiveTarget, `CrossParentJacobianTools, `CrossParentBaseAngleCore, `CrossParentRadialCore, `CrossParentPositiveMain, `AuditCrossParentPositive]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCrossParentPositive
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
  let mut stack : Array Name := #[`Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds]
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
    `Poincare4D.ActualCrossParentPositiveDeterminant.sourceStage,
    `Poincare4D.ActualCrossParentPositiveDeterminant.source_stage_derivative,
    `Poincare4D.ActualCrossParentPositiveDeterminant.source_stage_det,
    `Poincare4D.ActualCrossParentPositiveDeterminant.baseStage,
    `Poincare4D.ActualCrossParentPositiveDeterminant.base_stage_det,
    `Poincare4D.ActualCrossParentPositiveDeterminant.angleStage,
    `Poincare4D.ActualCrossParentPositiveDeterminant.angle_stage_det,
    `Poincare4D.ActualCrossParentPositiveDeterminant.radialPolarStage,
    `Poincare4D.ActualCrossParentPositiveDeterminant.radial_polar_det,
    `Poincare4D.ActualCrossParentPositiveDeterminant.radial_polar_det_positive,
    `Poincare4D.ActualCrossParentPositiveDeterminant.cross_parent_factorization,
    `Poincare4D.ActualCrossParentPositiveDeterminant.real_matrix,
    `Poincare4D.ActualCrossParentPositiveDeterminant.basis4,
    `Poincare4D.ActualCrossParentPositiveDeterminant.hmk,
    `Poincare4D.ActualCrossParentPositiveDeterminant.hdiv,
    `Poincare4D.ThreeStageSmoothAtlas.crossParent,
    `Poincare4D.ThreeStageSmoothAtlas.collarReal,
    `Poincare4D.ThreeStageSmoothAtlas.collarBase,
    `Poincare4D.ThreeStageSmoothAtlas.collarAngle,
    `Poincare4D.ThreeStageSmoothAtlas.collarRadius1,
    `Poincare4D.ThreeStageSmoothAtlas.collarRadius2,
    `Poincare4D.ThreeStageSmoothAtlas.smoothGraph,
    `Poincare4D.ThreeStageSmoothAtlas.smoothWeight,
    `Poincare4D.ThreeStageSmoothAtlas.cda_smoothGraph,
    `Poincare4D.ThreeStageSmoothAtlas.cda_smoothWeight,
    `Poincare4D.ThreeStageSmoothAtlas.sqrt_sum_bounds,
    `Poincare4D.ThreeStageSmoothAtlas.collarRadius_bounds,
    `Poincare4D.ThreeStageSmoothAtlas.expI,
    `Poincare4D.ThreeStageSmoothAtlas.hasDerivAt_expI,
    `Poincare4D.ThreeStageSmoothAtlas.norm_expI,
    `Poincare4D.BoundaryPeriodicLocal.left_lt_right,
    `LinearMap.det_toMatrix,
    `LinearMap.det_comp,
    `HasFDerivAt.sqrt,
    `HasFDerivAt.comp,
    `HasFDerivAt.smul,
    `HasFDerivAt.mul,
    `HasFDerivAt.fderiv,
    `fderiv_comp,
    `Complex.basisOneI,
    `Module.Basis.prod]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds
  let raw := `Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
