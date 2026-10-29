import HalfModelPositiveMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualHalfModelPositiveDeterminantGate
open Poincare4D.ActualHalfModelPositiveDeterminant Poincare4D.ActualLocalFamilyNativeOrientation
theorem gate_half_model : halfModelCoordinatePositiveTarget := halfModelCoordinatePositiveTarget_holds
end Poincare4D.ActualHalfModelPositiveDeterminantGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`HalfAxisScaleCore, `HalfExpLogJacobianCore, `HalfModelPositiveMain, `AuditHalfModelPositive]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditHalfModelPositive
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
  let mut stack : Array Name := #[`Poincare4D.ActualHalfModelPositiveDeterminant.halfModelCoordinatePositiveTarget_holds]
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
    `Poincare4D.ActualHalfModelPositiveDeterminant.axisScale,
    `Poincare4D.ActualHalfModelPositiveDeterminant.axisScale_det,
    `Poincare4D.ActualHalfModelPositiveDeterminant.expMap_hasFDerivAt,
    `Poincare4D.ActualHalfModelPositiveDeterminant.logMap_hasFDerivAt,
    `Poincare4D.ActualHalfModelPositiveDeterminant.expMap_fderiv_det_pos,
    `Poincare4D.ActualHalfModelPositiveDeterminant.logMap_fderiv_det_pos,
    `Poincare4D.ActualHalfModelPositiveDeterminant.ambientConjugate,
    `Poincare4D.ActualHalfModelPositiveDeterminant.ambientConjugate_det,
    `Poincare4D.ActualHalfModelPositiveDeterminant.physical_conjugate_hasFDerivAt,
    `Poincare4D.ThreeStageSmoothAtlas.expMap,
    `Poincare4D.ThreeStageSmoothAtlas.logMap,
    `Poincare4D.InteriorHalfSpace.euclideanProduct,
    `Poincare4D.GlobalPlumbingInteriorAtlas.ambientEquiv,
    `LinearMap.det_conj,
    `LinearMap.det_prodMap,
    `LinearMap.det_comp,
    `HasFDerivAt.comp,
    `HasFDerivAt.exp,
    `HasFDerivAt.log,
    `HasFDerivAt.fderiv,
    `ContinuousLinearMap.hasFDerivAt,
    `ContinuousLinearEquiv.hasFDerivAt,
    `Real.exp_pos,
    `inv_pos]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualHalfModelPositiveDeterminant.halfModelCoordinatePositiveTarget_holds
  let raw := `Poincare4D.ActualLocalFamilyNativeOrientation.halfModelCoordinatePositiveTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
