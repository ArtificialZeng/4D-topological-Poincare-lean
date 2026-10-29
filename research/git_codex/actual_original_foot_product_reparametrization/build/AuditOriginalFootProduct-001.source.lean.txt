import OriginalFootProductForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProductGate
open Poincare4D.ActualOriginalFootProduct
theorem gate_actual_original_inputs : originalFootProductPairTarget := originalFootProductPairTarget_holds
example : footCoordinateInverseTarget := footCoordinateInverseTarget_holds
example : footProductReparamTarget := footProductReparamTarget_holds
example : originalFootProductFromReadyTarget := originalFootProductFromReadyTarget_holds
example := originalFootProductCapReady_forget
example := originalFootProductCapPair_forget
end Poincare4D.ActualOriginalFootProductGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FootProductReparamTarget, `OriginalFootProductTarget, `FootProductModelCore, `FootCoordinateInverseCore, `FootProductRoomCore, `FootProductMapCore, `FootProductJetCore, `FootProductNativeCore, `FootProductReparamCore, `OriginalFootProductSupply, `OriginalFootProductCore, `OriginalFootProductMain, `OriginalFootProductForget, `AuditOriginalFootProduct]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFootProduct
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFootProduct.originalFootProductPairTarget_holds]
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
    `Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalPairTarget_holds,
    `Poincare4D.ActualOriginalFootProduct.produce_coordinate_inverse,
    `Poincare4D.ActualOriginalFootProduct.full_coordinate_open_embedding,
    `Poincare4D.ActualOriginalFootProduct.full_coordinate_local,
    `OpenPartialHomeomorph.ofContinuousOpenRestrict,
    `OpenPartialHomeomorph.contDiffAt_symm,
    `Set.InjOn.toPartialEquiv,
    `Poincare4D.ActualOriginalFootProduct.produce_product_target_room,
    `Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius,
    `Poincare4D.ActualOriginalFootProduct.standardFootDiffeomorph,
    `Poincare4D.ActualOriginalFootProduct.centerNormal,
    `Poincare4D.ActualOriginalFootProduct.productChange,
    `Poincare4D.ActualOriginalFootProduct.productChange_maps,
    `Poincare4D.ActualOriginalFootProduct.productChange_identity,
    `Poincare4D.ActualOriginalFootProduct.productChange_zero,
    `Poincare4D.ActualOriginalFootProduct.productChange_ambient_zero,
    `Poincare4D.ActualOriginalFootProduct.productChange_local,
    `Poincare4D.ActualOriginalFootProduct.productChange_open_embedding,
    `Poincare4D.ActualOriginalFootProduct.productChange_reverse_left,
    `Poincare4D.ActualOriginalFootProduct.productChange_reverse_right,
    `Poincare4D.ActualOriginalFootProduct.productChange_zero_derivative,
    `Poincare4D.ActualOriginalFootProduct.productChange_native_normal,
    `Poincare4D.ActualOriginalFootProduct.productChange_native_quotient,
    `Poincare4D.ActualOriginalFootProduct.product_native_derivative,
    `mfderiv_comp,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.jet,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootNormalData.derivative_eq,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootNormalData.inverse_eq,
    `Poincare4D.ActualNormalTransition.trueNormalQuotientEquiv,
    `Poincare4D.ActualOriginalFootProduct.footProductReparamTarget_holds,
    `Poincare4D.ActualOriginalFootProduct.product_ready_of_foot,
    `Poincare4D.ActualOriginalFootProduct.all_original_foot_products,
    `Poincare4D.ActualOriginalFootProduct.originalFootProductFromReadyTarget_holds,
    `Poincare4D.ActualOriginalFootProduct.product_native_smooth,
    `Poincare4D.ActualOriginalFootProduct.standardFootProduct_hasFDeriv,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.open_embedding,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.local_diffeomorph]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalFootProduct.footCoordinateInverseTarget_holds,
        `Poincare4D.ActualOriginalFootProduct.footCoordinateInverseTarget),
      (`Poincare4D.ActualOriginalFootProduct.footProductReparamTarget_holds,
        `Poincare4D.ActualOriginalFootProduct.footProductReparamTarget),
      (`Poincare4D.ActualOriginalFootProduct.originalFootProductFromReadyTarget_holds,
        `Poincare4D.ActualOriginalFootProduct.originalFootProductFromReadyTarget),
      (`Poincare4D.ActualOriginalFootProduct.originalFootProductPairTarget_holds,
        `Poincare4D.ActualOriginalFootProduct.originalFootProductPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
