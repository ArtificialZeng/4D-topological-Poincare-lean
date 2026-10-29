import BlockPositivePhysicalCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBlockPositivePhysicalChangesGate
open ActualBlockPositivePhysicalChanges
theorem gate_actual_block : positiveBlockFamilyTarget := actualBlockPositivePhysicalChangesTarget_holds
end Poincare4D.ActualBlockPositivePhysicalChangesGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`BlockPositivePhysicalTarget, `BlockSignedSwapDerivativeCore,
    `BlockPositivePhysicalCore, `AuditBlockPositivePhysical]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditBlockPositivePhysical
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
  let mut stack : Array Name := #[
    `Poincare4D.ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in actual proof closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualBlockPositivePhysicalChanges.positiveBlockFamilyTarget,
    `Poincare4D.ActualBlockPositivePhysicalChanges.plumbSwap_affine,
    `Poincare4D.ActualBlockPositivePhysicalChanges.plumbSwapInv_affine,
    `Poincare4D.ActualBlockPositivePhysicalChanges.hasFDerivAt_plumbSwap,
    `Poincare4D.ActualBlockPositivePhysicalChanges.hasFDerivAt_plumbSwapInv,
    `Poincare4D.ActualBlockPositivePhysicalChanges.det_fderiv_plumbSwap,
    `Poincare4D.ActualBlockPositivePhysicalChanges.det_fderiv_plumbSwapInv,
    `Poincare4D.ActualLocalFamilyNativeOrientation.PositivePhysicalChanges,
    `Poincare4D.ThreeStageSmoothAtlas.blockSrc,
    `Poincare4D.ThreeStageSmoothAtlas.blockMap,
    `Poincare4D.ThreeStageSmoothAtlas.plumbSwap,
    `Poincare4D.ThreeStageSmoothAtlas.plumbSwapInv,
    `Poincare4D.ThreeStageSmoothAtlas.contDiff_plumbSwap,
    `Poincare4D.ThreeStageSmoothAtlas.contDiff_plumbSwapInv,
    `Poincare4D.ThreeStageSmoothAtlas.plumbing_overlap,
    `Poincare4D.ThreeStageSmoothAtlas.plumbSwap_leftInverse,
    `Poincare4D.ThreeStageSmoothAtlas.diskChart_eq_outsideChart,
    `Poincare4D.ThreeStageSmoothAtlas.diskChart_injective,
    `Poincare4D.ThreeStageSmoothAtlas.diskChart_disjoint,
    `Poincare4D.FiniteNormalGerms.isOpenEmbedding_outsideChart,
    `Poincare4D.KinkyPlumbing.signedSwap,
    `Poincare4D.KinkyPlumbing.signedSwap_apply,
    `Poincare4D.KinkyPlumbing.det_planeTwist,
    `Poincare4D.PlumbingPushOffLocalSigns.det_signedSwap,
    `Poincare4D.PlumbingPushOffLocalSigns.det_planeSwap]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[
      `Poincare4D.FiniteOrientationTransitions.ChartIndex,
      `Poincare4D.FiniteOrientationTransitions.positive_actual_overlap,
      `Poincare4D.FiniteOrientationTransitions.chartMap_overlap_transition] do
    if seen.contains n then throwError "Different finite chart family used: {n}"
    liftIO <| IO.println s!"EXCLUDES_DIFFERENT_ATLAS {n}"
  let producer := `Poincare4D.ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds
  let raw := `Poincare4D.ActualBlockPositivePhysicalChanges.positiveBlockFamilyTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
