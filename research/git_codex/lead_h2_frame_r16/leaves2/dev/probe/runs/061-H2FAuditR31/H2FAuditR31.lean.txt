import H2FChosenAfterR31
import H2FChosenReadoutsR31
import H2FFootStretchR31
import H2FFrameR31
import H2FH345ReadoutsR31
import H2FMorseTileBandR31
import H2FMorseTileChartR31
import H2FMorseTileFacesR31
import H2FMorseTileGaugeR31
import H2FMorseTileInvariantR31
import H2FMorseTileNativeR31
import H2FMorseTileRetimeR31
import H2FNativeCutTileSeamR31
import H2FNativeSeamR31
import H2FNativeTileBarrierR31
import H2FNativeTileFirstIntegralR31
import H2FNativeTileVelocityR31
import H2FNormalizationR31
import H2FRadialStretchR31
import H2FSeamFrontierR31
import H2FStatementsR31
import H2FTileAdjunctionR31
import Lean

noncomputable section
open Set
namespace Poincare4D.H2F

/-- A NON-VACUOUS literal seam in the analytic tile and regular sector. -/
theorem real_tile_seam_R31 : ∃ x : ℝ × ℝ,
    x ∈ (quadraticTileR31 : Set (ℝ × ℝ)) ∩ regularTileBandR31 ∧
    tileHeightR31 x = 0 ∧ tileProductR31 x = 1 := by
  let seed : ℝ × ℝ := (1,1)
  have hp : tileProductR31 seed = 1 := by norm_num [tileProductR31,seed]
  have hpos : 0 < tileProductR31 seed := hp.symm ▸ zero_lt_one
  let x := tileRetimeR31 0 seed
  have ht : tileHeightR31 x = 0 := tileRetime_height_R31 0 hpos
  have hx : tileProductR31 x = 1 := (tileRetime_product_R31 0 hpos).trans hp
  refine ⟨x,⟨?_,?_⟩,ht,hx⟩
  · change max |tileHeightR31 x| (tileProductR31 x) ≤ 1
    rw [ht,hx]
    norm_num
  · change tileHeightR31 x ∈ Icc (-1) 1 ∧ tileProductR31 x ∈ Icc 1 2
    rw [ht,hx]
    norm_num

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[
    `H2FChosenAfterR31, `H2FChosenReadoutsR31, `H2FFootStretchR31,
    `H2FFrameR31, `H2FH345ReadoutsR31, `H2FMorseTileBandR31, `H2FMorseTileChartR31,
    `H2FMorseTileFacesR31, `H2FMorseTileGaugeR31, `H2FMorseTileInvariantR31,
    `H2FMorseTileNativeR31, `H2FMorseTileRetimeR31, `H2FNativeCutTileSeamR31,
    `H2FNativeSeamR31, `H2FNativeTileBarrierR31, `H2FNativeTileFirstIntegralR31,
    `H2FNativeTileVelocityR31, `H2FNormalizationR31,
    `H2FRadialStretchR31, `H2FSeamFrontierR31, `H2FStatementsR31,
    `H2FTileAdjunctionR31]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}"
  origin `Poincare4D.H2R5.H2TargetR21 `H2R5TargetR21
  origin `Poincare4D.H2F.ChosenB3PresentationR31 `H2FStatementsR31
  origin `Poincare4D.H2F.FrameDataR31 `H2FStatementsR31
  origin `Poincare4D.H2F.B3aTargetR31 `H2FStatementsR31
  origin `Poincare4D.H2F.b3aTargetR31_iff `H2FFrameR31
  origin `Poincare4D.H2F.h2Target_of_leaves_R31 `H2FFrameR31
  origin `Poincare4D.H2F.chosen_Bexport_R31 `H2FChosenReadoutsR31
  origin `Poincare4D.H2F.frame_h3_hypotheses_R31 `H2FFrameR31
  origin `Poincare4D.H2F.frame_joint_readout_R31 `H2FH345ReadoutsR31
  origin `Poincare4D.H2F.SidedCarrier.sided_rescaled_cannot_choose_R31 `H2FNormalizationR31
  origin `Poincare4D.H2F.universal_onlyFoot_iff_empty_R31 `H2FNativeSeamR31
  origin `Poincare4D.H2F.native_quadratic_tile_R31 `H2FMorseTileNativeR31
  origin `Poincare4D.H2F.nativeCutOnlyFoot_of_barrier_R31 `H2FNativeTileBarrierR31
  origin `Poincare4D.H2F.nativeCutOnlyFoot_of_placed_tile_R31 `H2FNativeTileFirstIntegralR31
  origin `Poincare4D.H2F.nativeTileInvariant_derivative_R31 `H2FNativeTileVelocityR31
  origin `Poincare4D.H2F.regularTileCollarR31 `H2FMorseTileBandR31
  origin `Poincare4D.H2F.nativeCutAdjunctionR31 `H2FTileAdjunctionR31
  origin `Poincare4D.H2F.openedWhole_not_after_R31 `H2FChosenAfterR31
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing R31 constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome ||
        (n.toString.splitOn ".").contains "_unsafe_rec" then
      throwError "Forbidden R31 declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown R31 closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard R31 axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.h2Target_of_leaves_R31,
      `Poincare4D.H2F.SidedCarrier.sided_rescaled_cannot_choose_R31,
      `Poincare4D.H2F.native_quadratic_tile_R31, `Poincare4D.H2F.real_tile_seam_R31,
      `Poincare4D.H2F.nativeCutOnlyFoot_of_placed_tile_R31] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F R31 FRAME AND TILE AUDIT PASS: {owned.size} owned, {done.size} resolved, axioms {axs}"

end Poincare4D.H2F
