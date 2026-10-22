import LongitudeNull
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageMeridian.cp1Target, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.cp1bTarget, `SpineFaithfulTarget),
    (`Poincare4D.ThreeStageMeridian.SpineModel, `SpineFaithfulTarget),
    (`Poincare4D.ThreeStageMeridian.spineGlue, `SpineFaithfulTarget),
    (`Poincare4D.ThreeStageMeridian.cylinderDescentTarget, `CylinderDescentTarget),
    (`Poincare4D.ThreeStageMeridian.descendedMeridian, `CylinderDescentTarget),
    (`Poincare4D.ThreeStageMeridian.tubeMeridianTarget, `TubeMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.descendedAt, `TubeMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.torusCommutatorTarget, `TorusCommutatorTarget),
    (`Poincare4D.ThreeStageMeridian.squareLoop, `TorusCommutatorTarget),
    (`Poincare4D.ThreeStageMeridian.facePatch, `TorusCommutatorTarget),
    (`Poincare4D.ThreeStageMeridian.transportTarget, `TransportTarget),
    (`Poincare4D.ThreeStageMeridian.tubeLongitude, `TransportTarget),
    (`Poincare4D.ThreeStageMeridian.longitudeNullTarget, `LongitudeNullTarget),
    (`Poincare4D.ThreeStageMeridian.tubeLongitudeLoop, `LongitudeNullTarget),
    (`Poincare4D.ExplicitPeriodicTube.tube, `Poincare4D.ExplicitPeriodicTube),
    (`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target, `MeridianFillingTarget),
    (`Poincare4D.ThreeStageMeridian.seamSlideTarget, `MeridianFillingTarget),
    (`Poincare4D.FiniteKinkRetraction.homotopyFun, `Poincare4D.FiniteKinkRetraction),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ThreeStageMeridianTarget, `ThreeStageMeridian,
    `MeridianFillingTarget, `MeridianFilling, `SpineFaithfulTarget, `SpineFaithful,
    `CylinderDescentTarget, `CylinderDescent, `TubeMeridianTarget, `TubeMeridian,
    `TorusCommutatorTarget, `TorusCommutator, `TransportTarget, `Transport,
    `LongitudeNullTarget, `ChildTorus, `PushoffDisk, `LongitudeNull]
  let required : Array Name := #[`Poincare4D.ThreeStageMeridian.cp1,
    `Poincare4D.ThreeStageMeridian.cp1b,
    `Poincare4D.ThreeStageMeridian.track_injective,
    `Poincare4D.ThreeStageMeridian.spineHomeomorph,
    `Poincare4D.ThreeStageMeridian.seamSlide_holds,
    `Poincare4D.ThreeStageMeridian.cylinderDescent_holds,
    `Poincare4D.ThreeStageMeridian.tubeMeridian_holds,
    `Poincare4D.ThreeStageMeridian.coreCircle_face,
    `Poincare4D.ThreeStageMeridian.torusCommutator_holds,
    `Poincare4D.ThreeStageMeridian.rootBlockTrack_mem,
    `Poincare4D.ThreeStageMeridian.transport_holds,
    `Poincare4D.ThreeStageMeridian.lineLoop_null_core,
    `Poincare4D.ThreeStageMeridian.lineLoop_null,
    `Poincare4D.ThreeStageMeridian.depth2_mem,
    `Poincare4D.ThreeStageMeridian.depthTwoLoop_null,
    `Poincare4D.ThreeStageMeridian.childTransport_zero,
    `Poincare4D.ThreeStageMeridian.childTransport_one,
    `Poincare4D.ThreeStageMeridian.childTransport_track,
    `Poincare4D.ThreeStageMeridian.child_lineLoop_null,
    `Poincare4D.ThreeStageMeridian.pushOff_eq_sheet,
    `Poincare4D.ThreeStageMeridian.holeLoop_null,
    `Poincare4D.ThreeStageMeridian.pushDisk,
    `Poincare4D.ThreeStageMeridian.holeExp_sum,
    `Poincare4D.ThreeStageMeridian.boundaryHomotopy_zero,
    `Poincare4D.ThreeStageMeridian.boundaryHomotopy_one,
    `Poincare4D.ThreeStageMeridian.correctedParallel_null,
    `Poincare4D.ThreeStageMeridian.longitudeAt_mem,
    `Poincare4D.ThreeStageMeridian.longitudeNull_holds]
  let target : Expr := mkConst `Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.type == target then
          throwError "CP2 disk target claimed (not proved in this checkpoint): {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
  for n in required do
    unless env.contains n do throwError "Missing required proof: {n}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CP2_DISK_TARGET_NOT_CLAIMED"
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_CP1B_L1_L2_L2B_L3_L4A_L4B_L4C_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.LongitudeNullAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : transportTarget := transport_holds
example : longitudeNullTarget := longitudeNull_holds

/-- Exact raw consumer of L4b/L4c. For `0 < s < 1` the parent's generator-tube longitude with real normal
`meridianRadius`, descended for time `s` by the actual SDR, is contracted to a point by an actual
homotopy of loops in the actual quotient that stays in `threeStagePrefix \ lowSpine`. -/
theorem exact_raw_longitude_null (T : LevelTree) (v : Vertex T 1) (s : unitInterval)
    (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1) :
    ∃ H : C(unitInterval × DifferentialGeometry.Topology.loopCircle, BlockUnion T),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ θ, H (0, θ) = blockIn T 0 (T.children 0 v).1
        (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 v).1)
          (s, Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 v).1)
            (fun _ => T.kinkCount 1 v) (T.children 0 v).2
            ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
              (faceTheta (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) + θ), longitudeNormal)))) ∧
      ∃ x, ∀ θ, H (1, θ) = x := by
  obtain ⟨H, h0, x, h1⟩ := longitudeNull_holds T v s hs0 hs
  exact ⟨⟨fun p => (H p).val, continuous_subtype_val.comp H.continuous⟩, fun p => (H p).2, h0, x.val,
    fun θ => congrArg Subtype.val (h1 θ)⟩

end Poincare4D.LongitudeNullAudit

#print axioms Poincare4D.ThreeStageMeridian.longitudeNull_holds
#print axioms Poincare4D.LongitudeNullAudit.exact_raw_longitude_null
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.LongitudeNullAudit.exact_raw_longitude_null
  let some ci := env.find? n | throwError "Missing exact raw longitude consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw longitude consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "LONGITUDE_NULL_EXACT_RAW_CONSUMER_PASS"
