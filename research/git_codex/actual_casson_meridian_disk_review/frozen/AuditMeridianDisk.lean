import MeridianDisk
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
    `LongitudeNullTarget, `ChildTorus, `PushoffDisk, `LongitudeNull, `MeridianDisk]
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
    `Poincare4D.ThreeStageMeridian.longitudeNull_holds,
    `Poincare4D.ThreeStageMeridian.q_commutator,
    `Poincare4D.ThreeStageMeridian.zEps_homotopic_wCross,
    `Poincare4D.ThreeStageMeridian.cornerCommutator_null,
    `Poincare4D.ThreeStageMeridian.square_combo_ne,
    `Poincare4D.ThreeStageMeridian.cornerLoop_eq,
    `Poincare4D.ThreeStageMeridian.squareEnd_null,
    `Poincare4D.ThreeStageMeridian.lemma41_meridian_filling]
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
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
  for n in required do
    unless env.contains n do throwError "Missing required proof: {n}"
  let some cp2 := env.find? `Poincare4D.ThreeStageMeridian.lemma41_meridian_filling
    | throwError "Missing CP2 proof"
  unless cp2.type == target do throwError "CP2 proof does not have the frozen target type"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CP2_DISK_TARGET_PROVED_EXACT_FROZEN_TYPE"
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_CP1B_L1_L2_L2B_L3_L4A_L4B_L4C_L5_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.MeridianDiskAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : transportTarget := transport_holds
example : longitudeNullTarget := longitudeNull_holds
example : lemma41_meridian_filling_target := lemma41_meridian_filling

/-- Exact raw consumer of CP2. For every depth-1 vertex `v` there is an actual continuous map of the
closed unit disk into the actual quotient `BlockUnion T` such that:
- it stays in `threeStagePrefix \ lowSpine`;
- on the unit circle it is the raw small normal meridian `meridianPoint T v` of the second-stage core. -/
theorem exact_raw_meridian_disk (T : LevelTree) (hT : Poincare4D.CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) :
    ∃ F : C(Metric.closedBall (0 : ℂ) 1, BlockUnion T),
      (∀ p, F p ∈ threeStagePrefix T \ lowSpine T) ∧
      ∀ z : Metric.sphere (0 : ℂ) 1,
        F ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = meridianPoint T v z := by
  obtain ⟨F, hF⟩ := lemma41_meridian_filling T hT v
  exact ⟨⟨fun p => (F p).val, continuous_subtype_val.comp F.continuous⟩, fun p => (F p).2,
    fun z => congrArg Subtype.val (hF z)⟩

end Poincare4D.MeridianDiskAudit

#print axioms Poincare4D.ThreeStageMeridian.lemma41_meridian_filling
#print axioms Poincare4D.MeridianDiskAudit.exact_raw_meridian_disk
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.MeridianDiskAudit.exact_raw_meridian_disk
  let some ci := env.find? n | throwError "Missing exact raw meridian-disk consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw meridian-disk consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "MERIDIAN_DISK_EXACT_RAW_CONSUMER_PASS"
