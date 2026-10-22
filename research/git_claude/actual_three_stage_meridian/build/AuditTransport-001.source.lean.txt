import Transport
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
    `TorusCommutatorTarget, `TorusCommutator, `TransportTarget, `Transport]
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
    `Poincare4D.ThreeStageMeridian.transport_holds]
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
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_CP1B_L1_L2_L2B_L3_L4A_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.TransportAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : transportTarget := transport_holds

/-- Exact raw consumer of L4a. For `0 < s < 1` there is an actual homotopy of loops in the actual
quotient that:
- stays in `threeStagePrefix \ lowSpine`;
- starts at the z-rotation (to the power `ε`) of the descended face-B torus through the longitude
  crossing;
- ends at the w-rotation there;
- moves its basepoint once around the descended parent tube longitude. -/
theorem exact_raw_transport (T : LevelTree) (v : Vertex T 1) (s : unitInterval)
    (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1) :
    ∃ H : C(unitInterval × DifferentialGeometry.Topology.loopCircle, BlockUnion T),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ φ : ℝ, H (0, (φ : DifferentialGeometry.Topology.loopCircle)) = torusLoopPoint T v s (crossAngles T v +
        (Poincare4D.BoundaryPeriodicLocal.epsilon (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) *
          (2 * Real.pi * φ), 0))) ∧
      (∀ φ : ℝ, H (1, (φ : DifferentialGeometry.Topology.loopCircle)) =
        torusLoopPoint T v s (crossAngles T v + (0, 2 * Real.pi * φ))) ∧
      (∀ τ : unitInterval, H (τ, 0) = blockIn T 0 (T.children 0 v).1
        (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 v).1)
          (s, Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 v).1)
            (fun _ => T.kinkCount 1 v) (T.children 0 v).2
            ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
              (faceTheta (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) +
                ((τ : ℝ) : DifferentialGeometry.Topology.loopCircle)), longitudeNormal)))) := by
  obtain ⟨H, h0, h1, h2⟩ := transport_holds T v s hs0 hs
  exact ⟨⟨fun p => (H p).val, continuous_subtype_val.comp H.continuous⟩,
    fun p => (H p).2, h0, h1, h2⟩

end Poincare4D.TransportAudit

#print axioms Poincare4D.ThreeStageMeridian.transport_holds
#print axioms Poincare4D.TransportAudit.exact_raw_transport
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.TransportAudit.exact_raw_transport
  let some ci := env.find? n | throwError "Missing exact raw transport consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw transport consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "TRANSPORT_EXACT_RAW_CONSUMER_PASS"
