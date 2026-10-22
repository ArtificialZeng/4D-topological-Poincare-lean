import ChildTorus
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
    `LongitudeNullTarget, `ChildTorus]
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
    `Poincare4D.ThreeStageMeridian.child_lineLoop_null]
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
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_CP1B_L1_L2_L2B_L3_L4A_L4C1_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ChildTorusAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : transportTarget := transport_holds

/-- Exact raw consumer of the L4c local step. Let `u` be a depth-2 vertex, `v` its parent and `j` its
kink, with integer sign `ε`. Then every face-B torus line loop of slope `±(-ε, 1)` in the child block
`v` at `j` is contracted, inside `threeStagePrefix \ lowSpine` of the actual quotient, to a point. -/
theorem exact_raw_child_null (T : LevelTree) (u : Vertex T 2) (α β : Circle) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    ∃ H : C(unitInterval × DifferentialGeometry.Topology.loopCircle, BlockUnion T),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ θ, H (0, θ) = blockIn T 1 (T.children 1 u).1
        (Poincare4D.FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 u).1) (T.children 1 u).2
          (circlePatch (T.sign 1 (T.children 1 u).1 (T.children 1 u).2)
            (α * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^
              (-(epsZ (T.sign 1 (T.children 1 u).1 (T.children 1 u).2)) * k),
             β * Poincare4D.FiniteOuterTorusTwist.phaseCoordinate θ ^ k)))) ∧
      ∃ x, ∀ θ, H (1, θ) = x := by
  obtain ⟨x, ⟨F⟩⟩ := child_lineLoop_null T u α β k hk
  exact ⟨⟨fun p => (F p).val, continuous_subtype_val.comp F.continuous⟩, fun p => (F p).2,
    fun θ => congrArg Subtype.val (F.apply_zero θ), x.val, fun θ => congrArg Subtype.val (F.apply_one θ)⟩

end Poincare4D.ChildTorusAudit

#print axioms Poincare4D.ThreeStageMeridian.child_lineLoop_null
#print axioms Poincare4D.ChildTorusAudit.exact_raw_child_null
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ChildTorusAudit.exact_raw_child_null
  let some ci := env.find? n | throwError "Missing exact raw child consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw child consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "CHILD_TORUS_EXACT_RAW_CONSUMER_PASS"
