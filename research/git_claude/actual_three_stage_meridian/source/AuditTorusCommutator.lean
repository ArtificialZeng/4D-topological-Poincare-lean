import TorusCommutator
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
    `TorusCommutatorTarget, `TorusCommutator]
  let required : Array Name := #[`Poincare4D.ThreeStageMeridian.cp1,
    `Poincare4D.ThreeStageMeridian.cp1b,
    `Poincare4D.ThreeStageMeridian.track_injective,
    `Poincare4D.ThreeStageMeridian.spineHomeomorph,
    `Poincare4D.ThreeStageMeridian.seamSlide_holds,
    `Poincare4D.ThreeStageMeridian.cylinderDescent_holds,
    `Poincare4D.ThreeStageMeridian.tubeMeridian_holds,
    `Poincare4D.ThreeStageMeridian.coreCircle_face,
    `Poincare4D.ThreeStageMeridian.torusCommutator_holds]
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
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_CP1B_L1_L2_L2B_L3_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.TorusCommutatorAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : torusCommutatorTarget := torusCommutator_holds

/-- Exact raw consumer of L3. Fix any phase `c` and any time `0 < s < 1`. There is an actual free
homotopy of loops in the actual quotient that:
- stays in `threeStagePrefix \ lowSpine`;
- starts at the parent's generator-tube normal circle at the crossing, pushed for time `s` along the
  parent's actual SDR;
- ends at the SDR image of the boundary of the square of half-side `π` around the puncture `P` on the
  face-B torus.
The face-B torus points are literally `(nR · e^{i a₁}, (nR + gap/2) · e^{i a₂})` in the root's local
plumbing coordinates of the child's kink (`realization_facePatch`). -/
theorem exact_raw_torus_square (T : LevelTree) (v : Vertex T 1) (c : Circle) (s : unitInterval)
    (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1) :
    (∃ H : C(unitInterval × Metric.sphere (0 : ℂ) 1, BlockUnion T),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ z, H (0, z) = blockIn T 0 (T.children 0 v).1
        (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 v).1)
          (s, Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 v).1)
            (fun _ => T.kinkCount 1 v) (T.children 0 v).2 (tubeNormalAt (T.kinkCount 1 v) (faceBPoint T v) c z)))) ∧
      (∀ z, H (1, z) = blockIn T 0 (T.children 0 v).1
        (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 v).1)
          (s, Poincare4D.FiniteKinkPlumbing.localInclusion (T.sign 0 (T.children 0 v).1) (T.children 0 v).2
            (facePatch (T.sign 0 (T.children 0 v).1 (T.children 0 v).2)
              (facePuncture (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) + Real.pi • squareDir z)))))) ∧
    ∀ (negative : Bool) (a : ℝ × ℝ),
      Poincare4D.KinkyPlumbing.closedRealization negative (by norm_num) (facePatch negative a) =
        (Poincare4D.GlobalSelfPlumbing.normalRadius • (Circle.exp a.1 : ℂ),
          (Poincare4D.GlobalSelfPlumbing.normalRadius + Poincare4D.BoundaryPeriodicLocal.gap / 2) •
            (Circle.exp a.2 : ℂ)) := by
  refine ⟨?_, fun negative a => realization_facePatch negative a⟩
  obtain ⟨H, h0, h1⟩ := torusCommutator_holds T v c s hs0 hs
  exact ⟨⟨fun p => (H p).val, continuous_subtype_val.comp H.continuous⟩,
    fun p => (H p).2, h0, h1⟩

end Poincare4D.TorusCommutatorAudit

#print axioms Poincare4D.ThreeStageMeridian.torusCommutator_holds
#print axioms Poincare4D.TorusCommutatorAudit.exact_raw_torus_square
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.TorusCommutatorAudit.exact_raw_torus_square
  let some ci := env.find? n | throwError "Missing exact raw torus-square consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw torus-square consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "TORUS_SQUARE_EXACT_RAW_CONSUMER_PASS"
