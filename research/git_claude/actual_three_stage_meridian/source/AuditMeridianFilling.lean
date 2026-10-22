import MeridianFilling
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageMeridian.cp1Target, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target, `MeridianFillingTarget),
    (`Poincare4D.ThreeStageMeridian.seamSlideTarget, `MeridianFillingTarget),
    (`Poincare4D.ThreeStageMeridian.secondCoreMeridian, `ThreeStageMeridian),
    (`Poincare4D.CoreCassonTarget.NoTerminalVertices, `CandidateTargets),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ThreeStageMeridianTarget, `ThreeStageMeridian,
    `MeridianFillingTarget, `MeridianFilling]
  let required : Array Name := #[`Poincare4D.ThreeStageMeridian.cp1,
    `Poincare4D.ThreeStageMeridian.seamSlide_holds,
    `Poincare4D.ThreeStageMeridian.child_point_not_mem_lowSpine]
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
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_LEAF1_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.MeridianFillingAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

example : seamSlideTarget := seamSlide_holds

/-- Exact raw consumer of the first leaf. There is an actual free homotopy of loops in the actual
quotient that:
- stays in `threeStagePrefix \ lowSpine`;
- starts at the second-core meridian;
- ends at a full normal circle of the parent's explicit generator tube at the cylinder top. -/
theorem exact_raw_seam_slide (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) :
    ∃ (H : C(unitInterval × Metric.sphere (0 : ℂ) 1, BlockUnion T)) (c : Circle),
      (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ z, H (0, z) = blockIn T 1 v (Poincare4D.FiniteKinkPlumbing.outsideInclusion (T.sign 1 v)
        (meridianOutside (T.kinkCount 1 v) z))) ∧
      (∀ z : Metric.sphere (0 : ℂ) 1, H (1, z) =
        blockIn T 0 (T.children 0 v).1
          (Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 v).1)
            (fun _ => T.kinkCount 1 v) (T.children 0 v).2
            (seamPoint (T.kinkCount 1 v), ⟨meridianRadius • ((c : ℂ) * (z : ℂ)), by
              rw [mem_closedBall_zero_iff, norm_smul, norm_mul, Circle.norm_coe, one_mul,
                mem_sphere_zero_iff_norm.mp z.2,
                Real.norm_of_nonneg (by norm_num [meridianRadius, Poincare4D.GlobalSelfPlumbing.normalRadius])]
              norm_num [meridianRadius, Poincare4D.GlobalSelfPlumbing.normalRadius]⟩))) := by
  obtain ⟨⟨H, h0, h1⟩, c, hc⟩ := seamSlide_holds T v
  exact ⟨⟨fun p => (H p).val, continuous_subtype_val.comp H.continuous⟩, c,
    fun p => (H p).2, h0, fun z => (h1 z).trans (hc z)⟩

end Poincare4D.MeridianFillingAudit

#print axioms Poincare4D.ThreeStageMeridian.seamSlide_holds
#print axioms Poincare4D.MeridianFillingAudit.exact_raw_seam_slide
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.MeridianFillingAudit.exact_raw_seam_slide
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw seam-slide consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw seam-slide consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "SEAM_SLIDE_EXACT_RAW_CONSUMER_PASS"
