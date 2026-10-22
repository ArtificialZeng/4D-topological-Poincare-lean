import SeamFormula
import SeamChart
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageSmoothAtlas.outsideArcFormulaTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.gammaJacobianTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChartTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget, `SeamTarget),
    (`Poincare4D.ThreeStageSmoothAtlas.actualSmoothAtlasTarget, `SmoothAtlasTarget),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.ExplicitFiniteGeneratorTubes.tube, `Poincare4D.ExplicitFiniteGeneratorTubes),
    (`Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_spec, `Poincare4D.ExplicitFiniteGeneratorTubes),
    (`Poincare4D.ExplicitProtectedTube.tube_apply, `Poincare4D.ExplicitProtectedTube),
    (`Poincare4D.BoundaryPeriodicFamily.periodicFamily, `Poincare4D.BoundaryPeriodicFamily),
    (`Poincare4D.BoundaryPeriodicFamily.faces_one, `Poincare4D.BoundaryPeriodicFamily),
    (`Poincare4D.BoundaryPeriodicOutside.gamma, `Poincare4D.BoundaryPeriodicOutside),
    (`Poincare4D.BoundaryPeriodicOutside.contDiff_gamma, `Poincare4D.BoundaryPeriodicOutside),
    (`Poincare4D.ParametricCirclePasting.closedPath, `Poincare4D.ParametricCirclePasting),
    (`Poincare4D.FiniteKinkGeneratorTubes.oldMap_outside, `Poincare4D.FiniteCommonGeneratorBlocks),
    (`Poincare4D.FiniteKinkGeneratorTubes.actualMap_outside, `Poincare4D.FiniteCommonGeneratorBlocks),
    (`Poincare4D.FiniteCorrectedOuterMark.correctedMark, `Poincare4D.FiniteCorrectedOuterMark),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
    (`Poincare4D.ThreeStageMeridian.lowSpine, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.threeStagePrefix, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.depth2_mem, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.child_mem, `ChildTorus),
    (`Poincare4D.ThreeStageMeridian.outside_not_core, `MeridianFilling),
    (`Poincare4D.FiniteNormalGerms.outsideChart, `Poincare4D.FiniteNormalCharts),
    (`Poincare4D.FiniteNormalGerms.outsideSource, `Poincare4D.FiniteNormalCharts)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SeamTarget, `SeamJacobian, `SeamFormula, `SeamCoords, `SeamQuotient, `SeamChart]
  let required : Array Name := #[`Poincare4D.ThreeStageSmoothAtlas.jac_pos,
    `Poincare4D.ThreeStageSmoothAtlas.jac_eq, `Poincare4D.ThreeStageSmoothAtlas.fderiv_gamma_isInvertible,
    `Poincare4D.ThreeStageSmoothAtlas.gamma_mem_corridor, `Poincare4D.ThreeStageSmoothAtlas.periodicFamily_outside,
    `Poincare4D.ThreeStageSmoothAtlas.gammaJacobian_holds, `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
    `Poincare4D.ThreeStageSmoothAtlas.fderiv_parentCoord_isInvertible, `Poincare4D.ThreeStageSmoothAtlas.ift_package,
    `Poincare4D.ThreeStageSmoothAtlas.parentCoord_injOn, `Poincare4D.ThreeStageSmoothAtlas.childInv_childCoord,
    `Poincare4D.ThreeStageSmoothAtlas.childCoord_childInv, `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_childInv,
    `Poincare4D.ThreeStageSmoothAtlas.explicitAttachMap_ne_correctedMark,
    `Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion, `Poincare4D.ThreeStageSmoothAtlas.seam_agree,
    `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_seamChart, `Poincare4D.ThreeStageSmoothAtlas.seamChart_mem,
    `Poincare4D.ThreeStageSmoothAtlas.seamChart_cover, `Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChart_holds]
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
  for (p, t) in #[(`Poincare4D.ThreeStageSmoothAtlas.gammaJacobian_holds,
      `Poincare4D.ThreeStageSmoothAtlas.gammaJacobianTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds,
        `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormulaTarget),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChart_holds,
        `Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChartTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  -- the proofs consume the original seam edge, the proved formula, the IFT and the quotient openness
  let usedBy (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError "Missing proof body {n}"
  for (p, c) in #[(`Poincare4D.ThreeStageSmoothAtlas.seam_agree,
      `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam),
      (`Poincare4D.ThreeStageSmoothAtlas.eam_seamPoint, `Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds),
      (`Poincare4D.ThreeStageSmoothAtlas.isOpenMap_seamChart, `Poincare4D.ThreeStageSmoothAtlas.isOpen_seam_blockUnion),
      (`Poincare4D.ThreeStageSmoothAtlas.isOpenMap_seamChart, `Poincare4D.ThreeStageSmoothAtlas.ift_package),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChart_holds, `Poincare4D.ThreeStageSmoothAtlas.ift_package),
      (`Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChart_holds,
        `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_seamChart),
      (`Poincare4D.ThreeStageSmoothAtlas.seamChart_mem, `Poincare4D.ThreeStageMeridian.child_mem),
      (`Poincare4D.ThreeStageSmoothAtlas.seamChart_mem, `Poincare4D.ThreeStageMeridian.depth2_mem)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "SEAM_LEAVES_GAMMA_JACOBIAN_OUTSIDE_ARC_FORMULA_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OUTSIDE_ARC_SEAM_CHART_PROVED_EXACT_FROZEN_TYPE"
  liftIO <| IO.println "SEAM_ATLAS_TARGET_AND_MAIN_ACTUAL_SMOOTH_ATLAS_TARGET_OPEN_NOT_CLAIMED"
  liftIO <| IO.println "SEAM_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlasAudit

open scoped ContDiff

open Poincare4D.ThreeStageSmoothAtlas
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected

/-- Exact raw consumer: on the ORIGINAL quotient, for every depth-2 vertex `w` and every corrected seam point
over the outside arc, the child's corrected mark equals the parent's outside point with the raw coordinates
`(4k + gamma(2 − 2τ, Re ζ), normalRadius · exp(i·normalAngle(2 − 2τ, Re ζ, Im ζ)))`, where
`ζ = (δ/normalRadius)·n`. The proof uses the original edge `Edge.seam` and the proved formula. -/
theorem exact_raw_seam_outside_formula (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2) (τ : ℝ) (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (nn : Metric.closedBall (0 : ℂ) Poincare4D.GlobalSelfPlumbing.normalRadius) :
    ∃ o : Poincare4D.FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1),
      blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w)
          ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            (τ : DifferentialGeometry.Topology.loopCircle), nn)) =
        blockIn T 1 (T.children 1 w).1 (Poincare4D.FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) o) ∧
      (o.1 : ℂ) = ((4 * ((T.children 1 w).2 : ℝ) : ℝ) : ℂ) +
        Poincare4D.BoundaryPeriodicOutside.gamma (2 - 2 * τ)
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 /
            Poincare4D.GlobalSelfPlumbing.normalRadius) • (nn : ℂ)).re ∧
      (o.2 : ℂ) = Poincare4D.GlobalSelfPlumbing.normalRadius •
        (Circle.exp (Poincare4D.BoundaryPeriodicFamily.normalAngle (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (2 - 2 * τ)
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 /
            Poincare4D.GlobalSelfPlumbing.normalRadius) • (nn : ℂ)).re
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 /
            Poincare4D.GlobalSelfPlumbing.normalRadius) • (nn : ℂ)).im) : ℂ) := by
  obtain ⟨o, ho, hc⟩ := outsideArcFormula_holds _ (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
    (T.children 1 w).2 τ hτ nn
  have hseam : blockIn T 1 (T.children 1 w).1
      (Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
        (T.children 1 w).2 ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
          (τ : DifferentialGeometry.Topology.loopCircle), nn)) =
      blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w)
        ((Poincare4D.FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
          (τ : DifferentialGeometry.Topology.loopCircle), nn)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Edge.seam 1 w _))
  refine ⟨o, hseam.symm.trans (congrArg (blockIn T 1 (T.children 1 w).1) ho), ?_, ?_⟩
  · have := congrArg Prod.fst hc
    simp only [parentCoord, Complex.ofReal_re] at this
    rw [this]
    rfl
  · have := congrArg Prod.snd hc
    simp only [parentCoord, Complex.ofReal_re, Complex.ofReal_im, add_zero] at this
    exact this

/-- Exact raw consumer of the seam chart, on the ORIGINAL complement `T₃ − C₁₋₂` (as a subspace of the
ORIGINAL quotient). For every depth-2 vertex `w` there is an open embedding `Φ` of the raw open box
`S = {1/2 < Re x < 1, |Im x| < ε, ‖ζ‖ < δ}` (δ the ORIGINAL attaching radius) into the complement such that:
- every corrected seam point of `w` over the open outside arc with `‖n‖ < normalRadius` is hit;
- every point with `Im x = 0` is simultaneously the child's corrected mark and the parent's explicit tube
  point of the SAME parameter (`Edge.seam`);
- on `Im x < 0` the chart is the parent's ORIGINAL outside chart at `parentCoord`, which has a `C^∞` left
  inverse on its coordinate image. -/
theorem exact_raw_seam_chart (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 2) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ S : Set (ℂ × ℂ), S = {q | 1 / 2 < q.1.re ∧ q.1.re < 1 ∧ |q.1.im| < ε ∧
          ‖q.2‖ < ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2} ∧
        IsOpen S ∧
      ∃ Φ : S → Poincare4D.ThreeStageMeridian.ThreeStageLowSpineComplement T,
        Topology.IsOpenEmbedding Φ ∧
        (∀ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
          ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          (∃ τ ∈ Set.Ioo (1 / 2 : ℝ) 1, a.1 = (Poincare4D.FiniteOuterCoordinates.circleCoordinate
            (T.kinkCount 2 w)).symm (τ : DifferentialGeometry.Topology.loopCircle)) →
          ∃ q : S, (Φ q : BlockUnion T) =
            blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)) ∧
        (∀ q : S, (q : ℂ × ℂ).1.im = 0 →
          ∃ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
            (Φ q : BlockUnion T) = blockIn T 2 w (Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∧
            (Φ q : BlockUnion T) = blockIn T 1 (T.children 1 w).1
              (Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1)
                (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a)) ∧
        (∀ q : S, (q : ℂ × ℂ).1.im < 0 →
          ∃ h : parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q ∈
              Poincare4D.FiniteNormalGerms.outsideSource (T.kinkCount 1 (T.children 1 w).1),
            (Φ q : BlockUnion T) = blockIn T 1 (T.children 1 w).1
              (Poincare4D.FiniteNormalGerms.outsideChart (T.sign 1 (T.children 1 w).1) ⟨_, h⟩)) ∧
        ∃ Q : ℂ × ℂ → ℂ × ℂ,
          ContDiffOn ℝ ∞ Q (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 '' (S ∩ {q | q.1.im < 0})) ∧
          ∀ q ∈ S ∩ {q | q.1.im < 0}, Q (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q) = q := by
  obtain ⟨ε, hε, Ψ, hΨ, hmem, hpar, -, hseam, hcov, -, ⟨Q, -, hQ, hQl⟩, -⟩ := outsideArcSeamChart_holds T w
  refine ⟨ε, hε, seamSrc (seamDelta T w) ε, rfl, isOpen_seamSrc _ _, Set.codRestrict Ψ _ hmem,
    ⟨hΨ.isEmbedding.codRestrict _ hmem, ?_⟩, fun a ha hτ => ?_, fun q hq => ?_, hpar, Q, hQ, hQl⟩
  · have : Set.range (Set.codRestrict Ψ _ hmem) = Subtype.val ⁻¹' Set.range Ψ := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
      · rintro ⟨q, hq⟩; exact ⟨q, Subtype.ext hq⟩
    rw [this]
    exact hΨ.isOpen_range.preimage continuous_subtype_val
  · obtain ⟨q, hq⟩ := hcov a ha hτ
    exact ⟨q, hq⟩
  · obtain ⟨a, -, -, ha⟩ := hseam q hq
    exact ⟨a, ha, ha.trans (Quotient.sound (Relation.EqvGen.rel _ _ (Edge.seam 1 w a))).symm⟩

end Poincare4D.ThreeStageSmoothAtlasAudit

#print axioms Poincare4D.ThreeStageSmoothAtlas.gammaJacobian_holds
#print axioms Poincare4D.ThreeStageSmoothAtlas.outsideArcFormula_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_outside_formula
#print axioms Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChart_holds
#print axioms Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_chart
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_outside_formula,
      `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_chart] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match env.find? `Poincare4D.ThreeStageSmoothAtlasAudit.exact_raw_seam_chart with
  | some (.thmInfo v) =>
    unless v.value.getUsedConstants.contains `Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChart_holds do
      throwError "Seam-chart consumer does not consume outsideArcSeamChart_holds"
  | _ => throwError "Seam-chart consumer is not a theorem"
  liftIO <| IO.println "SEAM_OUTSIDE_FORMULA_EXACT_RAW_CONSUMER_PASS"
  liftIO <| IO.println "SEAM_CHART_EXACT_RAW_CONSUMER_PASS"
